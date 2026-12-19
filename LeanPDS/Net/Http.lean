import Lean.Data.Json
import LeanPDS.Net.Socket
import LeanPDS.Crypto.ByteUtils
import LeanPDS.Crypto.Sha256
import LeanPDS.Crypto.Encoding

namespace LeanPDS.Net

open LeanPDS.Crypto

structure HttpRequest where
  method      : String
  rawTarget   : String
  path        : String
  queryString : String
  queryParams : List (String × String)
  headers     : List (String × String) -- keys stored lowercase
  body        : ByteArray
  peerIp      : String := ""
  deriving Inhabited

def HttpRequest.header? (req : HttpRequest) (name : String) : Option String :=
  let key := name.toLower
  (req.headers.find? (fun (k, _) => k == key)).map (·.2)

def HttpRequest.query? (req : HttpRequest) (name : String) : Option String :=
  (req.queryParams.find? (fun (k, _) => k == name)).map (·.2)

def HttpRequest.queryAll (req : HttpRequest) (name : String) : List String :=
  req.queryParams.filterMap (fun (k, v) => if k == name then some v else none)

def HttpRequest.queryNat? (req : HttpRequest) (name : String) : Option Nat :=
  (req.query? name).bind String.toNat?

def HttpRequest.jsonBody (req : HttpRequest) : Except String Lean.Json := do
  let some s := String.fromUTF8? req.body | throw "invalid UTF-8 in JSON request body"
  if s.trimAscii.toString.isEmpty then
    return Lean.Json.mkObj []
  Lean.Json.parse s

structure HttpResponse where
  status     : Nat := 200
  statusText : String := "OK"
  headers    : List (String × String) := []
  body       : ByteArray := ByteArray.empty
  deriving Inhabited

def statusReason : Nat → String
  | 101 => "Switching Protocols"
  | 200 => "OK"
  | 201 => "Created"
  | 204 => "No Content"
  | 302 => "Found"
  | 303 => "See Other"
  | 400 => "Bad Request"
  | 401 => "Unauthorized"
  | 403 => "Forbidden"
  | 404 => "Not Found"
  | 405 => "Method Not Allowed"
  | 409 => "Conflict"
  | 413 => "Payload Too Large"
  | 429 => "Too Many Requests"
  | 500 => "Internal Server Error"
  | 501 => "Not Implemented"
  | 502 => "Bad Gateway"
  | _   => "OK"

def defaultCorsHeaders : List (String × String) := [
  ("Access-Control-Allow-Origin", "*"),
  ("Access-Control-Allow-Methods", "GET, POST, PUT, DELETE, OPTIONS, HEAD"),
  ("Access-Control-Allow-Headers", "Content-Type, Authorization, DPoP, atproto-proxy, atproto-accept-labelers, If-Match"),
  ("Access-Control-Expose-Headers", "DPoP-Nonce, WWW-Authenticate, Content-Type, Atproto-Repo-Rev, Atproto-Content-Labelers"),
  ("Access-Control-Max-Age", "86400")
]

def HttpResponse.withHeader (resp : HttpResponse) (k v : String) : HttpResponse :=
  let kl := k.toLower
  let filtered := resp.headers.filter (fun (ek, _) => ek.toLower != kl)
  { resp with headers := filtered ++ [(k, v)] }

def HttpResponse.json (status : Nat) (j : Lean.Json) (extraHeaders : List (String × String) := []) : HttpResponse :=
  let body := j.compress.toUTF8
  { status := status
    statusText := statusReason status
    headers := [("Content-Type", "application/json; charset=utf-8")] ++ extraHeaders
    body := body }

def HttpResponse.xrpcError (status : Nat) (errCode : String) (msg : String)
    (extraHeaders : List (String × String) := []) : HttpResponse :=
  HttpResponse.json status (Lean.Json.mkObj [
    ("error", .str errCode),
    ("message", .str msg)
  ]) extraHeaders

def HttpResponse.bytes (status : Nat) (contentType : String) (body : ByteArray)
    (extraHeaders : List (String × String) := []) : HttpResponse :=
  { status := status
    statusText := statusReason status
    headers := [("Content-Type", contentType)] ++ extraHeaders
    body := body }

def HttpResponse.car (carBytes : ByteArray) (filename : Option String := none) : HttpResponse :=
  let extra := match filename with
    | some fn => [("Content-Disposition", s!"attachment; filename=\"{fn}\"")]
    | none => []
  HttpResponse.bytes 200 "application/vnd.ipld.car" carBytes extra

def HttpResponse.text (status : Nat) (s : String) (contentType : String := "text/plain; charset=utf-8") : HttpResponse :=
  HttpResponse.bytes status contentType s.toUTF8

def HttpResponse.html (status : Nat) (htmlStr : String) : HttpResponse :=
  HttpResponse.bytes status "text/html; charset=utf-8" htmlStr.toUTF8

def HttpResponse.redirect (location : String) (status : Nat := 303) : HttpResponse :=
  { status := status
    statusText := statusReason status
    headers := [("Location", location)]
    body := ByteArray.empty }

def HttpResponse.serialize (resp : HttpResponse) (includeCors : Bool := true) : ByteArray := Id.run do
  let mut hdrs := resp.headers
  if includeCors then
    for (ck, cv) in defaultCorsHeaders do
      if !hdrs.any (fun (ek, _) => ek.toLower == ck.toLower) then
        hdrs := hdrs ++ [(ck, cv)]
  if !hdrs.any (fun (ek, _) => ek.toLower == "content-length") then
    hdrs := hdrs ++ [("Content-Length", toString resp.body.size)]
  if !hdrs.any (fun (ek, _) => ek.toLower == "connection") then
    hdrs := hdrs ++ [("Connection", "close")]

  let mut headStr := s!"HTTP/1.1 {resp.status} {resp.statusText}\r\n"
  for (k, v) in hdrs do
    headStr := headStr ++ s!"{k}: {v}\r\n"
  headStr := headStr ++ "\r\n"
  return headStr.toUTF8 ++ resp.body

/-! ## Pure Lean HTTP/1.1 Header & Chunked-Body Parser -/

/-- Find `\r\n\r\n` inside `ba`, returning the index immediately after `\r\n\r\n`. -/
def findHeaderEnd (ba : ByteArray) : Option Nat := Id.run do
  if ba.size < 4 then return none
  for i in [0 : ba.size - 3] do
    if ba.get! i == 13 && ba.get! (i + 1) == 10 &&
       ba.get! (i + 2) == 13 && ba.get! (i + 3) == 10 then
      return some (i + 4)
  return none

private def findCrlf (ba : ByteArray) (start : Nat) : Option Nat := Id.run do
  if start + 1 >= ba.size then return none
  for i in [start : ba.size - 1] do
    if ba.get! i == 13 && ba.get! (i + 1) == 10 then
      return some i
  return none

private def parseHexNat (s : String) : Option Nat := do
  let clean := ((s.splitOn ";").headD "").trimAscii.toString
  if clean.isEmpty then none
  let mut acc : Nat := 0
  for c in clean.toList do
    let d ←
      if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    acc := acc * 16 + d
  some acc

/-- Decode an HTTP/1.1 `Transfer-Encoding: chunked` body buffer if complete, returning `some decodedBytes`. -/
def decodeChunkedBody (ba : ByteArray) : Option ByteArray := do
  let mut cur := 0
  let mut out := ByteArray.empty
  while cur < ba.size do
    let lineEnd ← findCrlf ba cur
    let lineStr := String.fromUTF8Lossy (ba.extract cur lineEnd)
    let chunkLen ← parseHexNat lineStr
    let dataStart := lineEnd + 2
    if chunkLen == 0 then
      return out
    if dataStart + chunkLen + 2 > ba.size then
      none
    out := out ++ ba.extract dataStart (dataStart + chunkLen)
    cur := dataStart + chunkLen + 2
  none

private def parseHeaderBlock (hdrBytes : ByteArray) :
    Except String (String × List (String × String)) := do
  let text := String.fromUTF8Lossy hdrBytes
  let lines := text.splitOn "\r\n"
  match lines with
  | [] => throw "empty HTTP header block"
  | firstLine :: restLines =>
    let mut headers : List (String × String) := []
    for line in restLines do
      if !line.isEmpty then
        match line.splitOn ":" with
        | [] | [_] => pure ()
        | k :: vs =>
          let val := (":".intercalate vs).trimAscii.toString
          headers := headers ++ [(k.trimAscii.toString.toLower, val)]
    return (firstLine, headers)

/-- Read and parse a complete HTTP/1.1 request from socket `fd` (supports up to 64 MiB binary/CAR/blob uploads). -/
def readHttpRequest (fd : UInt32) (peerIp : String := "") (maxBodyBytes : Nat := 64 * 1024 * 1024) :
    IO (Option HttpRequest) := do
  let mut buf := ByteArray.emptyWithCapacity 8192
  let mut hdrEndOpt : Option Nat := none
  while hdrEndOpt.isNone do
    if buf.size > 65536 then
      throw (IO.userError "HTTP request headers exceed 64 KiB")
    let (status, chunk) ← tcpRecv fd 16384 10000
    if status == 1 then
      return none
    if chunk.isEmpty then
      return none
    buf := buf ++ chunk
    hdrEndOpt := findHeaderEnd buf

  let hdrEnd := hdrEndOpt.getD 0
  let hdrBytes := buf.extract 0 (hdrEnd - 4)
  let mut bodyBuf := buf.extract hdrEnd buf.size

  let (reqLine, headers) ←
    match parseHeaderBlock hdrBytes with
    | .ok r => pure r
    | .error e => throw (IO.userError e)

  let parts := reqLine.splitOn " "
  let (method, rawTarget) ←
    match parts with
    | m :: t :: _ => pure (m.toUpper, t)
    | _ => throw (IO.userError s!"malformed HTTP request line: '{reqLine}'")

  let isChunked :=
    match headers.find? (fun (k, _) => k == "transfer-encoding") with
    | some (_, v) => decide ((v.toLower.splitOn "chunked").length > 1)
    | none => false

  let contentLen : Nat :=
    match (headers.find? (fun (k, _) => k == "content-length")).bind (fun (_, v) => v.trimAscii.toString.toNat?) with
    | some n => n
    | none => 0

  if contentLen > maxBodyBytes then
    throw (IO.userError "PayloadTooLarge")

  let finalBody ←
    if isChunked then
      let mut decoded : Option ByteArray := decodeChunkedBody bodyBuf
      while decoded.isNone do
        if bodyBuf.size > maxBodyBytes then
          throw (IO.userError "PayloadTooLarge")
        let (st, chunk) ← tcpRecv fd 32768 15000
        if st == 1 || chunk.isEmpty then
          break
        bodyBuf := bodyBuf ++ chunk
        decoded := decodeChunkedBody bodyBuf
      pure (decoded.getD bodyBuf)
    else if contentLen > 0 then
      while bodyBuf.size < contentLen do
        let rem := Nat.min 65536 (contentLen - bodyBuf.size)
        let (st, chunk) ← tcpRecv fd rem.toUInt32 15000
        if st == 1 || chunk.isEmpty then
          break
        bodyBuf := bodyBuf ++ chunk
      pure (bodyBuf.extract 0 (Nat.min bodyBuf.size contentLen))
    else
      pure ByteArray.empty

  let (path, qs) :=
    match rawTarget.splitOn "?" with
    | [] => ("/", "")
    | [p] => (p, "")
    | p :: qrest => (p, "?".intercalate qrest)

  return some {
    method := method
    rawTarget := rawTarget
    path := path
    queryString := qs
    queryParams := parseQueryString qs
    headers := headers
    body := finalBody
    peerIp := peerIp
  }

/-! ## Pure Lean RFC 6455 WebSocket Handshake & Framing (for `subscribeRepos` Firehose) -/

def wsMagicGuid : String := "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

def computeWebSocketAccept (secWebSocketKey : String) : String :=
  base64Encode (sha1 (secWebSocketKey.trimAscii.toString ++ wsMagicGuid).toUTF8)

def HttpRequest.webSocketKey? (req : HttpRequest) : Option String := do
  let upg ← req.header? "upgrade"
  if upg.toLower != "websocket" then none
  req.header? "sec-websocket-key"

def sendWebSocketUpgrade (fd : UInt32) (secKey : String) : IO Unit := do
  let acceptVal := computeWebSocketAccept secKey
  let resp :=
    "HTTP/1.1 101 Switching Protocols\r\n" ++
    "Upgrade: websocket\r\n" ++
    "Connection: Upgrade\r\n" ++
    s!"Sec-WebSocket-Accept: {acceptVal}\r\n" ++
    "Access-Control-Allow-Origin: *\r\n\r\n"
  tcpSendAll fd resp.toUTF8

/-- Encode a server-to-client RFC 6455 WebSocket frame (unmasked per RFC 6455 §5.1).
    `opcode = 0x02` for binary ATProto DAG-CBOR firehose frames, `0x09` Ping, `0x0A` Pong, `0x08` Close. -/
def encodeWsFrame (opcode : UInt8) (payload : ByteArray) : ByteArray :=
  let b0 : UInt8 := 0x80 ||| (opcode &&& 0x0f) -- FIN = 1
  let len := payload.size
  let hdr :=
    if len < 126 then
      ByteArray.mk #[b0, len.toUInt8]
    else if len <= 0xffff then
      pushU16BE (ByteArray.mk #[b0, 126]) len.toUInt16
    else
      pushU64BE (ByteArray.mk #[b0, 127]) len.toUInt64
  hdr ++ payload

def sendWsBinaryFrame (fd : UInt32) (payload : ByteArray) : IO Unit :=
  tcpSendAll fd (encodeWsFrame 0x02 payload)

/-- Non-blocking / short-timeout WebSocket incoming frame check (handles Ping->Pong and Close/EOF).
    Returns `false` if the client closed or disconnected, `true` if connection remains alive. -/
def pumpWsControl (fd : UInt32) (timeoutMs : UInt32 := 50) : IO Bool := do
  let ready ← tcpPollRead fd timeoutMs
  if ready == 0 then
    return true
  let (st, hdr) ← tcpRecv fd 2 500
  if st == 1 then return true
  if hdr.size < 2 then return false
  let opcode := hdr.get! 0 &&& 0x0f
  let masked := (hdr.get! 1 &&& 0x80) != 0
  let len7 := (hdr.get! 1 &&& 0x7f).toNat
  let payloadLen : Nat ←
    if len7 < 126 then pure len7
    else if len7 == 126 then
      let (_, ext) ← tcpRecv fd 2 1000
      if ext.size < 2 then return false
      pure (readU16BE ext 0).toNat
    else
      let (_, ext) ← tcpRecv fd 8 1000
      if ext.size < 8 then return false
      pure (readU64BE ext 0).toNat
  if payloadLen > 1048576 then
    return false
  let maskKey ←
    if masked then
      let (_, mk) ← tcpRecv fd 4 1000
      if mk.size < 4 then return false
      pure mk
    else pure ByteArray.empty
  let mut payload := ByteArray.emptyWithCapacity payloadLen
  while payload.size < payloadLen do
    let (_, ch) ← tcpRecv fd (payloadLen - payload.size).toUInt32 1000
    if ch.isEmpty then return false
    payload := payload ++ ch
  let unmasked :=
    if masked then
      Id.run do
        let mut out := ByteArray.emptyWithCapacity payload.size
        for i in [0:payload.size] do
          out := out.push (payload.get! i ^^^ maskKey.get! (i % 4))
        return out
    else payload
  if opcode == 0x08 then
    -- Close frame
    let _ ← (tcpSendAll fd (encodeWsFrame 0x08 ByteArray.empty) |>.toBaseIO)
    return false
  else if opcode == 0x09 then
    -- Respond to Ping with Pong carrying identical payload
    tcpSendAll fd (encodeWsFrame 0x0A unmasked)
    return true
  else
    return true

/-! ## Pure Lean Outbound HTTP/HTTPS Client (for AppView Proxy, `plc.directory`, `did:web`, Relays) -/

structure ParsedUrl where
  useTls : Bool
  host   : String
  port   : UInt16
  target : String -- path + optional ?query
  deriving Repr

def parseUrl (url : String) : Except String ParsedUrl := do
  let (useTls, rest) ←
    if url.startsWith "https://" then pure (true, (url.drop 8).toString)
    else if url.startsWith "http://" then pure (false, (url.drop 7).toString)
    else throw s!"unsupported URL scheme in '{url}'"
  let (hostPort, target) :=
    match rest.splitOn "/" with
    | [] => (rest, "/")
    | hp :: pathParts =>
      (hp, "/" ++ "/".intercalate pathParts)
  let (host, port) ←
    match hostPort.splitOn ":" with
    | [h] => pure (h, if useTls then (443 : UInt16) else (80 : UInt16))
    | [h, pStr] =>
      let some pNat := pStr.toNat? | throw s!"invalid port in URL '{url}'"
      pure (h, pNat.toUInt16)
    | _ => throw s!"malformed host:port in URL '{url}'"
  if host.isEmpty then throw "empty host in URL"
  return { useTls := useTls, host := host, port := port, target := target }

def parseRawHttpResponse (raw : ByteArray) : Except String HttpResponse := do
  let some hdrEnd := findHeaderEnd raw
    | throw "malformed upstream HTTP response (missing header terminator)"
  let hdrBytes := raw.extract 0 (hdrEnd - 4)
  let bodyRaw := raw.extract hdrEnd raw.size
  let (statusLine, headers) ← parseHeaderBlock hdrBytes
  let parts := statusLine.splitOn " "
  let (code, reason) ←
    match parts with
    | _ :: codeStr :: restReason =>
      let some n := codeStr.toNat? | throw s!"invalid HTTP status code '{codeStr}'"
      pure (n, " ".intercalate restReason)
    | _ => throw s!"malformed HTTP status line '{statusLine}'"
  let isChunked :=
    match headers.find? (fun (k, _) => k == "transfer-encoding") with
    | some (_, v) => decide ((v.toLower.splitOn "chunked").length > 1)
    | none => false
  let body :=
    if isChunked then
      (decodeChunkedBody bodyRaw).getD bodyRaw
    else
      match (headers.find? (fun (k, _) => k == "content-length")).bind (fun (_, v) => v.trimAscii.toString.toNat?) with
      | some n => bodyRaw.extract 0 (Nat.min bodyRaw.size n)
      | none => bodyRaw
  return {
    status := code
    statusText := if reason.isEmpty then statusReason code else reason
    headers := headers
    body := body
  }

/-- Execute an outbound HTTP/1.1 or HTTPS request via `netExchange` and parse the response in Pure Lean. -/
def httpClientRequest
    (method : String)
    (url : String)
    (headers : List (String × String) := [])
    (body : ByteArray := ByteArray.empty)
    (verifyTls : Bool := true)
    (timeoutMs : UInt32 := 15000) : IO (Except String HttpResponse) := do
  match parseUrl url with
  | .error e => return .error e
  | .ok u =>
    let hostHdr :=
      if (u.useTls && u.port == 443) || (!u.useTls && u.port == 80) then u.host
      else s!"{u.host}:{u.port}"
    let mut reqStr := s!"{method.toUpper} {u.target} HTTP/1.1\r\nHost: {hostHdr}\r\nUser-Agent: leanpds/0.1\r\nConnection: close\r\n"
    for (k, v) in headers do
      let kl := k.toLower
      if kl != "host" && kl != "connection" && kl != "content-length" && kl != "accept-encoding" then
        reqStr := reqStr ++ s!"{k}: {v}\r\n"
    -- Request uncompressed body so pure-Lean response parser doesn't receive gzip
    reqStr := reqStr ++ "Accept-Encoding: identity\r\n"
    if !body.isEmpty || method.toUpper == "POST" || method.toUpper == "PUT" then
      reqStr := reqStr ++ s!"Content-Length: {body.size}\r\n"
    reqStr := reqStr ++ "\r\n"
    let reqBytes := reqStr.toUTF8 ++ body
    let res ← (netExchange u.host u.port (if u.useTls then 1 else 0) (if verifyTls then 1 else 0) reqBytes timeoutMs).toBaseIO
    match res with
    | .error ioErr => return .error (toString ioErr)
    | .ok respRaw => return parseRawHttpResponse respRaw

end LeanPDS.Net
