import Std.Data.HashMap
import Lean.Data.Json
import LeanPDS.Crypto.Encoding
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.TID
import LeanPDS.ATProto.Syntax
import LeanPDS.ATProto.DagCbor

namespace LeanPDS.ATProto.Lexicon

open LeanPDS.Crypto
open LeanPDS.ATProto

/-! ## ATProto String Format, NSID Authority & Segment-Prefix Validators -/

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

def isValidAtIdentifier (s : String) : Bool :=
  Syntax.isValidDid s || Syntax.isValidHandle s

/-- Validate an ATProto Space reference (`at://<authority>/<spaceType>/<skey>`). -/
def isValidSpaceRef (s : String) : Bool :=
  match Syntax.AtUri.parse s with
  | some u => u.collection.isSome && u.rkey.isSome
  | none => false

/-- Validate a CID string (CIDv1 `b...` or CIDv0 `Qm...`). -/
def isValidCidString (s : String) : Bool :=
  if (CID.fromString s).isSome then true
  else if s.startsWith "Qm" && s.length == 46 then
    s.toList.all fun c =>
      isAsciiAlnum c && c != '0' && c != 'O' && c != 'I' && c != 'l'
  else if s.startsWith "z" && s.length >= 44 && s.length <= 64 then
    s.toList.all isAsciiAlnum
  else false

/-- Validate RFC 3986 URI (`scheme:...`, non-empty, no whitespace, <= 8192 bytes). -/
def isValidUri (s : String) : Bool :=
  if s.isEmpty || s.toUTF8.size > 8192 then false
  else if s.toList.any (fun c => c == ' ' || c == '\n' || c == '\r' || c == '\t') then false
  else
    match s.splitOn ":" with
    | scheme :: rest :: _ =>
      let cs := scheme.toList
      !cs.isEmpty &&
      !rest.isEmpty &&
      isAsciiAlpha cs.head! &&
      cs.all (fun c => isAsciiAlnum c || c == '+' || c == '-' || c == '.')
    | _ => false

/-- Validate BCP-47 language tag (e.g. `en`, `pt-BR`, `ja`, `i-default`). -/
def isValidLanguageTag (s : String) : Bool :=
  if s.isEmpty || s.length > 64 then false
  else
    let parts := s.splitOn "-"
    match parts with
    | [] => false
    | primary :: subtags =>
      let pcs := primary.toList
      let okPrimary :=
        (pcs == ['i']) ||
        (pcs.length >= 2 && pcs.length <= 3 && pcs.all isAsciiAlpha)
      let okSubs := subtags.all fun sub =>
        let scs := sub.toList
        !scs.isEmpty && scs.length <= 8 && scs.all isAsciiAlnum
      okPrimary && (pcs != ['i'] || !subtags.isEmpty) && okSubs

private def parseTwoDigits (cs : List Char) : Option Nat :=
  match cs with
  | [a, b] =>
    if isAsciiDigit a && isAsciiDigit b then
      some ((a.toNat - '0'.toNat) * 10 + (b.toNat - '0'.toNat))
    else none
  | _ => none

private def parseFourDigits (cs : List Char) : Option Nat :=
  match cs with
  | [a, b, c, d] =>
    if isAsciiDigit a && isAsciiDigit b && isAsciiDigit c && isAsciiDigit d then
      some ((a.toNat - '0'.toNat) * 1000 + (b.toNat - '0'.toNat) * 100 +
            (c.toNat - '0'.toNat) * 10 + (d.toNat - '0'.toNat))
    else none
  | _ => none

/-- Validate ATProto RFC 3339 / ISO-8601 datetime (`YYYY-MM-DDTHH:MM:SS[.fff](Z|+HH:MM|-HH:MM)`). -/
def isValidDatetime (s : String) (lenient : Bool := false) : Bool :=
  if s.length < 19 || s.length > 64 then false
  else
    let cs := s.toList
    let yOpt := parseFourDigits (cs.take 4)
    let sep1 := cs[4]?
    let mOpt := parseTwoDigits ((cs.drop 5).take 2)
    let sep2 := cs[7]?
    let dOpt := parseTwoDigits ((cs.drop 8).take 2)
    let tSep := cs[10]?
    let hhOpt := parseTwoDigits ((cs.drop 11).take 2)
    let sep3 := cs[13]?
    let mmOpt := parseTwoDigits ((cs.drop 14).take 2)
    let sep4 := cs[16]?
    let ssOpt := parseTwoDigits ((cs.drop 17).take 2)
    let okT := tSep == some 'T' || (lenient && (tSep == some 't' || tSep == some ' '))
    match yOpt, sep1, mOpt, sep2, dOpt, okT, hhOpt, sep3, mmOpt, sep4, ssOpt with
    | some _, some '-', some mo, some '-', some dy, true, some hh, some ':', some mm, some ':', some ss =>
      if mo < 1 || mo > 12 || dy < 1 || dy > 31 || hh > 23 || mm > 59 || ss > 60 then false
      else
        let tail := cs.drop 19
        let afterFrac : Option (List Char) :=
          match tail with
          | '.' :: rest =>
            let digits := rest.takeWhile isAsciiDigit
            if digits.isEmpty then none
            else some (rest.drop digits.length)
          | _ => some tail
        match afterFrac with
        | none => false
        | some [] => lenient
        | some ['Z'] => true
        | some ['z'] => lenient
        | some (sign :: tzRest) =>
          if sign != '+' && sign != '-' then false
          else
            match tzRest with
            | [h1, h2, ':', m1, m2] =>
              match parseTwoDigits [h1, h2], parseTwoDigits [m1, m2] with
              | some tzh, some tzm =>
                tzh <= 23 && tzm <= 59 && !(sign == '-' && tzh == 0 && tzm == 0 && !lenient)
              | _, _ => false
            | [h1, h2, m1, m2] =>
              if !lenient then false
              else
                match parseTwoDigits [h1, h2], parseTwoDigits [m1, m2] with
                | some tzh, some tzm => tzh <= 23 && tzm <= 59
                | _, _ => false
            | _ => false
    | _, _, _, _, _, _, _, _, _, _, _ => false

/-- Validate a string against a named Lexicon v1 string `format`. -/
def isValidStringFormat (fmt : String) (val : String) (lenientDatetime : Bool := false) : Bool :=
  match fmt with
  | "did"           => Syntax.isValidDid val
  | "handle"        => Syntax.isValidHandle val
  | "at-identifier" => isValidAtIdentifier val
  | "at-uri"        => (Syntax.AtUri.parse val).isSome
  | "nsid"          => Syntax.isValidNsid val
  | "tid"           => isValidTid val
  | "record-key"    => Syntax.isValidRkey val
  | "cid"           => isValidCidString val
  | "datetime"      => isValidDatetime val lenientDatetime
  | "uri"           => isValidUri val
  | "language"      => isValidLanguageTag val
  | "space-ref"     => isValidSpaceRef val
  | _               => true

def supportedStringFormats : List String :=
  ["did", "handle", "at-identifier", "at-uri", "nsid", "tid", "record-key", "cid", "datetime", "uri", "language", "space-ref"]

/-- Convert NSID `a.b.c.name` to its reversed DNS authority domain `c.b.a`. -/
def nsidToAuthorityDomain (nsid : String) : Option String :=
  if !Syntax.isValidNsid nsid then none
  else
    let segs := nsid.splitOn "."
    if segs.length < 3 then none
    else
      let authSegs := segs.dropLast
      some (".".intercalate authSegs.reverse)

/-- Convert NSID `a.b.c.name` to its Lexicon DNS TXT lookup domain `_lexicon.c.b.a`. -/
def nsidToLexiconDnsName (nsid : String) : Option String :=
  (nsidToAuthorityDomain nsid).map (fun dom => "_lexicon." ++ dom)

/-- Check if `p` is a valid dot-separated NSID segment prefix (1 or more segments, e.g. `com`, `com.atproto`, `app.bsky.feed.post`). -/
def isValidNsidPrefix (p : String) : Bool :=
  if p.isEmpty || p.length > 317 then false
  else
    let segs := p.splitOn "."
    segs.zipIdx.all fun (lbl, idx) =>
      let cs := lbl.toList
      !cs.isEmpty && cs.length <= 63 &&
      cs.head! != '-' && cs.getLast! != '-' &&
      (idx != 0 || !isAsciiDigit cs.head!) &&
      cs.all (fun c => isAsciiAlnum c || c == '-')

/-- Segment-aligned NSID prefix matching: `community.lexicon` matches `community.lexicon` and `community.lexicon.foo`,
    but NOT `community.lexiconfoo`. Empty prefix matches all NSIDs. -/
def nsidMatchesSegmentPrefix (prefixStr nsid : String) : Bool :=
  if prefixStr.isEmpty then true
  else nsid == prefixStr || nsid.startsWith (prefixStr ++ ".")

/-! ## JSON Inspection & Integer Helpers -/

def jsonExactInt? (j : Lean.Json) : Option Int :=
  match j with
  | .num num =>
    let scale : Int := Int.ofNat (10 ^ num.exponent)
    if scale == 0 || num.mantissa % scale != 0 then none
    else some (num.mantissa / scale)
  | _ => none

def jsonObjPairs? (j : Lean.Json) : Option (List (String × Lean.Json)) :=
  match j with
  | .obj kvs => some kvs.toList
  | _ => none

def jsonStringArray? (j : Lean.Json) : Option (List String) := do
  let arr ← j.getArr?.toOption
  let mut out : List String := []
  for item in arr do
    let s ← item.getStr?.toOption
    out := out ++ [s]
  some out

/-- Determine the primary definition type of a Lexicon schema (`record`, `query`, `procedure`, `subscription`, `permission-set`, or `defs`). -/
def extractLexiconMainType (schema : Lean.Json) : String :=
  let defs := schema.getObjValD "defs"
  let mainDef := defs.getObjValD "main"
  (mainDef.getObjValAs? String "type").toOption.getD "defs"

/-- Compute the deterministic DAG-CBOR CIDv1 string of a Lexicon JSON schema. -/
def computeSchemaCid (schema : Lean.Json) : String :=
  let withType :=
    match jsonObjPairs? schema with
    | some pairs =>
      if pairs.any (fun (k, _) => k == "$type") then schema
      else Lean.Json.mkObj (("$type", .str "com.atproto.lexicon.schema") :: pairs)
    | none => schema
  match CborVal.fromJson withType with
  | .ok cv => (CID.forDagCbor (DagCbor.encode cv)).toString
  | .error _ => (CID.forRawBlob schema.compress.toUTF8).toString

/-! ## Pure-Lean Lexicon v1 Schema Structure Validator -/

private def isValidRefSyntax (localDefNames : List String) (refStr : String) : Bool :=
  if refStr.isEmpty then false
  else if refStr.startsWith "#" then
    let frag := (refStr.drop 1).toString
    !frag.isEmpty && localDefNames.any (· == frag)
  else
    match refStr.splitOn "#" with
    | [extNsid] => Syntax.isValidNsid extNsid
    | [extNsid, frag] => Syntax.isValidNsid extNsid && !frag.isEmpty
    | _ => false

private def validateFieldSchema (fuel : Nat) (localDefNames : List String) (path : String) (inParams : Bool) (f : Lean.Json) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 => Id.run do
    let some pairs := jsonObjPairs? f
      | return [s!"{path}: field definition must be a JSON object"]
    let some fType := (pairs.find? (fun (k, _) => k == "type")).bind (fun (_, v) => v.getStr?.toOption)
      | return [s!"{path}: missing string 'type'"]
    let mut errs : List String := []
    match fType with
    | "string" =>
      if let .ok fmtJson := f.getObjVal? "format" then
        match fmtJson.getStr? with
        | .error _ => errs := errs ++ [s!"{path}.format: must be a string"]
        | .ok fmt =>
          if !supportedStringFormats.any (· == fmt) then
            errs := errs ++ [s!"{path}.format: unsupported string format '{fmt}'"]
      let minL := (f.getObjVal? "minLength").toOption.bind jsonExactInt?
      let maxL := (f.getObjVal? "maxLength").toOption.bind jsonExactInt?
      if let (some lo, some hi) := (minL, maxL) then
        if lo < 0 || hi < lo then
          errs := errs ++ [s!"{path}: invalid minLength/maxLength bounds ({lo}..{hi})"]
      let minG := (f.getObjVal? "minGraphemes").toOption.bind jsonExactInt?
      let maxG := (f.getObjVal? "maxGraphemes").toOption.bind jsonExactInt?
      if let (some lo, some hi) := (minG, maxG) then
        if lo < 0 || hi < lo then
          errs := errs ++ [s!"{path}: invalid minGraphemes/maxGraphemes bounds ({lo}..{hi})"]
      if let .ok enumJ := f.getObjVal? "enum" then
        if (jsonStringArray? enumJ).isNone then
          errs := errs ++ [s!"{path}.enum: must be an array of strings"]
    | "integer" =>
      let minV := (f.getObjVal? "minimum").toOption.bind jsonExactInt?
      let maxV := (f.getObjVal? "maximum").toOption.bind jsonExactInt?
      if let (some lo, some hi) := (minV, maxV) then
        if hi < lo then
          errs := errs ++ [s!"{path}: minimum ({lo}) exceeds maximum ({hi})"]
      if let .ok enumJ := f.getObjVal? "enum" then
        match enumJ.getArr? with
        | .error _ => errs := errs ++ [s!"{path}.enum: must be an array of integers"]
        | .ok arr =>
          if arr.toList.any (fun x => (jsonExactInt? x).isNone) then
            errs := errs ++ [s!"{path}.enum: all entries must be integers"]
    | "boolean" | "token" | "cid-link" | "unknown" =>
      if inParams && (fType == "token" || fType == "cid-link") then
        errs := errs ++ [s!"{path}: type '{fType}' is not permitted in query parameters"]
    | "bytes" =>
      if inParams then
        errs := errs ++ [s!"{path}: type 'bytes' is not permitted in query parameters"]
      let minL := (f.getObjVal? "minLength").toOption.bind jsonExactInt?
      let maxL := (f.getObjVal? "maxLength").toOption.bind jsonExactInt?
      if let (some lo, some hi) := (minL, maxL) then
        if lo < 0 || hi < lo then
          errs := errs ++ [s!"{path}: invalid bytes minLength/maxLength ({lo}..{hi})"]
    | "blob" =>
      if inParams then
        errs := errs ++ [s!"{path}: type 'blob' is not permitted in query parameters"]
      if let .ok accJ := f.getObjVal? "accept" then
        if (jsonStringArray? accJ).isNone then
          errs := errs ++ [s!"{path}.accept: must be an array of MIME pattern strings"]
      if let .ok msJ := f.getObjVal? "maxSize" then
        match jsonExactInt? msJ with
        | some n => if n <= 0 then errs := errs ++ [s!"{path}.maxSize: must be positive"]
        | none => errs := errs ++ [s!"{path}.maxSize: must be an integer"]
    | "array" =>
      let some itemsJ := (f.getObjVal? "items").toOption
        | return errs ++ [s!"{path}: array type requires 'items' schema"]
      let minL := (f.getObjVal? "minLength").toOption.bind jsonExactInt?
      let maxL := (f.getObjVal? "maxLength").toOption.bind jsonExactInt?
      if let (some lo, some hi) := (minL, maxL) then
        if lo < 0 || hi < lo then
          errs := errs ++ [s!"{path}: invalid array minLength/maxLength ({lo}..{hi})"]
      errs := errs ++ validateFieldSchema fuel' localDefNames s!"{path}.items" inParams itemsJ
    | "object" =>
      if inParams then
        errs := errs ++ [s!"{path}: nested 'object' is not permitted in query parameters"]
      let propsPairs : List (String × Lean.Json) :=
        match f.getObjVal? "properties" with
        | .ok pj =>
          match jsonObjPairs? pj with
          | some ps => ps
          | none => []
        | .error _ => []
      if let .ok pj := f.getObjVal? "properties" then
        if (jsonObjPairs? pj).isNone then
          errs := errs ++ [s!"{path}.properties: must be an object"]
      if let .ok reqJ := f.getObjVal? "required" then
        if (jsonStringArray? reqJ).isNone then
          errs := errs ++ [s!"{path}.required: must be an array of property names"]
      if let .ok nulJ := f.getObjVal? "nullable" then
        if (jsonStringArray? nulJ).isNone then
          errs := errs ++ [s!"{path}.nullable: must be an array of property names"]
      for (pk, pv) in propsPairs do
        errs := errs ++ validateFieldSchema fuel' localDefNames s!"{path}.properties.{pk}" false pv
    | "params" =>
      let propsPairs : List (String × Lean.Json) :=
        match f.getObjVal? "properties" with
        | .ok pj => (jsonObjPairs? pj).getD []
        | .error _ => []
      if let .ok pj := f.getObjVal? "properties" then
        if (jsonObjPairs? pj).isNone then
          errs := errs ++ [s!"{path}.properties: must be an object"]
      if let .ok reqJ := f.getObjVal? "required" then
        if (jsonStringArray? reqJ).isNone then
          errs := errs ++ [s!"{path}.required: must be an array of parameter names"]
      for (pk, pv) in propsPairs do
        errs := errs ++ validateFieldSchema fuel' localDefNames s!"{path}.properties.{pk}" true pv
    | "ref" =>
      match (f.getObjVal? "ref").toOption.bind (·.getStr?.toOption) with
      | none => errs := errs ++ [s!"{path}: 'ref' type requires string 'ref' target"]
      | some r =>
        if !isValidRefSyntax localDefNames r then
          errs := errs ++ [s!"{path}.ref: invalid or unknown reference '{r}'"]
    | "union" =>
      match (f.getObjVal? "refs").toOption.bind jsonStringArray? with
      | none => errs := errs ++ [s!"{path}: 'union' type requires string array 'refs'"]
      | some rs =>
        for r in rs do
          if !isValidRefSyntax localDefNames r then
            errs := errs ++ [s!"{path}.refs: invalid or unknown reference '{r}'"]
    | other =>
      errs := errs ++ [s!"{path}: unknown Lexicon field type '{other}'"]
    return errs

private def validateBodySpec (localDefNames : List String) (path : String) (bodyJ : Lean.Json) : List String := Id.run do
  let mut errs : List String := []
  let some _ := jsonObjPairs? bodyJ
    | return [s!"{path}: must be a JSON object"]
  match (bodyJ.getObjVal? "encoding").toOption.bind (·.getStr?.toOption) with
  | none => errs := errs ++ [s!"{path}.encoding: missing required MIME encoding string"]
  | some enc =>
    if enc.trimAscii.toString.isEmpty then
      errs := errs ++ [s!"{path}.encoding: encoding string cannot be empty"]
  if let .ok sch := bodyJ.getObjVal? "schema" then
    errs := errs ++ validateFieldSchema 48 localDefNames s!"{path}.schema" false sch
  return errs

/-- Validate an ATProto Lexicon v1 schema JSON document. Returns `[]` when valid, or all detected structural errors. -/
def validateLexiconSchema (schema : Lean.Json) : List String := Id.run do
  let some topPairs := jsonObjPairs? schema
    | return ["root: Lexicon schema must be a JSON object"]
  let mut errs : List String := []

  -- 1. `lexicon: 1`
  match (topPairs.find? (fun (k, _) => k == "lexicon")).map (·.2) with
  | none => errs := errs ++ ["lexicon: missing required field 'lexicon' (must be 1)"]
  | some lv =>
    if jsonExactInt? lv != some 1 then
      errs := errs ++ ["lexicon: unsupported or invalid Lexicon version (must be integer 1)"]

  -- 2. `id: <nsid>`
  match (topPairs.find? (fun (k, _) => k == "id")).bind (fun (_, v) => v.getStr?.toOption) with
  | none => errs := errs ++ ["id: missing required string field 'id'"]
  | some idStr =>
    if !Syntax.isValidNsid idStr then
      errs := errs ++ [s!"id: '{idStr}' is not a valid ATProto NSID"]

  -- 3. `defs: { ... }`
  let some defsJson := (topPairs.find? (fun (k, _) => k == "defs")).map (·.2)
    | return errs ++ ["defs: missing required object 'defs'"]
  let some defsPairs := jsonObjPairs? defsJson
    | return errs ++ ["defs: 'defs' must be a JSON object"]
  if defsPairs.isEmpty then
    errs := errs ++ ["defs: must contain at least one definition"]

  let localDefNames := defsPairs.map (·.1)
  for (defName, defVal) in defsPairs do
    let dPath := s!"defs.{defName}"
    let some dPairs := jsonObjPairs? defVal
      | do errs := errs ++ [s!"{dPath}: definition must be a JSON object"]; continue
    let some dType := (dPairs.find? (fun (k, _) => k == "type")).bind (fun (_, v) => v.getStr?.toOption)
      | do errs := errs ++ [s!"{dPath}: missing string 'type'"]; continue

    let isPrimary :=
      dType == "record" || dType == "query" || dType == "procedure" ||
      dType == "subscription" || dType == "permission-set"
    if isPrimary && defName != "main" then
      errs := errs ++ [s!"{dPath}: primary type '{dType}' may only be defined under 'main'"]

    match dType with
    | "record" =>
      if let .ok keyJ := defVal.getObjVal? "key" then
        match keyJ.getStr? with
        | .error _ => errs := errs ++ [s!"{dPath}.key: must be a string"]
        | .ok ks =>
          if ks != "tid" && ks != "nsid" && ks != "any" && !(ks.startsWith "literal:" && ks.length > 8) then
            errs := errs ++ [s!"{dPath}.key: invalid record key specifier '{ks}'"]
      match defVal.getObjVal? "record" with
      | .error _ => errs := errs ++ [s!"{dPath}.record: record definition requires 'record' object schema"]
      | .ok recSch =>
        if (recSch.getObjValAs? String "type").toOption != some "object" then
          errs := errs ++ [s!"{dPath}.record: 'record' schema must have type 'object'"]
        errs := errs ++ validateFieldSchema 48 localDefNames s!"{dPath}.record" false recSch
    | "query" =>
      if let .ok pJ := defVal.getObjVal? "parameters" then
        if (pJ.getObjValAs? String "type").toOption != some "params" then
          errs := errs ++ [s!"{dPath}.parameters: must have type 'params'"]
        errs := errs ++ validateFieldSchema 48 localDefNames s!"{dPath}.parameters" true pJ
      if let .ok outJ := defVal.getObjVal? "output" then
        errs := errs ++ validateBodySpec localDefNames s!"{dPath}.output" outJ
    | "procedure" =>
      if let .ok pJ := defVal.getObjVal? "parameters" then
        if (pJ.getObjValAs? String "type").toOption != some "params" then
          errs := errs ++ [s!"{dPath}.parameters: must have type 'params'"]
        errs := errs ++ validateFieldSchema 48 localDefNames s!"{dPath}.parameters" true pJ
      if let .ok inJ := defVal.getObjVal? "input" then
        errs := errs ++ validateBodySpec localDefNames s!"{dPath}.input" inJ
      if let .ok outJ := defVal.getObjVal? "output" then
        errs := errs ++ validateBodySpec localDefNames s!"{dPath}.output" outJ
    | "subscription" =>
      if let .ok pJ := defVal.getObjVal? "parameters" then
        if (pJ.getObjValAs? String "type").toOption != some "params" then
          errs := errs ++ [s!"{dPath}.parameters: must have type 'params'"]
        errs := errs ++ validateFieldSchema 48 localDefNames s!"{dPath}.parameters" true pJ
      if let .ok msgJ := defVal.getObjVal? "message" then
        if let .ok msgSch := msgJ.getObjVal? "schema" then
          errs := errs ++ validateFieldSchema 48 localDefNames s!"{dPath}.message.schema" false msgSch
    | "permission-set" =>
      match (defVal.getObjVal? "permissions").toOption.bind (·.getArr?.toOption) with
      | none => errs := errs ++ [s!"{dPath}.permissions: 'permission-set' requires 'permissions' array"]
      | some perms =>
        for (perm, idx) in perms.toList.zipIdx do
          if (perm.getObjValAs? String "type").toOption != some "permission" then
            errs := errs ++ [s!"{dPath}.permissions[{idx}]: entry must have type 'permission'"]
          if (perm.getObjValAs? String "resource").toOption.isNone then
            errs := errs ++ [s!"{dPath}.permissions[{idx}]: missing 'resource'"]
    | _ =>
      errs := errs ++ validateFieldSchema 48 localDefNames dPath false defVal

  return errs

/-! ## Pure-Lean Lexicon v1 Data Validator (Records, Query Params, Procedure Inputs) -/

structure LexiconValidationFlags where
  allowLegacyBlob      : Bool := false
  allowLenientDatetime : Bool := false
  skipExternalRefs     : Bool := false
  externalSchemas      : List (String × Lean.Json) := []
  deriving Inhabited

def parseValidationFlags (flagsJson : Lean.Json) : LexiconValidationFlags := Id.run do
  let allowLegacy := (flagsJson.getObjValAs? Bool "allowLegacyBlob").toOption.getD false
  let allowLenient := (flagsJson.getObjValAs? Bool "allowLenientDatetime").toOption.getD false
  let skipExt := (flagsJson.getObjValAs? Bool "skipExternalRefs").toOption.getD false
  let mut extList : List (String × Lean.Json) := []
  if let .ok arr := (flagsJson.getObjValD "externalSchemas").getArr? then
    for item in arr do
      if let .ok sid := item.getObjValAs? String "id" then
        extList := extList ++ [(sid, item)]
  return {
    allowLegacyBlob := allowLegacy
    allowLenientDatetime := allowLenient
    skipExternalRefs := skipExt
    externalSchemas := extList
  }

private def mimeMatchesPattern (pattern mime : String) : Bool :=
  let pat := ((pattern.splitOn ";").headD "").trimAscii.toString.toLower
  let m := ((mime.splitOn ";").headD "").trimAscii.toString.toLower
  if pat == "*/*" || pat == "*" then true
  else if pat.endsWith "/*" then
    let pref := (pat.dropEnd 1).toString -- keeps trailing '/'
    m.startsWith pref
  else pat == m

private def normalizeUnionRef (currentSchemaId refStr : String) : String :=
  if refStr == "#main" then currentSchemaId
  else if refStr.startsWith "#" then currentSchemaId ++ refStr
  else if refStr.endsWith "#main" then (refStr.dropEnd 5).toString
  else refStr

private def resolveTargetDef
    (currentSchema : Lean.Json)
    (lookupExternal : String → Option Lean.Json)
    (flags : LexiconValidationFlags)
    (refStr : String) : Except Bool (Lean.Json × Lean.Json) := do
  -- `Except.error true` means skipped via `skipExternalRefs`; `Except.error false` means unresolved error
  if refStr.startsWith "#" then
    let defName := (refStr.drop 1).toString
    match (currentSchema.getObjValD "defs").getObjVal? defName with
    | .ok target => return (currentSchema, target)
    | .error _ => throw false
  else
    let (extNsid, defName) :=
      match refStr.splitOn "#" with
      | [n] => (n, "main")
      | n :: d :: _ => (n, if d.isEmpty then "main" else d)
      | [] => ("", "main")
    let curId := (currentSchema.getObjValAs? String "id").toOption.getD ""
    let targetSchemaOpt :=
      if extNsid == curId then some currentSchema
      else
        match (flags.externalSchemas.find? (fun (k, _) => k == extNsid)).map (·.2) with
        | some s => some s
        | none => lookupExternal extNsid
    match targetSchemaOpt with
    | none =>
      if flags.skipExternalRefs then throw true else throw false
    | some extSchema =>
      match (extSchema.getObjValD "defs").getObjVal? defName with
      | .ok target => return (extSchema, target)
      | .error _ => throw false

def validateValueAgainstSchema
    (fuel : Nat)
    (currentSchema : Lean.Json)
    (lookupExternal : String → Option Lean.Json)
    (flags : LexiconValidationFlags)
    (inQueryParams : Bool)
    (path : String)
    (fieldSchema : Lean.Json)
    (val : Lean.Json) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 => Id.run do
    let fType := (fieldSchema.getObjValAs? String "type").toOption.getD ""
    let mut errs : List String := []
    match fType with
    | "string" =>
      let some s := val.getStr?.toOption
        | return [s!"{path}: expected string"]
      let byteLen := Int.ofNat s.toUTF8.size
      let charLen := Int.ofNat s.toList.length
      if let some minL := (fieldSchema.getObjVal? "minLength").toOption.bind jsonExactInt? then
        if byteLen < minL then
          errs := errs ++ [s!"{path}: string UTF-8 length {byteLen} is below minLength {minL}"]
      if let some maxL := (fieldSchema.getObjVal? "maxLength").toOption.bind jsonExactInt? then
        if byteLen > maxL then
          errs := errs ++ [s!"{path}: string UTF-8 length {byteLen} exceeds maxLength {maxL}"]
      if let some minG := (fieldSchema.getObjVal? "minGraphemes").toOption.bind jsonExactInt? then
        if charLen < minG then
          errs := errs ++ [s!"{path}: grapheme length {charLen} is below minGraphemes {minG}"]
      if let some maxG := (fieldSchema.getObjVal? "maxGraphemes").toOption.bind jsonExactInt? then
        if charLen > maxG then
          errs := errs ++ [s!"{path}: grapheme length {charLen} exceeds maxGraphemes {maxG}"]
      if let some cStr := (fieldSchema.getObjVal? "const").toOption.bind (·.getStr?.toOption) then
        if s != cStr then
          errs := errs ++ [s!"{path}: value '{s}' does not match const '{cStr}'"]
      if let some enumVals := (fieldSchema.getObjVal? "enum").toOption.bind jsonStringArray? then
        if !enumVals.any (· == s) then
          errs := errs ++ [s!"{path}: value '{s}' is not in allowed enum"]
      if let some fmt := (fieldSchema.getObjVal? "format").toOption.bind (·.getStr?.toOption) then
        if !isValidStringFormat fmt s flags.allowLenientDatetime then
          errs := errs ++ [s!"{path}: value '{s}' is not a valid '{fmt}'"]

    | "integer" =>
      let ivOpt : Option Int :=
        match jsonExactInt? val with
        | some i => some i
        | none =>
          if inQueryParams then
            val.getStr?.toOption.bind String.toInt?
          else none
      let some iv := ivOpt
        | return [s!"{path}: expected integer"]
      if let some minV := (fieldSchema.getObjVal? "minimum").toOption.bind jsonExactInt? then
        if iv < minV then
          errs := errs ++ [s!"{path}: integer {iv} is below minimum {minV}"]
      if let some maxV := (fieldSchema.getObjVal? "maximum").toOption.bind jsonExactInt? then
        if iv > maxV then
          errs := errs ++ [s!"{path}: integer {iv} exceeds maximum {maxV}"]
      if let some cInt := (fieldSchema.getObjVal? "const").toOption.bind jsonExactInt? then
        if iv != cInt then
          errs := errs ++ [s!"{path}: integer {iv} does not match const {cInt}"]
      if let .ok (.arr enumArr) := fieldSchema.getObjVal? "enum" then
        let allowed := enumArr.toList.filterMap jsonExactInt?
        if !allowed.any (· == iv) then
          errs := errs ++ [s!"{path}: integer {iv} is not in allowed enum"]

    | "boolean" =>
      let bvOpt : Option Bool :=
        match val.getBool?.toOption with
        | some b => some b
        | none =>
          if inQueryParams then
            match val.getStr?.toOption with
            | some "true" => some true
            | some "false" => some false
            | _ => none
          else none
      let some bv := bvOpt
        | return [s!"{path}: expected boolean"]
      if let some cBool := (fieldSchema.getObjVal? "const").toOption.bind (·.getBool?.toOption) then
        if bv != cBool then
          errs := errs ++ [s!"{path}: boolean {bv} does not match const {cBool}"]

    | "bytes" =>
      let some b64Str := (val.getObjVal? "$bytes").toOption.bind (·.getStr?.toOption)
        | return [path ++ ": expected bytes object {\"$bytes\": \"<base64>\"}"]
      let some raw := base64DecodeAny b64Str
        | return [s!"{path}: invalid base64 in $bytes"]
      let len := Int.ofNat raw.size
      if let some minL := (fieldSchema.getObjVal? "minLength").toOption.bind jsonExactInt? then
        if len < minL then
          errs := errs ++ [s!"{path}: byte length {len} is below minLength {minL}"]
      if let some maxL := (fieldSchema.getObjVal? "maxLength").toOption.bind jsonExactInt? then
        if len > maxL then
          errs := errs ++ [s!"{path}: byte length {len} exceeds maxLength {maxL}"]

    | "cid-link" =>
      let some linkStr := (val.getObjVal? "$link").toOption.bind (·.getStr?.toOption)
        | return [path ++ ": expected cid-link object {\"$link\": \"<cid>\"}"]
      if !isValidCidString linkStr then
        errs := errs ++ [s!"{path}: invalid CID '{linkStr}' in $link"]

    | "blob" =>
      let some pairs := jsonObjPairs? val
        | return [s!"{path}: expected blob object"]
      let isTypedBlob := (val.getObjValAs? String "$type").toOption == some "blob"
      if isTypedBlob then
        let refLink := ((val.getObjValD "ref").getObjValAs? String "$link").toOption
        match refLink with
        | none => errs := errs ++ [s!"{path}.ref: blob requires 'ref' cid-link"]
        | some cidS =>
          if !isValidCidString cidS then
            errs := errs ++ [s!"{path}.ref.$link: invalid blob CID '{cidS}'"]
        match (val.getObjValAs? String "mimeType").toOption with
        | none => errs := errs ++ [s!"{path}.mimeType: missing required blob mimeType"]
        | some mime =>
          if mime.trimAscii.toString.isEmpty then
            errs := errs ++ [s!"{path}.mimeType: cannot be empty"]
          if let some patterns := (fieldSchema.getObjVal? "accept").toOption.bind jsonStringArray? then
            if !patterns.isEmpty && !patterns.any (fun p => mimeMatchesPattern p mime) then
              errs := errs ++ [s!"{path}.mimeType: '{mime}' is not accepted by schema"]
        match (val.getObjVal? "size").toOption.bind jsonExactInt? with
        | none => errs := errs ++ [s!"{path}.size: missing required integer blob size"]
        | some sz =>
          if sz < 0 then
            errs := errs ++ [s!"{path}.size: blob size cannot be negative"]
          if let some maxSz := (fieldSchema.getObjVal? "maxSize").toOption.bind jsonExactInt? then
            if sz > maxSz then
              errs := errs ++ [s!"{path}.size: blob size {sz} exceeds maxSize {maxSz}"]
      else if (pairs.any (fun (k, _) => k == "cid")) && flags.allowLegacyBlob then
        let cidS := (val.getObjValAs? String "cid").toOption.getD ""
        if !isValidCidString cidS then
          errs := errs ++ [s!"{path}.cid: invalid legacy blob CID '{cidS}'"]
        if let some mime := (val.getObjValAs? String "mimeType").toOption then
          if let some patterns := (fieldSchema.getObjVal? "accept").toOption.bind jsonStringArray? then
            if !patterns.isEmpty && !patterns.any (fun p => mimeMatchesPattern p mime) then
              errs := errs ++ [s!"{path}.mimeType: '{mime}' is not accepted by schema"]
      else
        errs := errs ++ [s!"{path}: expected ATProto blob object with \"$type\": \"blob\""]

    | "array" =>
      let itemsSch := fieldSchema.getObjValD "items"
      let arrOpt : Option (List Lean.Json) :=
        match val.getArr?.toOption with
        | some a => some a.toList
        | none => if inQueryParams then some [val] else none
      let some items := arrOpt
        | return [s!"{path}: expected array"]
      let len := Int.ofNat items.length
      if let some minL := (fieldSchema.getObjVal? "minLength").toOption.bind jsonExactInt? then
        if len < minL then
          errs := errs ++ [s!"{path}: array length {len} is below minLength {minL}"]
      if let some maxL := (fieldSchema.getObjVal? "maxLength").toOption.bind jsonExactInt? then
        if len > maxL then
          errs := errs ++ [s!"{path}: array length {len} exceeds maxLength {maxL}"]
      for (elem, idx) in items.zipIdx do
        errs := errs ++ validateValueAgainstSchema fuel' currentSchema lookupExternal flags inQueryParams s!"{path}[{idx}]" itemsSch elem

    | "object" | "params" =>
      let isParams := fType == "params" || inQueryParams
      let some valPairs := jsonObjPairs? val
        | return [s!"{path}: expected object"]
      let reqList := ((fieldSchema.getObjVal? "required").toOption.bind jsonStringArray?).getD []
      let nulList := ((fieldSchema.getObjVal? "nullable").toOption.bind jsonStringArray?).getD []
      let propPairs := ((fieldSchema.getObjVal? "properties").toOption.bind jsonObjPairs?).getD []
      for reqKey in reqList do
        match valPairs.find? (fun (k, _) => k == reqKey) with
        | none =>
          errs := errs ++ [s!"{path}.{reqKey}: missing required field"]
        | some (_, fv) =>
          if fv.isNull && !nulList.any (· == reqKey) then
            errs := errs ++ [s!"{path}.{reqKey}: field is required and not nullable"]
      for (vk, vv) in valPairs do
        if vv.isNull then
          if !nulList.any (· == vk) then
            if propPairs.any (fun (pk, _) => pk == vk) then
              errs := errs ++ [s!"{path}.{vk}: null is not permitted unless field is nullable"]
        else if let some (_, propSch) := propPairs.find? (fun (pk, _) => pk == vk) then
          errs := errs ++ validateValueAgainstSchema fuel' currentSchema lookupExternal flags isParams s!"{path}.{vk}" propSch vv
        else if !isParams then
          -- Extra properties in ATProto records must still obey the ATProto CBOR data model (no floats)
          if let .error dmErr := CborVal.fromJson vv then
            errs := errs ++ [s!"{path}.{vk}: {dmErr}"]

    | "ref" =>
      let refStr := (fieldSchema.getObjValAs? String "ref").toOption.getD ""
      match resolveTargetDef currentSchema lookupExternal flags refStr with
      | .error true => pure ()
      | .error false => errs := errs ++ [s!"{path}: unresolved Lexicon ref '{refStr}'"]
      | .ok (targetSchema, targetDef) =>
        errs := errs ++ validateValueAgainstSchema fuel' targetSchema lookupExternal flags inQueryParams path targetDef val

    | "union" =>
      let some _ := jsonObjPairs? val
        | return [s!"{path}: union value must be an object with '$type'"]
      let some rawType := (val.getObjValAs? String "$type").toOption
        | return [s!"{path}: union object is missing '$type'"]
      let curId := (currentSchema.getObjValAs? String "id").toOption.getD ""
      let normValType := normalizeUnionRef curId rawType
      let refs := ((fieldSchema.getObjVal? "refs").toOption.bind jsonStringArray?).getD []
      let closed := (fieldSchema.getObjValAs? Bool "closed").toOption.getD false
      match refs.find? (fun r => normalizeUnionRef curId r == normValType) with
      | some matchedRef =>
        match resolveTargetDef currentSchema lookupExternal flags matchedRef with
        | .error true => pure ()
        | .error false => errs := errs ++ [s!"{path}: unresolved union target '{matchedRef}'"]
        | .ok (targetSchema, targetDef) =>
          errs := errs ++ validateValueAgainstSchema fuel' targetSchema lookupExternal flags inQueryParams path targetDef val
      | none =>
        if closed then
          errs := errs ++ [s!"{path}: '$type' '{rawType}' is not permitted in closed union"]
        else
          if let .error dmErr := CborVal.fromJson val then
            errs := errs ++ [s!"{path}: {dmErr}"]

    | "token" =>
      if val.getStr?.toOption.isNone then
        errs := errs ++ [s!"{path}: token value must be a string"]

    | "unknown" =>
      if !inQueryParams then
        if let .error dmErr := CborVal.fromJson val then
          errs := errs ++ [s!"{path}: {dmErr}"]

    | other =>
      errs := errs ++ [s!"{path}: unsupported field type '{other}'"]

    return errs

/-- Validate an optional `rkey` against a record definition's `key` rule (`tid`, `nsid`, `literal:<x>`, `any`). -/
def validateRecordKeyAgainstDef (mainDef : Lean.Json) (rkeyOpt : Option String) : List String :=
  match rkeyOpt with
  | none => []
  | some rk =>
    if !Syntax.isValidRkey rk then
      [s!"rkey: '{rk}' is not a valid ATProto record-key"]
    else
      let keySpec := (mainDef.getObjValAs? String "key").toOption.getD "any"
      if keySpec == "tid" then
        if isValidTid rk then [] else [s!"rkey: '{rk}' must be a valid 13-char TID"]
      else if keySpec == "nsid" then
        if Syntax.isValidNsid rk then [] else [s!"rkey: '{rk}' must be a valid NSID"]
      else if keySpec.startsWith "literal:" then
        let want := (keySpec.drop 8).toString
        if rk == want then [] else [s!"rkey: expected literal '{want}', got '{rk}'"]
      else []

/-- Validate a record JSON value (and optional `rkey`) against a `type: "record"` Lexicon v1 schema. -/
def validateRecordAgainstSchema
    (schema : Lean.Json)
    (record : Lean.Json)
    (rkeyOpt : Option String := none)
    (lookupExternal : String → Option Lean.Json := fun _ => none)
    (flags : LexiconValidationFlags := {}) : List String := Id.run do
  let schemaId := (schema.getObjValAs? String "id").toOption.getD ""
  let mainDef := (schema.getObjValD "defs").getObjValD "main"
  if (mainDef.getObjValAs? String "type").toOption != some "record" then
    return [s!"schema '{schemaId}' main definition is not of type 'record'"]
  let mut errs := validateRecordKeyAgainstDef mainDef rkeyOpt
  if let .ok recType := record.getObjValAs? String "$type" then
    if !schemaId.isEmpty && recType != schemaId && recType != (schemaId ++ "#main") then
      errs := errs ++ [s!"record.$type: '{recType}' does not match schema id '{schemaId}'"]
  -- Special meta-validation when writing a `com.atproto.lexicon.schema` record itself!
  if schemaId == "com.atproto.lexicon.schema" then
    errs := errs ++ validateLexiconSchema record
    if let (some rk, .ok recId) := (rkeyOpt, record.getObjValAs? String "id") then
      if rk != recId then
        errs := errs ++ [s!"rkey '{rk}' must match schema id '{recId}' for com.atproto.lexicon.schema"]
  let recObjSchema := mainDef.getObjValD "record"
  errs := errs ++ validateValueAgainstSchema 48 schema lookupExternal flags false "record" recObjSchema record
  return errs

/-- Full `com.atproto.lexicon.validate` evaluation: validates `schema` and any supplied `record`, `params`, or `input`. -/
def evaluateLexiconValidate
    (schema : Lean.Json)
    (recordOpt : Option Lean.Json)
    (paramsOpt : Option Lean.Json)
    (inputOpt : Option Lean.Json)
    (lookupExternal : String → Option Lean.Json := fun _ => none)
    (flags : LexiconValidationFlags := {}) : (Bool × List String) := Id.run do
  let schemaErrs := validateLexiconSchema schema
  if !schemaErrs.isEmpty then
    return (false, schemaErrs)
  let mut errs : List String := []
  let mainDef := (schema.getObjValD "defs").getObjValD "main"
  let mainType := (mainDef.getObjValAs? String "type").toOption.getD ""

  if let some recVal := recordOpt then
    if mainType != "record" then
      errs := errs ++ [s!"record validation requires main type 'record', got '{mainType}'"]
    else
      errs := errs ++ validateRecordAgainstSchema schema recVal none lookupExternal flags

  if let some paramsVal := paramsOpt then
    if mainType != "query" && mainType != "procedure" && mainType != "subscription" then
      errs := errs ++ [s!"params validation requires query/procedure/subscription schema, got '{mainType}'"]
    else
      match mainDef.getObjVal? "parameters" with
      | .ok paramSch =>
        errs := errs ++ validateValueAgainstSchema 48 schema lookupExternal flags true "params" paramSch paramsVal
      | .error _ =>
        if let some ps := jsonObjPairs? paramsVal then
          if !ps.isEmpty then
            errs := errs ++ ["params: schema defines no parameters"]
        else
          errs := errs ++ ["params: expected JSON object"]

  if let some inputVal := inputOpt then
    if mainType != "procedure" then
      errs := errs ++ [s!"input validation requires main type 'procedure', got '{mainType}'"]
    else
      match (mainDef.getObjVal? "input").toOption.bind (fun i => (i.getObjVal? "schema").toOption) with
      | some inSch =>
        errs := errs ++ validateValueAgainstSchema 48 schema lookupExternal flags false "input" inSch inputVal
      | none =>
        errs := errs ++ ["input: procedure schema has no JSON input schema"]

  return (errs.isEmpty, errs)

/-! ## Schema Evolution Compatibility Analyzer (`check_compatibility`) -/

private def compareObjectProps (path : String) (oldObj newObj : Lean.Json) : (List String × List String) := Id.run do
  let mut breaking : List String := []
  let mut compatible : List String := []
  let oldReq := ((oldObj.getObjVal? "required").toOption.bind jsonStringArray?).getD []
  let newReq := ((newObj.getObjVal? "required").toOption.bind jsonStringArray?).getD []
  let oldNul := ((oldObj.getObjVal? "nullable").toOption.bind jsonStringArray?).getD []
  let newNul := ((newObj.getObjVal? "nullable").toOption.bind jsonStringArray?).getD []
  let oldProps := ((oldObj.getObjVal? "properties").toOption.bind jsonObjPairs?).getD []
  let newProps := ((newObj.getObjVal? "properties").toOption.bind jsonObjPairs?).getD []

  for (ok, ov) in oldProps do
    match newProps.find? (fun (nk, _) => nk == ok) with
    | none =>
      breaking := breaking ++ [s!"{path}.{ok}: removed existing property"]
    | some (_, nv) =>
      let oType := (ov.getObjValAs? String "type").toOption.getD ""
      let nType := (nv.getObjValAs? String "type").toOption.getD ""
      if oType != nType then
        breaking := breaking ++ [s!"{path}.{ok}: changed field type from '{oType}' to '{nType}'"]
      if !oldReq.any (· == ok) && newReq.any (· == ok) then
        breaking := breaking ++ [s!"{path}.{ok}: made optional property required"]
      if oldReq.any (· == ok) && !newReq.any (· == ok) then
        compatible := compatible ++ [s!"{path}.{ok}: relaxed required property to optional"]
      if oldNul.any (· == ok) && !newNul.any (· == ok) then
        breaking := breaking ++ [s!"{path}.{ok}: removed nullable allowance"]
      if !oldNul.any (· == ok) && newNul.any (· == ok) then
        compatible := compatible ++ [s!"{path}.{ok}: added nullable allowance"]
      for maxField in ["maxLength", "maxGraphemes", "maximum", "maxSize"] do
        if let (some oMax, some nMax) := ((ov.getObjVal? maxField).toOption.bind jsonExactInt?, (nv.getObjVal? maxField).toOption.bind jsonExactInt?) then
          if nMax < oMax then
            breaking := breaking ++ [s!"{path}.{ok}.{maxField}: tightened upper bound from {oMax} to {nMax}"]
          else if nMax > oMax then
            compatible := compatible ++ [s!"{path}.{ok}.{maxField}: widened upper bound from {oMax} to {nMax}"]
      for minField in ["minLength", "minGraphemes", "minimum"] do
        if let (some oMin, some nMin) := ((ov.getObjVal? minField).toOption.bind jsonExactInt?, (nv.getObjVal? minField).toOption.bind jsonExactInt?) then
          if nMin > oMin then
            breaking := breaking ++ [s!"{path}.{ok}.{minField}: raised lower bound from {oMin} to {nMin}"]
          else if nMin < oMin then
            compatible := compatible ++ [s!"{path}.{ok}.{minField}: lowered lower bound from {oMin} to {nMin}"]

  for (nk, _) in newProps do
    if !oldProps.any (fun (ok, _) => ok == nk) then
      if newReq.any (· == nk) then
        breaking := breaking ++ [s!"{path}.{nk}: added new required property (breaks existing writers/readers)"]
      else
        compatible := compatible ++ [s!"{path}.{nk}: added new optional property"]

  return (breaking, compatible)

/-- Compare two versions of a Lexicon v1 schema and report breaking vs backward-compatible changes. -/
def checkLexiconCompatibility (oldSchema newSchema : Lean.Json) : Lean.Json := Id.run do
  let mut breaking : List String := []
  let mut compatible : List String := []

  let oldId := (oldSchema.getObjValAs? String "id").toOption.getD ""
  let newId := (newSchema.getObjValAs? String "id").toOption.getD ""
  if oldId != newId then
    breaking := breaking ++ [s!"id: changed NSID from '{oldId}' to '{newId}'"]

  let oldDefs := (jsonObjPairs? (oldSchema.getObjValD "defs")).getD []
  let newDefs := (jsonObjPairs? (newSchema.getObjValD "defs")).getD []

  for (dName, oDef) in oldDefs do
    match newDefs.find? (fun (nk, _) => nk == dName) with
    | none =>
      breaking := breaking ++ [s!"defs.{dName}: removed definition"]
    | some (_, nDef) =>
      let oType := (oDef.getObjValAs? String "type").toOption.getD ""
      let nType := (nDef.getObjValAs? String "type").toOption.getD ""
      if oType != nType then
        breaking := breaking ++ [s!"defs.{dName}: changed definition type from '{oType}' to '{nType}'"]
      else if oType == "record" then
        let oKey := (oDef.getObjValAs? String "key").toOption.getD "any"
        let nKey := (nDef.getObjValAs? String "key").toOption.getD "any"
        if oKey != nKey then
          breaking := breaking ++ [s!"defs.{dName}.key: changed record key from '{oKey}' to '{nKey}'"]
        let (b, c) := compareObjectProps s!"defs.{dName}.record" (oDef.getObjValD "record") (nDef.getObjValD "record")
        breaking := breaking ++ b
        compatible := compatible ++ c
      else if oType == "object" || oType == "params" then
        let (b, c) := compareObjectProps s!"defs.{dName}" oDef nDef
        breaking := breaking ++ b
        compatible := compatible ++ c
      else if oType == "query" || oType == "procedure" then
        if (oDef.getObjVal? "parameters").isOk || (nDef.getObjVal? "parameters").isOk then
          let (b, c) := compareObjectProps s!"defs.{dName}.parameters" (oDef.getObjValD "parameters") (nDef.getObjValD "parameters")
          breaking := breaking ++ b
          compatible := compatible ++ c
        if (oDef.getObjVal? "input").isOk || (nDef.getObjVal? "input").isOk then
          let (b, c) := compareObjectProps s!"defs.{dName}.input.schema"
            ((oDef.getObjValD "input").getObjValD "schema")
            ((nDef.getObjValD "input").getObjValD "schema")
          breaking := breaking ++ b
          compatible := compatible ++ c
        if (oDef.getObjVal? "output").isOk || (nDef.getObjVal? "output").isOk then
          let (b, c) := compareObjectProps s!"defs.{dName}.output.schema"
            ((oDef.getObjValD "output").getObjValD "schema")
            ((nDef.getObjValD "output").getObjValD "schema")
          breaking := breaking ++ b
          compatible := compatible ++ c

  for (nName, _) in newDefs do
    if !oldDefs.any (fun (ok, _) => ok == nName) then
      compatible := compatible ++ [s!"defs.{nName}: added new definition"]

  let isCompat := breaking.isEmpty
  let summary :=
    if isCompat && compatible.isEmpty then "Schemas are identical or have no structural differences."
    else if isCompat then s!"Backward-compatible evolution ({compatible.length} non-breaking change(s))."
    else s!"Breaking schema change detected ({breaking.length} breaking, {compatible.length} non-breaking)."

  return Lean.Json.mkObj [
    ("compatible", .bool isCompat),
    ("breakingChanges", .arr (breaking.map Lean.Json.str).toArray),
    ("nonBreakingChanges", .arr (compatible.map Lean.Json.str).toArray),
    ("summary", .str summary)
  ]

/-! ## ATProto OAuth 2.1 `permission-set` Rule Extraction & Discovery -/

structure PermissionEntry where
  resource    : String            -- "repo" | "rpc" | "blob" | "account" | "identity"
  actions     : List String := [] -- e.g. ["create", "update", "delete"]
  collections : List String := [] -- e.g. ["app.bsky.feed.post"] or ["*"]
  lxms        : List String := [] -- e.g. ["app.bsky.feed.getTimeline"] or ["*"]
  accept      : List String := [] -- e.g. ["image/*", "video/*"]
  aud         : Option String := none
  inheritAud  : Bool := false
  deriving Inhabited

def extractPermissionEntries (schema : Lean.Json) : List PermissionEntry := Id.run do
  let mainDef := (schema.getObjValD "defs").getObjValD "main"
  if (mainDef.getObjValAs? String "type").toOption != some "permission-set" then
    return []
  let some perms := (mainDef.getObjValD "permissions").getArr?.toOption
    | return []
  let mut out : List PermissionEntry := []
  for p in perms do
    let res := (p.getObjValAs? String "resource").toOption.getD ""
    let acts := ((p.getObjVal? "action").toOption.bind jsonStringArray?).getD []
    let cols := ((p.getObjVal? "collection").toOption.bind jsonStringArray?).getD []
    let lxms := ((p.getObjVal? "lxm").toOption.bind jsonStringArray?).getD []
    let accs := ((p.getObjVal? "accept").toOption.bind jsonStringArray?).getD []
    let aud := (p.getObjValAs? String "aud").toOption
    let inh := (p.getObjValAs? Bool "inheritAud").toOption.getD false
    out := out ++ [{
      resource := res
      actions := acts
      collections := cols
      lxms := lxms
      accept := accs
      aud := aud
      inheritAud := inh
    }]
  return out

/-- Check whether a `permission-set` schema covers any/all of the requested collections and XRPC methods. -/
def permissionSetCoverage (schema : Lean.Json) (wantCollections wantMethods : List String) : (List String × List String) := Id.run do
  let entries := extractPermissionEntries schema
  let coveredCols := wantCollections.filter fun col =>
    entries.any fun e => e.resource == "repo" && (e.collections.any (fun c => c == "*" || c == col))
  let coveredMethods := wantMethods.filter fun m =>
    entries.any fun e => e.resource == "rpc" && (e.lxms.any (fun l => l == "*" || l == m))
  return (coveredCols, coveredMethods)

/-! ## Markdown (`llms.txt`) Documentation Renderer for Lexicon Schemas -/

def renderLexiconMarkdown (nsid uri cid authorityDid : String) (schema : Lean.Json) : String := Id.run do
  let mainDef := (schema.getObjValD "defs").getObjValD "main"
  let mainType := (mainDef.getObjValAs? String "type").toOption.getD "defs"
  let topDesc := (schema.getObjValAs? String "description").toOption.orElse
    (fun _ => (mainDef.getObjValAs? String "description").toOption) |>.getD s!"AT Protocol Lexicon schema `{nsid}`."
  let mut md :=
    s!"# {nsid}\n\n" ++
    s!"{topDesc}\n\n" ++
    s!"- **Lexicon Version**: 1\n" ++
    s!"- **Primary Type**: `{mainType}`\n" ++
    s!"- **Authority DID**: `{authorityDid}`\n" ++
    s!"- **AT-URI**: `{uri}`\n" ++
    s!"- **CID**: `{cid}`\n\n" ++
    "## Definitions\n\n"

  let defsPairs := (jsonObjPairs? (schema.getObjValD "defs")).getD []
  for (dName, dVal) in defsPairs do
    let dType := (dVal.getObjValAs? String "type").toOption.getD "unknown"
    let dDesc := (dVal.getObjValAs? String "description").toOption.getD ""
    md := md ++ s!"### `{dName}` (`{dType}`)\n\n"
    if !dDesc.isEmpty then
      md := md ++ s!"{dDesc}\n\n"
    if dType == "record" then
      let kSpec := (dVal.getObjValAs? String "key").toOption.getD "any"
      md := md ++ s!"- **Record Key**: `{kSpec}`\n"
      let recObj := dVal.getObjValD "record"
      let reqs := ((recObj.getObjVal? "required").toOption.bind jsonStringArray?).getD []
      let props := ((recObj.getObjVal? "properties").toOption.bind jsonObjPairs?).getD []
      if !props.isEmpty then
        md := md ++ "\n| Field | Type | Required | Description |\n|-------|------|----------|-------------|\n"
        for (pk, pv) in props do
          let pt := (pv.getObjValAs? String "type").toOption.getD "unknown"
          let pf := (pv.getObjValAs? String "format").toOption.map (fun f => s!" ({f})") |>.getD ""
          let pr := if reqs.any (· == pk) then "Yes" else "No"
          let pd := (pv.getObjValAs? String "description").toOption.getD ""
          md := md ++ s!"| `{pk}` | `{pt}{pf}` | {pr} | {pd} |\n"
        md := md ++ "\n"
    else if dType == "permission-set" then
      let title := (dVal.getObjValAs? String "title").toOption.getD nsid
      md := md ++ s!"- **Title**: {title}\n- **OAuth Scope**: `include:{nsid}`\n\n"

  md := md ++ "## Raw Lexicon Schema (JSON)\n\n```json\n" ++ schema.pretty ++ "\n```\n"
  return md

/-! ## Built-in Core ATProto, Bluesky, Permission-Set & Lexicon Garden Registry -/

private def mkSimpleQuerySchema (id desc : String) (reqParams : List String := []) (paramProps : List (String × Lean.Json) := []) : Lean.Json :=
  let paramsField : List (String × Lean.Json) :=
    if paramProps.isEmpty && reqParams.isEmpty then []
    else [("parameters", Lean.Json.mkObj [
      ("type", .str "params"),
      ("required", .arr (reqParams.map Lean.Json.str).toArray),
      ("properties", Lean.Json.mkObj paramProps)
    ])]
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str id),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj ([
        ("type", .str "query"),
        ("description", .str desc),
        ("output", Lean.Json.mkObj [("encoding", .str "application/json")])
      ] ++ paramsField))
    ])
  ]

private def mkSimpleProcSchema (id desc : String) (reqFields : List String := []) (inProps : List (String × Lean.Json) := []) : Lean.Json :=
  let inputField : List (String × Lean.Json) :=
    if inProps.isEmpty && reqFields.isEmpty then []
    else [("input", Lean.Json.mkObj [
      ("encoding", .str "application/json"),
      ("schema", Lean.Json.mkObj [
        ("type", .str "object"),
        ("required", .arr (reqFields.map Lean.Json.str).toArray),
        ("properties", Lean.Json.mkObj inProps)
      ])
    ])]
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str id),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj ([
        ("type", .str "procedure"),
        ("description", .str desc),
        ("output", Lean.Json.mkObj [("encoding", .str "application/json")])
      ] ++ inputField))
    ])
  ]

private def strProp (fmtOpt : Option String := none) (maxLenOpt : Option Nat := none) (maxGraphOpt : Option Nat := none) : Lean.Json := Id.run do
  let mut fs : List (String × Lean.Json) := [("type", .str "string")]
  if let some f := fmtOpt then fs := fs ++ [("format", .str f)]
  if let some m := maxLenOpt then fs := fs ++ [("maxLength", .num m)]
  if let some g := maxGraphOpt then fs := fs ++ [("maxGraphemes", .num g)]
  return Lean.Json.mkObj fs

private def intProp (minOpt : Option Int := none) (maxOpt : Option Int := none) : Lean.Json := Id.run do
  let mut fs : List (String × Lean.Json) := [("type", .str "integer")]
  if let some lo := minOpt then fs := fs ++ [("minimum", .num ⟨lo, 0⟩)]
  if let some hi := maxOpt then fs := fs ++ [("maximum", .num ⟨hi, 0⟩)]
  return Lean.Json.mkObj fs

def builtinLexiconSchemas : List Lean.Json := [
  -- com.atproto.lexicon.schema
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "com.atproto.lexicon.schema"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "Representation of Lexicon schemas themselves, when published as atproto records."),
        ("key", .str "nsid"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("required", .arr #[.str "lexicon"]),
          ("properties", Lean.Json.mkObj [
            ("lexicon", intProp (some 1) (some 1))
          ])
        ])
      ])
    ])
  ],
  -- com.atproto.lexicon.resolveLexicon
  mkSimpleQuerySchema "com.atproto.lexicon.resolveLexicon" "Resolves an atproto lexicon (NSID) to a schema."
    ["nsid"] [("nsid", strProp (some "nsid"))],
  -- com.atproto.lexicon.validate
  mkSimpleProcSchema "com.atproto.lexicon.validate" "Validate a Lexicon v1 schema and optional record, params, or input."
    ["schema"] [("schema", Lean.Json.mkObj [("type", .str "unknown")]),
                ("record", Lean.Json.mkObj [("type", .str "unknown")]),
                ("params", Lean.Json.mkObj [("type", .str "unknown")]),
                ("input", Lean.Json.mkObj [("type", .str "unknown")]),
                ("flags", Lean.Json.mkObj [("type", .str "unknown")])],
  -- garden.lexicon.browse
  mkSimpleQuerySchema "garden.lexicon.browse" "Browse indexed lexicons whose NSID begins with a segment-aligned prefix."
    ["prefix"] [("prefix", strProp), ("lexiconType", strProp ( none ) (some 32)),
                ("limit", intProp (some 1) (some 100)), ("cursor", strProp none (some 1024))],
  -- com.atproto.repo.strongRef
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "com.atproto.repo.strongRef"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "object"),
        ("description", .str "A URI with a content-hash fingerprint."),
        ("required", .arr #[.str "uri", .str "cid"]),
        ("properties", Lean.Json.mkObj [
          ("uri", strProp (some "at-uri")),
          ("cid", strProp (some "cid"))
        ])
      ])
    ])
  ],
  -- Core com.atproto.repo / server / identity / sync / label / admin / space methods
  mkSimpleProcSchema "com.atproto.repo.createRecord" "Create a single new repository record."
    ["repo", "collection", "record"]
    [("repo", strProp (some "at-identifier")), ("collection", strProp (some "nsid")),
     ("rkey", strProp (some "record-key")), ("validate", Lean.Json.mkObj [("type", .str "boolean")]),
     ("record", Lean.Json.mkObj [("type", .str "unknown")])],
  mkSimpleProcSchema "com.atproto.repo.putRecord" "Write a repository record, creating or updating it as needed."
    ["repo", "collection", "rkey", "record"]
    [("repo", strProp (some "at-identifier")), ("collection", strProp (some "nsid")),
     ("rkey", strProp (some "record-key")), ("validate", Lean.Json.mkObj [("type", .str "boolean")]),
     ("record", Lean.Json.mkObj [("type", .str "unknown")])],
  mkSimpleProcSchema "com.atproto.repo.deleteRecord" "Delete a repository record, or ensure it doesn't exist."
    ["repo", "collection", "rkey"]
    [("repo", strProp (some "at-identifier")), ("collection", strProp (some "nsid")), ("rkey", strProp (some "record-key"))],
  mkSimpleProcSchema "com.atproto.repo.applyWrites" "Apply a batch transaction of repository creates, updates, and deletes."
    ["repo", "writes"]
    [("repo", strProp (some "at-identifier")), ("validate", Lean.Json.mkObj [("type", .str "boolean")]),
     ("writes", Lean.Json.mkObj [("type", .str "array"), ("items", Lean.Json.mkObj [("type", .str "unknown")])])],
  mkSimpleQuerySchema "com.atproto.repo.getRecord" "Get a single record from a repository."
    ["repo", "collection", "rkey"]
    [("repo", strProp (some "at-identifier")), ("collection", strProp (some "nsid")), ("rkey", strProp (some "record-key"))],
  mkSimpleQuerySchema "com.atproto.repo.listRecords" "List a range of records in a repository, matching a specific collection."
    ["repo", "collection"]
    [("repo", strProp (some "at-identifier")), ("collection", strProp (some "nsid")), ("limit", intProp (some 1) (some 100))],
  mkSimpleQuerySchema "com.atproto.repo.describeRepo" "Get information about an account and repository."
    ["repo"] [("repo", strProp (some "at-identifier"))],
  mkSimpleQuerySchema "com.atproto.server.describeServer" "Describes the server's account creation requirements and capabilities.",
  mkSimpleProcSchema "com.atproto.server.createAccount" "Create an account. Implemented by PDS."
    ["handle"] [("handle", strProp (some "handle")), ("email", strProp), ("did", strProp (some "did"))],
  mkSimpleProcSchema "com.atproto.server.createSession" "Create an authentication session."
    ["identifier", "password"] [("identifier", strProp), ("password", strProp)],
  mkSimpleQuerySchema "com.atproto.server.getSession" "Get information about the current auth session.",
  mkSimpleProcSchema "com.atproto.server.reserveSigningKey" "Reserve a repo signing key, for use with account creation."
    [] [("did", strProp (some "did"))],
  mkSimpleProcSchema "com.atproto.server.reserveKemKey" "Reserve a KEM key (#atproto_kem) for use with account creation and spaces."
    [] [("did", strProp (some "did"))],
  mkSimpleQuerySchema "com.atproto.identity.resolveHandle" "Resolves a handle (domain name) to a DID."
    ["handle"] [("handle", strProp (some "handle"))],
  mkSimpleQuerySchema "com.atproto.identity.resolveDid" "Resolves DID to DID document."
    ["did"] [("did", strProp (some "did"))],
  mkSimpleQuerySchema "com.atproto.identity.resolveIdentity" "Resolves an identity (DID or Handle) to a full identity."
    ["identifier"] [("identifier", strProp (some "at-identifier"))],
  mkSimpleProcSchema "com.atproto.identity.refreshIdentity" "Request that the server re-resolve an identity (DID and handle)."
    ["identifier"] [("identifier", strProp (some "at-identifier"))],
  mkSimpleQuerySchema "com.atproto.sync.getRepo" "Download a repository export as CAR file."
    ["did"] [("did", strProp (some "did")), ("since", strProp (some "tid"))],
  mkSimpleQuerySchema "com.atproto.sync.getCheckout" "Download a repository checkout as CAR file."
    ["did"] [("did", strProp (some "did"))],
  mkSimpleQuerySchema "com.atproto.sync.getHostStatus" "Returns information about a specified upstream host."
    ["hostname"] [("hostname", strProp)],
  mkSimpleQuerySchema "com.atproto.sync.listHosts" "Enumerates upstream hosts known to this server."
    [] [("limit", intProp (some 1) (some 1000)), ("cursor", strProp)],
  mkSimpleQuerySchema "com.atproto.label.queryLabels" "Find labels relevant to the provided AT-URI patterns."
    ["uriPatterns"] [("uriPatterns", Lean.Json.mkObj [("type", .str "array"), ("items", strProp)]),
                     ("sources", Lean.Json.mkObj [("type", .str "array"), ("items", strProp (some "did"))]),
                     ("limit", intProp (some 1) (some 250)), ("cursor", strProp)],
  mkSimpleProcSchema "com.atproto.admin.sendEmail" "Send email to a user's account email address."
    ["recipientDid", "content", "senderDid"]
    [("recipientDid", strProp (some "did")), ("content", strProp), ("senderDid", strProp (some "did")),
     ("subject", strProp), ("comment", strProp)],
  mkSimpleProcSchema "com.atproto.admin.updateAccountSigningKey" "Administrative action to update an account's signing key in their DID document."
    ["did", "signingKey"] [("did", strProp (some "did")), ("signingKey", strProp (some "did"))],
  -- ATProto Spaces core schemas
  mkSimpleProcSchema "com.atproto.space.createSpace" "Create a new space, with the authenticated account as its authority."
    ["spaceType", "policy"]
    [("spaceType", strProp (some "nsid")), ("skey", strProp (some "record-key")),
     ("policy", Lean.Json.mkObj [("type", .str "unknown")])],
  mkSimpleQuerySchema "com.atproto.space.getSpace" "Get a space and its policy."
    ["space"] [("space", strProp (some "space-ref"))],
  mkSimpleQuerySchema "com.atproto.space.listSpaces" "List spaces that the authenticated account has written to or is the authority for."
    [] [("spaceDid", strProp (some "did")), ("spaceType", strProp (some "nsid")), ("limit", intProp (some 1) (some 100))],
  mkSimpleProcSchema "com.atproto.space.createRecord" "Create a single new record in a space repo."
    ["space", "repo", "collection", "record"]
    [("space", strProp (some "space-ref")), ("repo", strProp (some "did")),
     ("collection", strProp (some "nsid")), ("rkey", strProp (some "record-key")),
     ("record", Lean.Json.mkObj [("type", .str "unknown")])],
  mkSimpleQuerySchema "com.atproto.space.listRecords" "List records in a space repo, optionally filtered by collection."
    ["space", "repo"]
    [("space", strProp (some "space-ref")), ("repo", strProp (some "did")), ("collection", strProp (some "nsid"))],
  mkSimpleQuerySchema "com.atproto.memberspace.listMembers" "List the members of a space with a memberspace policy."
    ["space"] [("space", strProp (some "space-ref"))],
  mkSimpleProcSchema "com.atproto.memberspace.putMembers" "Add or update members of a space with a memberspace policy."
    ["space", "members"]
    [("space", strProp (some "space-ref")),
     ("members", Lean.Json.mkObj [("type", .str "array"), ("items", Lean.Json.mkObj [("type", .str "unknown")])])],
  mkSimpleProcSchema "com.atproto.memberspace.removeMembers" "Remove members from a space with a memberspace policy."
    ["space", "dids"]
    [("space", strProp (some "space-ref")),
     ("dids", Lean.Json.mkObj [("type", .str "array"), ("items", strProp (some "did"))])],
  -- Core Bluesky Record Schemas
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.feed.post"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "Record containing a Bluesky post."),
        ("key", .str "tid"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("required", .arr #[.str "text", .str "createdAt"]),
          ("properties", Lean.Json.mkObj [
            ("text", strProp none (some 3000) (some 300)),
            ("createdAt", strProp (some "datetime")),
            ("langs", Lean.Json.mkObj [("type", .str "array"), ("maxLength", .num 3), ("items", strProp (some "language"))]),
            ("embed", Lean.Json.mkObj [("type", .str "unknown")]),
            ("facets", Lean.Json.mkObj [("type", .str "array"), ("items", Lean.Json.mkObj [("type", .str "unknown")])]),
            ("reply", Lean.Json.mkObj [("type", .str "unknown")])
          ])
        ])
      ])
    ])
  ],
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.feed.like"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "Record declaring a 'like' of a piece of subject content."),
        ("key", .str "tid"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("required", .arr #[.str "subject", .str "createdAt"]),
          ("properties", Lean.Json.mkObj [
            ("subject", Lean.Json.mkObj [("type", .str "ref"), ("ref", .str "com.atproto.repo.strongRef")]),
            ("createdAt", strProp (some "datetime"))
          ])
        ])
      ])
    ])
  ],
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.feed.repost"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "Record representing a 'repost' of an existing Bluesky post."),
        ("key", .str "tid"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("required", .arr #[.str "subject", .str "createdAt"]),
          ("properties", Lean.Json.mkObj [
            ("subject", Lean.Json.mkObj [("type", .str "ref"), ("ref", .str "com.atproto.repo.strongRef")]),
            ("createdAt", strProp (some "datetime"))
          ])
        ])
      ])
    ])
  ],
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.graph.follow"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "Record declaring a social 'follow' relationship of another account."),
        ("key", .str "tid"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("required", .arr #[.str "subject", .str "createdAt"]),
          ("properties", Lean.Json.mkObj [
            ("subject", strProp (some "did")),
            ("createdAt", strProp (some "datetime"))
          ])
        ])
      ])
    ])
  ],
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.actor.profile"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "record"),
        ("description", .str "A declaration of a Bluesky account profile."),
        ("key", .str "literal:self"),
        ("record", Lean.Json.mkObj [
          ("type", .str "object"),
          ("properties", Lean.Json.mkObj [
            ("displayName", strProp none (some 640) (some 64)),
            ("description", strProp none (some 2560) (some 256)),
            ("avatar", Lean.Json.mkObj [("type", .str "blob"), ("accept", .arr #[.str "image/png", .str "image/jpeg"]), ("maxSize", .num 1000000)]),
            ("banner", Lean.Json.mkObj [("type", .str "blob"), ("accept", .arr #[.str "image/png", .str "image/jpeg"]), ("maxSize", .num 1000000)]),
            ("createdAt", strProp (some "datetime"))
          ])
        ])
      ])
    ])
  ],
  -- Core Bluesky OAuth 2.1 Permission Sets (`app.bsky.authCreatePosts`, `app.bsky.authFullApp`)
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.authCreatePosts"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "permission-set"),
        ("title", .str "Create Bluesky Posts"),
        ("detail", .str "Can create posts, postgates, and threadgates, but cannot update or delete existing posts."),
        ("permissions", .arr #[
          Lean.Json.mkObj [
            ("type", .str "permission"),
            ("resource", .str "rpc"),
            ("inheritAud", .bool true),
            ("lxm", .arr #[
              .str "app.bsky.video.uploadVideo",
              .str "app.bsky.video.getJobStatus",
              .str "app.bsky.video.getUploadLimits",
              .str "app.bsky.video.startUpload",
              .str "app.bsky.video.uploadPart",
              .str "app.bsky.video.finishUpload",
              .str "app.bsky.video.abortUpload",
              .str "app.bsky.video.getUploadStatus"
            ])
          ],
          Lean.Json.mkObj [
            ("type", .str "permission"),
            ("resource", .str "repo"),
            ("action", .arr #[.str "create"]),
            ("collection", .arr #[
              .str "app.bsky.feed.post",
              .str "app.bsky.feed.postgate",
              .str "app.bsky.feed.threadgate"
            ])
          ]
        ])
      ])
    ])
  ],
  Lean.Json.mkObj [
    ("lexicon", .num 1),
    ("id", .str "app.bsky.authFullApp"),
    ("defs", Lean.Json.mkObj [
      ("main", Lean.Json.mkObj [
        ("type", .str "permission-set"),
        ("title", .str "Full Bluesky Social App Permissions"),
        ("detail", .str "Manage all public content and interactions, private preferences and subscriptions, and Bluesky app features."),
        ("permissions", .arr #[
          Lean.Json.mkObj [
            ("type", .str "permission"),
            ("resource", .str "rpc"),
            ("inheritAud", .bool true),
            ("lxm", .arr #[
              .str "app.bsky.actor.getPreferences",
              .str "app.bsky.actor.putPreferences",
              .str "app.bsky.actor.getProfile",
              .str "app.bsky.actor.getProfiles",
              .str "app.bsky.feed.getTimeline",
              .str "app.bsky.feed.getAuthorFeed",
              .str "app.bsky.feed.getPostThread",
              .str "app.bsky.feed.getPosts",
              .str "app.bsky.graph.getFollowers",
              .str "app.bsky.graph.getFollows",
              .str "app.bsky.notification.listNotifications",
              .str "app.bsky.video.uploadVideo"
            ])
          ],
          Lean.Json.mkObj [
            ("type", .str "permission"),
            ("resource", .str "repo"),
            ("action", .arr #[.str "create", .str "update", .str "delete"]),
            ("collection", .arr #[
              .str "app.bsky.actor.profile",
              .str "app.bsky.actor.status",
              .str "app.bsky.feed.like",
              .str "app.bsky.feed.post",
              .str "app.bsky.feed.postgate",
              .str "app.bsky.feed.repost",
              .str "app.bsky.feed.threadgate",
              .str "app.bsky.graph.block",
              .str "app.bsky.graph.follow",
              .str "app.bsky.graph.list",
              .str "app.bsky.graph.listitem",
              .str "app.bsky.graph.starterpack"
            ])
          ],
          Lean.Json.mkObj [
            ("type", .str "permission"),
            ("resource", .str "blob"),
            ("accept", .arr #[.str "*/*"])
          ]
        ])
      ])
    ])
  ]
]

def builtinLexiconMap : Std.HashMap String Lean.Json := Id.run do
  let mut m : Std.HashMap String Lean.Json := {}
  for sch in builtinLexiconSchemas do
    if let .ok idStr := sch.getObjValAs? String "id" then
      m := m.insert idStr sch
  return m

end LeanPDS.ATProto.Lexicon
