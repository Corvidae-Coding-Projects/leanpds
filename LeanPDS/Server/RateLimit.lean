import Std.Sync.Mutex
import Std.Data.HashMap
import LeanPDS.Net.Http
import LeanPDS.Storage.Engine

namespace LeanPDS.Server

open LeanPDS.Net
open LeanPDS.Storage

structure TokenBucket where
  remaining : Nat
  resetSec  : Nat
  deriving Inhabited

structure RateLimitDecision where
  allowed   : Bool
  limit     : Nat
  remaining : Nat
  resetSec  : Nat
  retrySec  : Nat
  deriving Inhabited

def RateLimitDecision.toHeaders (d : RateLimitDecision) : List (String × String) :=
  let base := [
    ("RateLimit-Limit", toString d.limit),
    ("RateLimit-Remaining", toString d.remaining),
    ("RateLimit-Reset", toString d.resetSec)
  ]
  if d.allowed then base
  else base ++ [("Retry-After", toString (Nat.max 1 d.retrySec))]

/-- Pure fixed-window token bucket step. When `capacity == 0`, rate limiting for that tier is disabled. -/
def stepTokenBucket
    (buckets : Std.HashMap String TokenBucket)
    (key : String)
    (capacity : Nat)
    (windowSec : Nat)
    (cost : Nat)
    (nowSec : Nat) : Std.HashMap String TokenBucket × RateLimitDecision := Id.run do
  if capacity == 0 then
    return (buckets, {
      allowed := true, limit := 0, remaining := 0, resetSec := nowSec + windowSec, retrySec := 0
    })
  let mut map := buckets
  if map.size > 4096 then
    let mut pruned : Std.HashMap String TokenBucket := {}
    for (k, b) in map.toList do
      if b.resetSec > nowSec then
        pruned := pruned.insert k b
    map := pruned

  let cur : TokenBucket :=
    match map.get? key with
    | some b =>
      if nowSec >= b.resetSec then { remaining := capacity, resetSec := nowSec + windowSec }
      else b
    | none => { remaining := capacity, resetSec := nowSec + windowSec }

  if cost <= cur.remaining then
    let nextRem := cur.remaining - cost
    let updated := { cur with remaining := nextRem }
    return (map.insert key updated, {
      allowed := true
      limit := capacity
      remaining := nextRem
      resetSec := cur.resetSec
      retrySec := 0
    })
  else
    return (map.insert key cur, {
      allowed := false
      limit := capacity
      remaining := 0
      resetSec := cur.resetSec
      retrySec := if cur.resetSec > nowSec then cur.resetSec - nowSec else 1
    })

/-- Peek whether a bucket currently has at least `minNeeded` tokens without consuming any. -/
def peekTokenBucket
    (buckets : Std.HashMap String TokenBucket)
    (key : String)
    (capacity : Nat)
    (windowSec : Nat)
    (minNeeded : Nat)
    (nowSec : Nat) : RateLimitDecision :=
  if capacity == 0 then
    { allowed := true, limit := 0, remaining := 0, resetSec := nowSec + windowSec, retrySec := 0 }
  else
    let cur : TokenBucket :=
      match buckets.get? key with
      | some b =>
        if nowSec >= b.resetSec then { remaining := capacity, resetSec := nowSec + windowSec }
        else b
      | none => { remaining := capacity, resetSec := nowSec + windowSec }
    if minNeeded <= cur.remaining then
      { allowed := true, limit := capacity, remaining := cur.remaining, resetSec := cur.resetSec, retrySec := 0 }
    else
      { allowed := false, limit := capacity, remaining := 0, resetSec := cur.resetSec,
        retrySec := if cur.resetSec > nowSec then cur.resetSec - nowSec else 1 }

structure RateLimiterState where
  ipBuckets        : Std.HashMap String TokenBucket := {}
  loginFailBuckets : Std.HashMap String TokenBucket := {}
  writePtsBuckets  : Std.HashMap String TokenBucket := {}

def checkIpRateLimit
    (rlMutex : Std.Mutex RateLimiterState)
    (cfg : PdsConfig)
    (clientIp : String)
    (nowSec : Nat) : IO RateLimitDecision := do
  rlMutex.atomically do
    let rl ← get
    let (ipMap', dec) := stepTokenBucket rl.ipBuckets clientIp cfg.rateLimitPerMin 60 1 nowSec
    set { rl with ipBuckets := ipMap' }
    return dec

def checkLoginAllowed
    (rlMutex : Std.Mutex RateLimiterState)
    (cfg : PdsConfig)
    (clientIp : String)
    (identifier : String)
    (nowSec : Nat) : IO RateLimitDecision := do
  let key := s!"{clientIp}:{identifier.trimAscii.toString.toLower}"
  rlMutex.atomically do
    let rl ← get
    return peekTokenBucket rl.loginFailBuckets key cfg.loginRateLimitPer5Min 300 1 nowSec

def recordLoginFailure
    (rlMutex : Std.Mutex RateLimiterState)
    (cfg : PdsConfig)
    (clientIp : String)
    (identifier : String)
    (nowSec : Nat) : IO RateLimitDecision := do
  let key := s!"{clientIp}:{identifier.trimAscii.toString.toLower}"
  rlMutex.atomically do
    let rl ← get
    let (failMap', dec) := stepTokenBucket rl.loginFailBuckets key cfg.loginRateLimitPer5Min 300 1 nowSec
    set { rl with loginFailBuckets := failMap' }
    return dec

def checkAccountWritePoints
    (rlMutex : Std.Mutex RateLimiterState)
    (cfg : PdsConfig)
    (did : String)
    (points : Nat)
    (nowSec : Nat) : IO RateLimitDecision := do
  rlMutex.atomically do
    let rl ← get
    let (wpMap', dec) := stepTokenBucket rl.writePtsBuckets did cfg.writePointsPerHour 3600 points nowSec
    set { rl with writePtsBuckets := wpMap' }
    return dec

def rateLimitExceededResponse (dec : RateLimitDecision) (msg : String := "Rate limit exceeded; please slow down and retry") : HttpResponse :=
  HttpResponse.xrpcError 429 "RateLimitExceeded" msg dec.toHeaders

/-! ## OpenMetrics / Prometheus Exposition Renderer (`/metrics`) -/

def renderPrometheusMetrics (st : PdsState) (nowSec : Nat) : String := Id.run do
  let m := st.metrics
  let uptime := if nowSec >= m.startedAtSec then nowSec - m.startedAtSec else 0
  let totalAccounts := st.accounts.length
  let activeAccounts := (st.accounts.filter (·.active)).length
  let lastSeq := if st.nextSeq > 0 then st.nextSeq - 1 else 0
  let walEvents := st.walIndex.size
  let mut totalBlobs : Nat := 0
  let mut totalBlobBytes : Nat := 0
  let mut totalRecords : Nat := 0
  for acc in st.accounts do
    totalBlobs := totalBlobs + acc.blobs.length
    for b in acc.blobs do
      totalBlobBytes := totalBlobBytes + b.size
    totalRecords := totalRecords + acc.repo.mst.toList.length

  let lines : List String := [
    "# HELP leanpds_uptime_seconds Seconds since LeanPDS server startup.",
    "# TYPE leanpds_uptime_seconds gauge",
    s!"leanpds_uptime_seconds {uptime}",
    "# HELP leanpds_hosted_accounts_total Total hosted ATProto accounts.",
    "# TYPE leanpds_hosted_accounts_total gauge",
    s!"leanpds_hosted_accounts_total {totalAccounts}",
    "# HELP leanpds_active_accounts_total Active non-deactivated hosted accounts.",
    "# TYPE leanpds_active_accounts_total gauge",
    s!"leanpds_active_accounts_total {activeAccounts}",
    "# HELP leanpds_indexed_records_total Total live MST records across hosted repositories.",
    "# TYPE leanpds_indexed_records_total gauge",
    s!"leanpds_indexed_records_total {totalRecords}",
    "# HELP leanpds_blobs_stored_total Total media blobs stored across hosted accounts.",
    "# TYPE leanpds_blobs_stored_total gauge",
    s!"leanpds_blobs_stored_total {totalBlobs}",
    "# HELP leanpds_blobs_bytes_total Total media blob bytes stored on disk.",
    "# TYPE leanpds_blobs_bytes_total gauge",
    s!"leanpds_blobs_bytes_total {totalBlobBytes}",
    "# HELP leanpds_firehose_last_seq Latest emitted firehose sequence cursor.",
    "# TYPE leanpds_firehose_last_seq counter",
    s!"leanpds_firehose_last_seq {lastSeq}",
    "# HELP leanpds_wal_events_total Total retained firehose WAL events indexed.",
    "# TYPE leanpds_wal_events_total gauge",
    s!"leanpds_wal_events_total {walEvents}",
    "# HELP leanpds_http_requests_total Total HTTP/XRPC requests processed.",
    "# TYPE leanpds_http_requests_total counter",
    s!"leanpds_http_requests_total {m.httpRequests}",
    "# HELP leanpds_http_errors_total Total HTTP 4xx/5xx responses.",
    "# TYPE leanpds_http_errors_total counter",
    s!"leanpds_http_errors_total {m.httpErrors}",
    "# HELP leanpds_repo_commits_total Total signed repository commits executed.",
    "# TYPE leanpds_repo_commits_total counter",
    s!"leanpds_repo_commits_total {m.repoCommits}",
    "# HELP leanpds_proxy_requests_total Total upstream AppView/Chat/Labeler proxied requests.",
    "# TYPE leanpds_proxy_requests_total counter",
    s!"leanpds_proxy_requests_total {m.proxyRequests}",
    "# HELP leanpds_rate_limited_total Total requests rejected by token-bucket rate limiter.",
    "# TYPE leanpds_rate_limited_total counter",
    s!"leanpds_rate_limited_total {m.rateLimited}",
    "# HELP leanpds_active_http_connections Currently active HTTP worker connections.",
    "# TYPE leanpds_active_http_connections gauge",
    s!"leanpds_active_http_connections {m.activeHttpConns}",
    "# HELP leanpds_active_ws_subscribers Currently streaming WebSocket subscribeRepos clients.",
    "# TYPE leanpds_active_ws_subscribers gauge",
    s!"leanpds_active_ws_subscribers {m.activeWsClients}",
    ""
  ]
  return "\n".intercalate lines

end LeanPDS.Server
