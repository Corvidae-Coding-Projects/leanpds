namespace LeanPDS.ATProto.Syntax

private def isAsciiAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isAsciiLower (c : Char) : Bool :=
  'a' ≤ c && c ≤ 'z'

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiAlnum (c : Char) : Bool :=
  isAsciiAlpha c || isAsciiDigit c

private def isBase32LowerChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('2' ≤ c && c ≤ '7')

/-- Validate ATProto DID (`did:plc:<24-base32>` or `did:web:<host>` or `did:key:z...`). -/
def isValidDid (s : String) : Bool :=
  if s.length < 8 || s.length > 2048 then false
  else if s.startsWith "did:plc:" then
    let suffix := (s.drop 8).toString
    suffix.length == 24 && suffix.toList.all isBase32LowerChar
  else if s.startsWith "did:web:" then
    let host := (s.drop 8).toString
    !host.isEmpty && host.toList.all fun c =>
      isAsciiAlnum c || c == '.' || c == '-' || c == '%' || c == ':'
  else if s.startsWith "did:key:z" then
    let suffix := (s.drop 9).toString
    suffix.length >= 32 && suffix.toList.all isAsciiAlnum
  else
    false

/-- Validate ATProto Handle (RFC-style domain labels, ≥ 2 segments, max 253 chars, non-numeric TLD start). -/
def isValidHandle (s : String) : Bool :=
  if s.isEmpty || s.length > 253 then false
  else
    let labels := s.splitOn "."
    if labels.length < 2 then false
    else
      let validLabel (lbl : String) : Bool :=
        let cs := lbl.toList
        !cs.isEmpty && cs.length <= 63 &&
        cs.head! != '-' && cs.getLast! != '-' &&
        cs.all (fun c => isAsciiAlnum c || c == '-')
      let tld := labels.getLast!
      labels.all validLabel && !tld.isEmpty && isAsciiAlpha tld.toList.head!

/-- Validate ATProto NSID (e.g. `app.bsky.feed.post`, `com.atproto.repo.createRecord`). -/
def isValidNsid (s : String) : Bool :=
  if s.isEmpty || s.length > 317 then false
  else
    let segs := s.splitOn "."
    if segs.length < 3 then false
    else
      let authSegs := segs.dropLast
      let nameSeg := segs.getLast!
      let validAuth (idx : Nat) (lbl : String) : Bool :=
        let cs := lbl.toList
        !cs.isEmpty && cs.length <= 63 &&
        cs.head! != '-' && cs.getLast! != '-' &&
        (idx != 0 || !isAsciiDigit cs.head!) &&
        cs.all (fun c => isAsciiLower c || isAsciiDigit c || c == '-' || isAsciiAlpha c)
      let nameCs := nameSeg.toList
      let validName :=
        !nameCs.isEmpty && nameCs.length <= 63 &&
        isAsciiAlpha nameCs.head! &&
        nameCs.all isAsciiAlnum
      (authSegs.zipIdx.all fun (lbl, i) => validAuth i lbl) && validName

/-- Validate ATProto Record Key (`rkey`): 1..512 chars in `[A-Za-z0-9._~:-]`, not `"."` or `".."`. -/
def isValidRkey (s : String) : Bool :=
  if s.isEmpty || s.length > 512 || s == "." || s == ".." then false
  else
    s.toList.all fun c =>
      isAsciiAlnum c || c == '.' || c == '_' || c == '~' || c == ':' || c == '-'

/-- Validate MST repo path `<collection>/<rkey>`. -/
def isValidRepoPath (path : String) : Bool :=
  match path.splitOn "/" with
  | [col, rkey] => isValidNsid col && isValidRkey rkey
  | _ => false

structure AtUri where
  authority  : String -- DID or Handle
  collection : Option String := none
  rkey       : Option String := none
  deriving DecidableEq, Repr, Inhabited

def AtUri.toString (u : AtUri) : String :=
  match u.collection, u.rkey with
  | some col, some rk => s!"at://{u.authority}/{col}/{rk}"
  | some col, none    => s!"at://{u.authority}/{col}"
  | _, _              => s!"at://{u.authority}"

instance : ToString AtUri where
  toString := AtUri.toString

def AtUri.parse (s : String) : Option AtUri := do
  if !s.startsWith "at://" then none
  let body := (s.drop 5).toString
  let parts := body.splitOn "/"
  match parts with
  | [auth] =>
    if isValidDid auth || isValidHandle auth then some { authority := auth }
    else none
  | [auth, col] =>
    if (isValidDid auth || isValidHandle auth) && isValidNsid col then
      some { authority := auth, collection := some col }
    else none
  | [auth, col, rk] =>
    if (isValidDid auth || isValidHandle auth) && isValidNsid col && isValidRkey rk then
      some { authority := auth, collection := some col, rkey := some rk }
    else none
  | _ => none

end LeanPDS.ATProto.Syntax
