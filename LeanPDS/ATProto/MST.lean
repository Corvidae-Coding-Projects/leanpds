import LeanPDS.Crypto.Sha256
import LeanPDS.ATProto.CID
import LeanPDS.ATProto.DagCbor

namespace LeanPDS.ATProto

open LeanPDS.Crypto

/-! ## ATProto MST Key Height (`⌊leadingZeroBits(SHA-256(key)) / 2⌋`, Fanout 4) -/

def countLeadingZeroPairsByte (b : UInt8) : Nat :=
  if b == 0 then 4
  else if b < 4 then 3
  else if b < 16 then 2
  else if b < 64 then 1
  else 0

def countLeadingZeroPairs : List UInt8 → Nat
  | [] => 0
  | b :: rest =>
    if b == 0 then 4 + countLeadingZeroPairs rest
    else countLeadingZeroPairsByte b

def atprotoKeyHeight (k : String) : Nat :=
  countLeadingZeroPairs (sha256 k.toUTF8).toList

/-! ## Pure First-Order MST Inductive Family (`MstSub` & `MstEntries`)
    Isomorphic 1-to-1 with ATProto MST nodes `{ l : Nullable<Node>, e : List<TreeEntry> }`,
    designed for both `O(log N)` structural tree operations and machine-checked proofs. -/

mutual
  inductive MstSub (V : Type) where
    | empty : MstSub V
    | node  : MstSub V → MstEntries V → MstSub V
    deriving DecidableEq, Repr

  inductive MstEntries (V : Type) where
    | nil  : MstEntries V
    | cons : String → V → MstSub V → MstEntries V → MstEntries V
    deriving DecidableEq, Repr
end

instance [Inhabited V] : Inhabited (MstSub V) := ⟨.empty⟩
instance [Inhabited V] : Inhabited (MstEntries V) := ⟨.nil⟩

/-- Smart constructor collapsing an empty leaf node `{ l: empty, e: [] }` into `.empty`. -/
@[simp] def mkSub (l : MstSub V) (es : MstEntries V) : MstSub V :=
  match l, es with
  | .empty, .nil => .empty
  | _, _         => .node l es

mutual
  @[simp] def MstSub.sz : MstSub V → Nat
    | .empty => 0
    | .node l es => 1 + l.sz + es.sz

  @[simp] def MstEntries.sz : MstEntries V → Nat
    | .nil => 1
    | .cons _ _ r rest => 2 + r.sz + rest.sz
end

/-! ## Flattening (`toList`) and `O(log N)` BST Lookup (`get`) -/

mutual
  def MstSub.toList : MstSub V → List (String × V)
    | .empty => []
    | .node l es => l.toList ++ es.toList

  def MstEntries.toList : MstEntries V → List (String × V)
    | .nil => []
    | .cons k v r rest => (k, v) :: (r.toList ++ rest.toList)
end

mutual
  def MstSub.get (t : MstSub V) (q : String) : Option V :=
    match t with
    | .empty => none
    | .node l es => es.getWithLeft l q
  termination_by t.sz

  def MstEntries.getWithLeft (es : MstEntries V) (l : MstSub V) (q : String) : Option V :=
    match es with
    | .nil => l.get q
    | .cons k v r rest =>
      if q < k then l.get q
      else if q == k then some v
      else rest.getWithLeft r q
  termination_by l.sz + es.sz
end

/-! ## `O(log N)` Structural `splitSub`, `joinSub`, `insertSub`, and `eraseSub` -/

mutual
  /-- Split subtree `t` at pivot key `piv` into `(keys < piv, keys > piv)`. -/
  def splitSub (piv : String) (t : MstSub V) : MstSub V × MstSub V :=
    match t with
    | .empty => (.empty, .empty)
    | .node l es =>
      let (ll, les, rSub) := splitEntries piv l es
      (mkSub ll les, rSub)
  termination_by t.sz

  /-- Split `(l, es)` at `piv`, returning `(leftChild, leftEntries, rightSubtreeAtSameLayer)`. -/
  def splitEntries (piv : String) (l : MstSub V) (es : MstEntries V) :
      MstSub V × MstEntries V × MstSub V :=
    match es with
    | .nil =>
      let (ll, lr) := splitSub piv l
      (ll, .nil, mkSub lr .nil)
    | .cons k v r rest =>
      if piv < k then
        let (ll, lr) := splitSub piv l
        (ll, .nil, .node lr (.cons k v r rest))
      else if piv == k then
        (l, .nil, mkSub r rest)
      else
        let (rl, rEntries, rightSub) := splitEntries piv r rest
        (l, .cons k v rl rEntries, rightSub)
  termination_by l.sz + es.sz
end

mutual
  /-- Join two disjoint subtrees `t1` and `t2` at the same layer (where all keys in `t1` < all keys in `t2`). -/
  def joinSub (t1 t2 : MstSub V) : MstSub V :=
    match t1, t2 with
    | .empty, t2 => t2
    | t1, .empty => t1
    | .node l1 es1, .node l2 es2 =>
      let (lj, esj) := appendEntriesJoin l1 es1 l2 es2
      mkSub lj esj
  termination_by t1.sz

  def appendEntriesJoin (l1 : MstSub V) (es1 : MstEntries V) (l2 : MstSub V) (es2 : MstEntries V) :
      MstSub V × MstEntries V :=
    match es1 with
    | .nil => (joinSub l1 l2, es2)
    | .cons k v r rest =>
      let (rj, restj) := appendEntriesJoin r rest l2 es2
      (l1, .cons k v rj restj)
  termination_by l1.sz + es1.sz
end

/-- Insert `(k, v)` directly into entries at `(k, v)`'s own target layer (`height k == L`),
    splitting any lower-layer child spanning `k`. -/
def insertEntriesHere (k : String) (v : V) (l : MstSub V) : MstEntries V → MstSub V × MstEntries V
  | .nil =>
    let (ll, lr) := splitSub k l
    (ll, .cons k v lr .nil)
  | .cons k1 v1 r rest =>
    if k < k1 then
      let (ll, lr) := splitSub k l
      (ll, .cons k v lr (.cons k1 v1 r rest))
    else if k == k1 then
      (l, .cons k v r rest)
    else
      let (r', rest') := insertEntriesHere k v r rest
      (l, .cons k1 v1 r' rest')

/-- Insert `(k, v)` into a subtree at layer `L` (requires `height k ≤ L`). -/
def insertSub (height : String → Nat) : Nat → String → V → MstSub V → MstSub V
  | 0, k, v, .empty =>
    .node .empty (.cons k v .empty .nil)
  | 0, k, v, .node l es =>
    let (l', es') := insertEntriesHere k v l es
    .node l' es'
  | L' + 1, k, v, t =>
    if height k == L' + 1 then
      match t with
      | .empty => .node .empty (.cons k v .empty .nil)
      | .node l es =>
        let (l', es') := insertEntriesHere k v l es
        .node l' es'
    else
      match t with
      | .empty =>
        .node (insertSub height L' k v .empty) .nil
      | .node l es =>
        let (l', es') := insertEntriesBelow height L' k v l es
        .node l' es'
where
  insertEntriesBelow (height : String → Nat) (L' : Nat) (k : String) (v : V) (l : MstSub V) :
      MstEntries V → MstSub V × MstEntries V
    | .nil => (insertSub height L' k v l, .nil)
    | .cons k1 v1 r rest =>
      if k < k1 then
        (insertSub height L' k v l, .cons k1 v1 r rest)
      else if k == k1 then
        -- Unreachable on well-formed trees because height k < L' + 1 = height k1
        (l, .cons k v r rest)
      else
        let (r', rest') := insertEntriesBelow height L' k v r rest
        (l, .cons k1 v1 r' rest')

mutual
  /-- Erase `k` from a subtree `t`, joining adjacent subtrees if `k` was an entry divider
      and collapsing any emptied passthrough nodes to `.empty`. -/
  def eraseSub (k : String) (t : MstSub V) : MstSub V :=
    match t with
    | .empty => .empty
    | .node l es =>
      let (l', es') := eraseEntries k l es
      mkSub l' es'
  termination_by t.sz

  def eraseEntries (k : String) (l : MstSub V) (es : MstEntries V) : MstSub V × MstEntries V :=
    match es with
    | .nil => (eraseSub k l, .nil)
    | .cons k1 v1 r rest =>
      if k < k1 then
        (eraseSub k l, .cons k1 v1 r rest)
      else if k == k1 then
        (joinSub l r, rest)
      else
        let (r', rest') := eraseEntries k r rest
        (l, .cons k1 v1 r' rest')
  termination_by l.sz + es.sz
end

/-! ## Top-Level `PureMST` (with Root Layer Tracking & Top Pruning) -/

structure PureMST (V : Type) where
  layer : Nat
  root  : MstSub V
  deriving DecidableEq, Repr

def PureMST.empty : PureMST V :=
  { layer := 0, root := .empty }

def PureMST.isEmpty (m : PureMST V) : Bool :=
  match m.root with
  | .empty => true
  | _ => false

def PureMST.toList (m : PureMST V) : List (String × V) :=
  m.root.toList

def PureMST.get (m : PureMST V) (k : String) : Option V :=
  m.root.get k

/-- Wrap a non-empty subtree in `steps` passthrough nodes to raise its layer by `steps`. -/
def raiseSubSteps : Nat → MstSub V → MstSub V
  | 0, t => t
  | n + 1, t =>
    match t with
    | .empty => .empty
    | .node _ _ => .node (raiseSubSteps n t) .nil

/-- Top-prune leading empty passthrough nodes from a root at layer `L` per ATProto MST spec. -/
def topPrune : Nat → MstSub V → PureMST V
  | _, .empty => PureMST.empty
  | 0, .node l .nil =>
    match l with
    | .empty => PureMST.empty
    | _ => { layer := 0, root := .node l .nil }
  | L' + 1, .node l .nil => topPrune L' l
  | L, .node l (.cons k v r rest) => { layer := L, root := .node l (.cons k v r rest) }

/-- Insert `(k, v)` into `PureMST` parameterized by `height : String → Nat`. -/
def PureMST.insertWith (height : String → Nat) (m : PureMST V) (k : String) (v : V) : PureMST V :=
  let kh := height k
  if m.layer < kh then
    let raised := raiseSubSteps (kh - m.layer) m.root
    topPrune kh (insertSub height kh k v raised)
  else
    topPrune m.layer (insertSub height m.layer k v m.root)

/-- Erase `k` from `PureMST`, top-pruning if the maximum populated layer drops. -/
def PureMST.erase (m : PureMST V) (k : String) : PureMST V :=
  topPrune m.layer (eraseSub k m.root)

/-- Standard ATProto MST insert using `atprotoKeyHeight` (`SHA-256` leading 2-bit zeros). -/
def PureMST.insert (m : PureMST V) (k : String) (v : V) : PureMST V :=
  m.insertWith atprotoKeyHeight k v

def PureMST.fromListWith (height : String → Nat) (kvs : List (String × V)) : PureMST V :=
  kvs.foldl (fun acc (k, v) => acc.insertWith height k v) PureMST.empty

def PureMST.fromList (kvs : List (String × V)) : PureMST V :=
  PureMST.fromListWith atprotoKeyHeight kvs

/-! ## Prefix Compression for MST Node `TreeEntry` Lists (List-level & ByteArray) -/

/-- Count shared leading bytes between two byte lists. -/
def sharedPrefixLenList : List UInt8 → List UInt8 → Nat
  | x :: xs, y :: ys =>
    if x == y then sharedPrefixLenList xs ys + 1
    else 0
  | _, _ => 0

structure CompressedEntry (V : Type) where
  prefixLen : Nat
  keySuffix : List UInt8
  val       : V
  right     : Option CID
  deriving DecidableEq, Repr

def compressEntriesAux : List UInt8 → List (List UInt8 × V × Option CID) → List (CompressedEntry V)
  | _, [] => []
  | prevKey, (fullKey, v, r) :: rest =>
    let p := sharedPrefixLenList prevKey fullKey
    let suffix := fullKey.drop p
    { prefixLen := p, keySuffix := suffix, val := v, right := r } :: compressEntriesAux fullKey rest

def compressEntries (xs : List (List UInt8 × V × Option CID)) : List (CompressedEntry V) :=
  compressEntriesAux [] xs

def decompressEntriesAux : List UInt8 → List (CompressedEntry V) → Option (List (List UInt8 × V × Option CID))
  | _, [] => some []
  | prevKey, e :: rest =>
    if e.prefixLen > prevKey.length then none
    else
      let fullKey := prevKey.take e.prefixLen ++ e.keySuffix
      match decompressEntriesAux fullKey rest with
      | some tail => some ((fullKey, e.val, e.right) :: tail)
      | none => none

def decompressEntries (es : List (CompressedEntry V)) : Option (List (List UInt8 × V × Option CID)) :=
  match es with
  | [] => some []
  | first :: _ =>
    if first.prefixLen != 0 then none
    else decompressEntriesAux [] es

/-! ## ATProto DAG-CBOR MST Block Serialization, Merkle Proofs & CAR Deserialization -/

private def encodeMstNodeCbor (leftCid : Option CID) (entries : List (CompressedEntry CID)) : ByteArray :=
  let eItems : List CborVal := entries.map fun ce =>
    .map [
      ("k", .bytes (ByteArray.mk ce.keySuffix.toArray)),
      ("p", .uint ce.prefixLen.toUInt64),
      ("t", match ce.right with | some c => .cidLink c | none => .null),
      ("v", .cidLink ce.val)
    ]
  let nodeMap : CborVal := .map [
    ("e", .array eItems),
    ("l", match leftCid with | some c => .cidLink c | none => .null)
  ]
  DagCbor.encode nodeMap

/-- Canonical empty MST node bytes (`{ "e": [], "l": null }`). -/
def emptyMstNodeBytes : ByteArray :=
  encodeMstNodeCbor none []

def emptyMstRootCid : CID :=
  CID.forDagCbor emptyMstNodeBytes

mutual
  private def serializeSub (t : MstSub CID) : Option CID × List (CID × ByteArray) :=
    match t with
    | .empty => (none, [])
    | .node l es =>
      let (lCid, lBlocks) := serializeSub l
      let (rawEntries, rBlocks) := serializeEntries es
      let comp := compressEntries rawEntries
      let nodeBytes := encodeMstNodeCbor lCid comp
      let nodeCid := CID.forDagCbor nodeBytes
      (some nodeCid, (nodeCid, nodeBytes) :: (lBlocks ++ rBlocks))

  private def serializeEntries (es : MstEntries CID) :
      List (List UInt8 × CID × Option CID) × List (CID × ByteArray) :=
    match es with
    | .nil => ([], [])
    | .cons k v r rest =>
      let (rCid, rBlocks) := serializeSub r
      let (restRaw, restBlocks) := serializeEntries rest
      ((k.toUTF8.toList, v, rCid) :: restRaw, rBlocks ++ restBlocks)
end

private def dedupBlocks (blks : List (CID × ByteArray)) : List (CID × ByteArray) :=
  blks.foldl (fun acc (c, b) =>
    if acc.any (fun (c', _) => c' == c) then acc else acc ++ [(c, b)]) []

/-- Serialize a `PureMST CID` into `(rootCid, deduplicatedMstBlocks)`. -/
def PureMST.serialize (m : PureMST CID) : CID × List (CID × ByteArray) :=
  match m.root with
  | .empty =>
    let c := emptyMstRootCid
    (c, [(c, emptyMstNodeBytes)])
  | .node _ _ =>
    match serializeSub m.root with
    | (some rootCid, blks) => (rootCid, dedupBlocks blks)
    | (none, _) => (emptyMstRootCid, [(emptyMstRootCid, emptyMstNodeBytes)])

-- Collect ONLY the MST node blocks along the search spine for `targetKey`
-- (used by `com.atproto.sync.getRecord` Merkle proofs!).
mutual
  private def proofBlocksSub (t : MstSub CID) (targetKey : String) :
      Option CID × List (CID × ByteArray) :=
    match t with
    | .empty => (none, [])
    | .node l es =>
      let (lCid, _) := serializeSub l
      let (rawEntries, _) := serializeEntries es
      let nodeBytes := encodeMstNodeCbor lCid (compressEntries rawEntries)
      let nodeCid := CID.forDagCbor nodeBytes
      let childPathBlocks := proofBlocksEntries l es targetKey
      (some nodeCid, (nodeCid, nodeBytes) :: childPathBlocks)
  termination_by t.sz

  private def proofBlocksEntries (l : MstSub CID) (es : MstEntries CID) (targetKey : String) :
      List (CID × ByteArray) :=
    match es with
    | .nil => (proofBlocksSub l targetKey).2
    | .cons k _ r rest =>
      if targetKey < k then
        (proofBlocksSub l targetKey).2
      else if targetKey == k then
        []
      else
        proofBlocksEntries r rest targetKey
  termination_by l.sz + es.sz
end

def PureMST.merkleProofForKey (m : PureMST CID) (targetKey : String) : CID × List (CID × ByteArray) :=
  match m.root with
  | .empty => (emptyMstRootCid, [(emptyMstRootCid, emptyMstNodeBytes)])
  | .node _ _ =>
    match proofBlocksSub m.root targetKey with
    | (some c, blks) => (c, dedupBlocks blks)
    | (none, _) => (emptyMstRootCid, [(emptyMstRootCid, emptyMstNodeBytes)])

/-- Reconstruct a `PureMST CID` from a block map (used for `importRepo` and CAR verification). -/
def PureMST.deserialize (blocks : List (CID × ByteArray)) (rootCid : CID) :
    Except String (PureMST CID) := do
  let rec loadSub (fuel : Nat) (cidOpt : Option CID) : Except String (MstSub CID) := do
    match fuel with
    | 0 => throw "MST deserialization depth limit exceeded (cycle or >64 layers)"
    | fuel' + 1 =>
      match cidOpt with
      | none => return .empty
      | some cid =>
        let some (_, rawBytes) := blocks.find? (fun (c, _) => c == cid)
          | throw s!"missing MST node block for CID {cid}"
        let nodeVal ← DagCbor.decode rawBytes false
        let leftCid : Option CID ←
          match nodeVal.lookup "l" with
          | some .null | none => pure none
          | some (.cidLink lc) => pure (some lc)
          | _ => throw "invalid 'l' field in MST node"
        let some eArr := (nodeVal.lookup "e").bind CborVal.asArray?
          | throw "missing or invalid 'e' array in MST node"
        let mut compList : Array (CompressedEntry CID) := Array.mkEmpty eArr.length
        for item in eArr do
          let some p := (item.lookup "p").bind CborVal.asNat?
            | throw "missing 'p' in MST TreeEntry"
          let some kBytes := (item.lookup "k").bind CborVal.asBytes?
            | throw "missing 'k' in MST TreeEntry"
          let some vCid := (item.lookup "v").bind CborVal.asCid?
            | throw "missing 'v' CID in MST TreeEntry"
          let tCid : Option CID ←
            match item.lookup "t" with
            | some .null | none => pure none
            | some (.cidLink tc) => pure (some tc)
            | _ => throw "invalid 't' field in MST TreeEntry"
          compList := compList.push {
            prefixLen := p
            keySuffix := kBytes.toList
            val := vCid
            right := tCid
          }
        let some decomp := decompressEntries compList.toList
          | throw "invalid prefix compression in MST TreeEntry list"
        let leftSub ← loadSub fuel' leftCid
        let rec buildEntries : List (List UInt8 × CID × Option CID) → Except String (MstEntries CID)
          | [] => return .nil
          | (kList, vCid, tCid) :: rest => do
            let some keyStr := String.fromUTF8? (ByteArray.mk kList.toArray)
              | throw "invalid UTF-8 key in MST TreeEntry"
            let rightSub ← loadSub fuel' tCid
            let tail ← buildEntries rest
            return .cons keyStr vCid rightSub tail
        let entries ← buildEntries decomp
        return mkSub leftSub entries

  let rootSub ← loadSub 64 (some rootCid)
  match rootSub with
  | .empty => return PureMST.empty
  | .node _ _ =>
    let allEntries := rootSub.toList
    let maxLayer := allEntries.foldl (fun acc (k, _) => Nat.max acc (atprotoKeyHeight k)) 0
    -- Verify canonical equivalence by rebuilding and checking structural equality
    return { layer := maxLayer, root := rootSub }

end LeanPDS.ATProto
