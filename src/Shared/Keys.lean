import Shared.Refs

-- Keys
-- ====
--
-- The keys by which src/Shared/scripts/Verdict.lean's cache knows a def that checked. A key covers
-- what Def.check reads: the kernel's source, the def, where each name of its body is in the book
-- relative to it, and each def that its names reach through types and bodies. They are here and
-- not in the script because Lean interprets a script's own defs: on the book of src/main.bend that
-- took each run of the script 16 seconds.

open Term

-- tag n with the hashes hs, in order
def tag (n : UInt64) (hs : List UInt64) : UInt64 :=
  hs.foldl mixHash n

def Quan.digest : Quan → UInt64
  | Q0 => 0
  | Q1 => 1
  | Q2 => 2

-- a hash of t; equal terms have equal hashes
def Term.digest : Term → UInt64
  | Var i => tag 1 [hash i]
  | Ref k => tag 2 [hash k]
  | Ann a b => tag 3 [a.digest, b.digest]
  | Let q a b => tag 4 [q.digest, a.digest, b.digest]
  | Typ a => tag 5 [a.digest]
  | Term.Min a b => tag 6 [a.digest, b.digest]
  | All q a b => tag 7 [q.digest, a.digest, b.digest]
  | Lam q a => tag 8 [q.digest, a.digest]
  | App q a b => tag 9 [q.digest, a.digest, b.digest]
  | Sig q a b => tag 10 [q.digest, a.digest, b.digest]
  | Tup q a b => tag 11 [q.digest, a.digest, b.digest]
  | Prj a => tag 12 [a.digest]
  | Enu ks => tag 13 (ks.map hash)
  | Lab k => tag 14 [hash k]
  | Mat k a b => tag 15 [hash k, a.digest, b.digest]
  | Efq => 16
  | Eql a b c => tag 17 [a.digest, b.digest, c.digest]
  | Rfl => 18
  | Rwt a b c => tag 19 [a.digest, b.digest, c.digest]

def Def.digest (d : Def) : UInt64 :=
  tag 20 [hash d.k, d.T.digest, d.v.digest, hash d.o]

-- the hash of each def's strongly connected component of the graph `succ` (a def's edges go to
-- the defs that its type and body name): the hashes of its defs, and of the components that it
-- reaches. Tarjan's algorithm, without recursion: it ends each component after every component
-- that it reaches, so their hashes are ready.
def closures (own : Array UInt64) (succ : Array (Array Nat)) : Array UInt64 := Id.run do
  let n := own.size
  let mut order := Array.replicate n 0  -- visit order + 1; 0 while unvisited
  let mut low := Array.replicate n 0
  let mut onStack := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comp := Array.replicate n n   -- each def's component; n while open
  let mut hashes : Array UInt64 := #[]
  let mut count := 0
  for s in [0:n] do
    if order[s]! != 0 then continue
    count := count + 1
    order := order.set! s count
    low := low.set! s count
    onStack := onStack.set! s true
    stack := stack.push s
    let mut work : Array (Nat × Nat) := #[(s, 0)]
    while h : work.size > 0 do
      let (v, p) := work[work.size - 1]
      if p < succ[v]!.size then
        work := work.set! (work.size - 1) (v, p + 1)
        let w := succ[v]![p]!
        if order[w]! == 0 then
          count := count + 1
          order := order.set! w count
          low := low.set! w count
          onStack := onStack.set! w true
          stack := stack.push w
          work := work.push (w, 0)
        else if onStack[w]! then
          low := low.set! v (min low[v]! order[w]!)
      else
        work := work.pop
        if low[v]! == order[v]! then
          let c := hashes.size
          let mut members : Array Nat := #[]
          let mut more := true
          while more do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.set! w c
            members := members.push w
            more := w != v
          let mut outs : Std.HashSet UInt64 := {}
          for m in members do
            for w in succ[m]! do
              if comp[w]! != c then
                outs := outs.insert hashes[comp[w]!]!
          let mine := (members.map (own[·]!)).qsort (· < ·)
          let theirs := outs.toArray.qsort (· < ·)
          hashes := hashes.push (tag 21 (mine.toList ++ [0] ++ theirs.toList))
        if h : work.size > 0 then
          let u := work[work.size - 1].1
          low := low.set! u (min low[u]! low[v]!)
  return comp.map (hashes[·]!)

-- each def's key: the kernel's source, the def, its component's hash (so each def that it
-- reaches), whether its name's first def is it, and where each name of its body is in the book
-- relative to it (Term.called reads that)
def keys (kernel : UInt64) (bk : Book) : Array UInt64 :=
  let defs := bk.defs.toArray
  let own := defs.map Def.digest
  let succ := defs.map fun d => ((d.T.refs (d.v.refs [])).filterMap bk.index).toArray
  let reach := closures own succ
  defs.mapIdx fun i d =>
    let fresh := bk.index d.k == some i
    let place k := match bk.index k with
      | none => 0
      | some j => if j < i then 1 else if j == i then 2 else 3
    tag 22 ([kernel, own[i]!, reach[i]!, hash fresh] ++ (d.v.refs []).map place)
