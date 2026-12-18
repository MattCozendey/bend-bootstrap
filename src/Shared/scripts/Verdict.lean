import Shared.Check
import Shared.Refs
import Shared.Script

-- Verdict
-- =======
--
-- Book.checkAll (src/Shared/Check.lean) on the book of a .bendtt file: the kernel's Book.check,
-- with every def checked at once. Each failure shows, and stderr streams a line when a def's
-- check starts (`start I KEY NAME`) and ends (`ok I KEY NAME`, or `fail I KEY NAME REASON`).
--
--   bend src/main.bend -o main.bendtt
--   BOOK=main.bendtt [CACHE=file | FRESH=1] [SHARD=k/n] \
--     lake lean src/Shared/scripts/Verdict.lean -- -j THREADS --tstack=4194304
--
-- CACHE  a file of the keys of the defs that checked, one a line: a def whose key is in it is
--        skipped. A key covers what Def.check reads: the kernel's source, the def, where each
--        name of its body is in the book relative to it, and each def that its names reach
--        through types and bodies. A cache is a file that anyone can change, so it is not trusted
--        (AGENTS.md 3.10.2): a run that skips a def is not a verdict
-- SHARD  k/n: check only Book.shard's k-th of n shards, so that n processes check the book
--        together. Threads of one process share the book, whose reference counts then become
--        atomic: 20 threads check a def ~30 times slower than 1 (measured on Machine/moves/call)
-- FRESH  1: check the whole shard with no cache, and on success print "SHARD k/n BOOK h: ALL DEFS
--        OF THE SHARD CHECK", h a hash of the book's text. By checkAll_shards, that line from each
--        k < n for one n and one h is Book.check's acceptance of that book
--
-- `-j` is the number of threads; `--tstack` gives each one the 4 GB stack that the kernel needs
-- (bendtt.lean's FUEL).

open Term

-- Hashes
-- ======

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

-- Check
-- =====

def verdict : IO Unit := do
  let text ← IO.FS.readFile (← Script.env "BOOK")
  let bk ← IO.ofExcept ((Book.parse text).mapError IO.userError)
  let defs := bk.defs.toArray
  let fresh := (← IO.getEnv "FRESH") == some "1"
  let cache := (← IO.getEnv "CACHE").filter (· != "")
  if fresh && cache.isSome then
    throw (IO.userError "FRESH=1 takes no CACHE")
  let bad := IO.userError "SHARD is k/n, with 0 ≤ k < n"
  let (k, n) ← match (← IO.getEnv "SHARD").filter (· != "") with
    | none => pure (0, 1)
    | some s => match s.splitOn "/" with
      | [a, b] => match a.toNat?, b.toNat? with
        | some k, some n => if k < n then pure (k, n) else throw bad
        | _, _ => throw bad
      | _ => throw bad
  let kernel := hash (← IO.FS.readFile "bend/bend2/bendtt.lean")
  let ks := keys kernel bk
  let cached : Std.HashSet String ← match cache with
    | some p => if ← System.FilePath.pathExists p then
        pure (Std.HashSet.ofList (← IO.FS.lines p).toList) else pure {}
    | none => pure {}
  -- every shard of every process deals out by this one rank (checkAll_shards)
  let rank := Book.rank bk
  let shard := Book.shard rank n k fun i => (defs[i]!.priority, s!"{i} {ks[i]!} {defs[i]!.k}")
  -- a fresh run checks exactly its shard: checkAll_shards is about Book.shard itself
  let plan := if fresh then shard
    else fun i => if cached.contains (toString ks[i]!) then none else shard i
  let planned := (List.range defs.size).filter (plan · |>.isSome) |>.length
  -- in a task: #eval holds back the main thread's stderr until it ends
  let fails := (Task.spawn fun _ =>
    dbgTrace s!"plan {defs.size} {planned}" fun _ => Book.checkAll bk plan).get
  for e in fails do
    IO.println s!"{e}\n"
  if !fails.isEmpty then
    throw (IO.userError s!"SOME PROOFS FAIL: {fails.length} defs")
  if fresh then
    -- checkAll_shards: shards 0..n-1 of the same book all passing is Book.check's acceptance
    IO.println s!"SHARD {k}/{n} BOOK {hash text}: ALL DEFS OF THE SHARD CHECK"
  else
    IO.println s!"ALL DEFS CHECK, {defs.size - planned} of them skipped (cache, shard {k}/{n}): not a verdict"

#eval verdict
