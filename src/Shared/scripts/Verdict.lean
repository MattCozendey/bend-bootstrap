import Shared.Check
import Shared.Keys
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
--        skipped (src/Shared/Keys.lean). A cache is a file that anyone can change, so it is not
--        trusted: a run that skips a def is not a verdict
-- SHARD  k/n: check only Book.shard's k-th of n shards, so that n processes check the book
--        together
-- FRESH  1: check the whole shard with no cache, and on success print "SHARD k/n BOOK h: ALL DEFS
--        OF THE SHARD CHECK", h a hash of the book's text. By checkAll_shards, that line from each
--        k < n for one n and one h is Book.check's acceptance of that book
--
-- `-j` is the number of threads; `--tstack` gives each one the 4 GB stack that the kernel needs
-- (bendtt.lean's FUEL). The threads share the book, so it is marked persistent: Lean then counts no
-- references to it. With atomic counts on it, 20 threads check a def ~30 times slower than 1.

open Term

-- Check
-- =====

-- unsafe only by markPersistent, which computes the value it is given (src/Shared/Check.lean's
-- theorems are about that value), and must run before another thread has the book
unsafe def verdict : IO Unit := do
  let text ← IO.FS.readFile (← Script.env "BOOK")
  let bk ← Runtime.markPersistent (← IO.ofExcept ((Book.parse text).mapError IO.userError))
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
