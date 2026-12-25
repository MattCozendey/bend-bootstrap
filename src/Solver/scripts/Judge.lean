import Shared.Script
import Solver.Pieces
import Solver.Logs

-- Judge
-- =====
--
-- Whether the compiled solver of an accepted book finds each def of the book of a .bendtt file: found_logs
-- (src/Solver/Logs.lean). scripts/judge.ts runs it.
--
-- It reads the book with the kernel's own parser, writes its bytes for the host (pieces_write, src/Solver/Pieces.lean)
-- and the name of each def, one a line, and starts the host (scripts/host.ts), which runs the sessions and writes
-- down, in order, what each one was sent and what it replied. From that log this says yes or no, by two tests of
-- found_logs: each session was sent all bytes of the book, and each index of the book has a 1. The third one, that the
-- accepted book has the proofs of its solver, is Accept.lean's, from when that book joined.
--
-- What no program can check is that the log is true (Log.Served): the host sent these bytes to a session of the
-- module, and got these replies.
--
--   BOOK=prog.bendtt WASM=serve.wasm HASH=h JUDGE=j FIRST=k WORK=folder BUN=bun [FRESH=1] [STRICT=1] \
--     lake lean src/Solver/scripts/Judge.lean
--
-- WASM    the solver of the accepted book. HASH, JUDGE, FIRST: the hashes that the last line names, of BOOK, of the
--         accepted book, and of the kernel's book at the start of its chain
-- WORK    a folder of this run alone
-- FRESH   1: BOOK is new, so the acceptance line comes. Else a line says that it is a forecast

open Quan Term

namespace Supersolver

-- the bytes of a word of hex digits
def hexBytes : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
    let digit (c : Char) : Option Nat :=
      if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
    return (16 * (← digit a) + (← digit b)).toUInt8 :: (← hexBytes rest)
  | _ => none

-- the chunks and the asks of a session whose I did not come yet
abbrev Open := List (Nat × Nat) × List (Nat × Nat × List UInt8)

-- a line of the log, before what comes after it. Each session begins with its I, and then come all its B, and then all
-- its C: a Log has no other order, so a B after a C has no reading
def readLine (words : List String) (logs : List Log) (last : Open) : Option (List Log × Open) :=
  match words with
  | "I" :: rows => do return (⟨← rows.mapM (·.toNat?), last.1, last.2⟩ :: logs, ([], []))
  | ["B", start, size] => do return (logs, ((← start.toNat?, ← size.toNat?) :: last.1, last.2))
  | ["C", start, count, reply] => do
    guard last.1.isEmpty
    return (logs, (last.1, (← start.toNat?, ← count.toNat?, ← hexBytes reply.toList) :: last.2))
  | _ => none

-- the sessions of the log, from its last line on
def readLogs (text : String) : Option (List Log) := do
  let lines := (text.splitOn "\n").filter (· != "")
  match ← lines.reverse.foldlM (fun (logs, last) line => readLine (line.splitOn " ") logs last) ([], ([], [])) with
  | (logs, ([], [])) => some logs
  | _ => none

-- what is known of the book before the host runs: the number of its defs, the size of each piece
-- of its bytes, and a hash of these
structure Asked where
  count : Nat
  sizes : Array Nat
  bytes : UInt64

-- writes the files for the host. The book is not kept: the host needs the memory
def ask (work : String) : IO Asked := do
  let bk ← Script.book
  IO.FS.withFile s!"{work}/solver.names" .write fun h =>
    for d in bk.defs do h.putStrLn d.k
  let (sizes, bytes) ← IO.FS.withFile s!"{work}/solver.bytes" .write fun h =>
    (pieces bk).foldlM (init := (#[], 0)) fun (sizes, bytes) p => do
      h.write p.get
      return (sizes.push p.get.size, mixHash bytes (hash p.get))
  return ⟨bk.defs.length, sizes, bytes⟩

-- the hash of the file, in pieces of these sizes
def fileHash (path : String) (sizes : Array Nat) : IO UInt64 :=
  IO.FS.withFile path .read fun h => do
    let bytes ← sizes.foldlM (init := 0) fun bytes size => return mixHash bytes (hash (← h.read size.toUSize))
    return if (← h.read 1).isEmpty then bytes else bytes + 1

def judge : IO Unit := do
  let work ← Script.env "WORK"
  let asked ← ask work
  let no (why : String) : IO Unit := IO.println s!"SOLVER: NOT ACCEPTED: {why}"
  let host ← IO.Process.spawn {
    cmd := ← Script.env "BUN"
    args := #["src/Solver/scripts/host.ts", ← Script.env "WASM", s!"{work}/solver.bytes", s!"{work}/solver.names",
      s!"{work}/solver.log"] }
  if (← host.wait) != 0 then return ← no "its host stopped, so this is no verdict"
  let some logs := readLogs (← IO.FS.readFile s!"{work}/solver.log") |
    return ← no "the log of the host is not one of sessions that each got the whole book before the first question"
  let size := asked.sizes.foldl (· + ·) 0
  if (← fileHash s!"{work}/solver.bytes" asked.sizes) != asked.bytes then return ← no "the bytes of the book changed during the run"
  if !logs.all (Log.sentAll size) then return ← no "a session was not sent the whole book"
  if asked.count == 0 then return ← no "the book has no def"
  if !Logs.foundAll asked.count logs then return ← no "not every def is found"
  if (← IO.getEnv "FRESH") != some "1" then
    IO.println s!"SOLVER FORECAST: all {asked.count} defs are found. No verdict without FRESH=1: the book may be of an earlier run"
    return
  let from_ := if (← IO.getEnv "STRICT") == some "1" then "each read the book" else "all from a snapshot of one that read the book"
  IO.println <| s!"SOLVER BOOK {← Script.env "HASH"}: ALL {asked.count} DEFS ARE FOUND, in {logs.length} sessions, {from_}, by the " ++
    s!"solver of the accepted book {← Script.env "JUDGE"}, whose chain starts at the kernel's book {← Script.env "FIRST"}"

#eval judge

end Supersolver
