import Shared.Script
import Solver.Pieces
import Solver.Talks

-- Judge
-- =====
--
-- Whether the compiled solver of an accepted book finds each def of the book of a .bendtt file: Talks.judged
-- (src/Solver/Talks.lean). scripts/judge.ts runs it. As long as the solver's program has no proof there (whole), it gives
-- a forecast only.
--
-- The host (scripts/host.ts) runs meanwhile: it makes the bytes of the book from the text, runs the sessions and writes
-- down, in order, what each one was sent and what it replied. This reads the text with the kernel's own parser, and makes
-- the bytes of that book (pieces_write, src/Solver/Pieces.lean). The file of the host must have the same bytes, each one.
-- When the host has ended, its log says yes or no, by two tests of
-- Talks.judged: each session was sent all bytes of the book, and each def of the book has a found. The third one, that the
-- accepted book has the proofs of its solver, is Accept.lean's, from when that book joined.
--
-- What no program can check is that the log is true (Talk.Served): the host sent these bytes to a session of the
-- module, and got these replies.
--
--   BOOK=prog.bendtt BYTES=file LOG=file END=file PARENT=pid HASH=h JUDGE=j FIRST=k [FRESH=1] [STRICT=1] \
--     lake lean src/Solver/scripts/Judge.lean
--
-- BYTES, LOG  the files of the host
-- END         comes when the host has ended, with its exit code
-- PARENT      the process that writes END, scripts/judge.ts
-- HASH, JUDGE, FIRST: the hashes that the last line names, of BOOK, of the accepted book, and of the kernel's book at
--         the start of its chain
-- FRESH   1: BOOK is new, so the acceptance line comes. Else a line says that it is a forecast

open Quan Term

namespace Supersolver

-- the bytes of a word of hex digits, after those that are read
def hexBytes (read : Array UInt8 := #[]) : List Char → Option (List UInt8)
  | [] => some read.toList
  | a :: b :: rest =>
    let digit (c : Char) : Option Nat :=
      if c.isDigit then some (c.toNat - 48) else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87) else none
    match digit a, digit b with
    | some a, some b => hexBytes (read.push (16 * a + b).toUInt8) rest
    | _, _ => none
  | _ => none

-- what came of a session whose I did not come yet: the pieces, the fuel of its O, and the turns after that
structure Open where
  chunks : List (Nat × Nat) := []
  fuel : Option Nat := none
  turns : List Turn := []

-- a line of the log, before what comes after it. Each session begins with its I, and then come all its B, its O, and its turns:
-- a Talk has no other order. A session that ended before its O asked for nothing, so it is no talk
def readLine (words : List String) (talks : List Talk) (last : Open) : Option (List Talk × Open) :=
  match words with
  | ["I"] =>
    match last.fuel with
    | some fuel => some (⟨last.chunks, fuel, last.turns⟩ :: talks, {})
    | none => if last.turns.isEmpty then some (talks, {}) else none
  | ["B", start, size] => do return (talks, { last with chunks := (← start.toNat?, ← size.toNat?) :: last.chunks })
  | ["O", fuel] => do
    guard (last.chunks.isEmpty && last.fuel.isNone)
    return (talks, { last with fuel := some (← fuel.toNat?) })
  | "Q" :: names => do
    guard (last.chunks.isEmpty && last.fuel.isNone)
    return (talks, { last with turns := .ask names :: last.turns })
  | ["P", f, a, n, m, l, reply] => do
    guard (last.chunks.isEmpty && last.fuel.isNone)
    return (talks, { last with turns := .page (← f.toNat?) (← a.toNat?) (← n.toNat?) (← m.toNat?) (← l.toNat?) (← hexBytes #[] reply.toList) :: last.turns })
  | _ => none

-- the sessions of the log, from its last line on
def readTalks (text : String) : Option (List Talk) := do
  let lines := (text.splitOn "\n").filter (· != "")
  let (talks, last) ← lines.reverse.foldlM (fun (talks, last) line => readLine (line.splitOn " ") talks last) ([], ({} : Open))
  if last.chunks.isEmpty && last.fuel.isNone && last.turns.isEmpty then some talks else none

-- whether the file has the bytes of these pieces, one after the other, and no more
def isWritten (path : String) (ps : List (Task ByteArray)) : IO Bool :=
  IO.FS.withFile path .read fun h => do
    let same ← ps.mapM fun p => do
      let bytes ← h.read p.get.size.toUSize
      return Task.spawn fun _ => Pieces.same bytes p.get
    return same.all (·.get) && (← h.read 1).isEmpty

-- the exit code of the host, or none while it runs. It throws when nobody waits for this any more: the folder is gone,
-- or the process that would write the code. Only Linux has the folder /proc to tell; the command of a process that has
-- ended is empty there
def getEnd (path : System.FilePath) : IO (Option String) := do
  if ← path.pathExists then return some (← IO.FS.readFile path) |>.filter (· != "")
  if !(← (path.parent.getD ".").pathExists) then throw (IO.userError "the folder of the run is gone")
  if ← System.FilePath.pathExists "/proc/self" then
    let command ← try IO.FS.readFile s!"/proc/{← Script.env "PARENT"}/cmdline" catch _ => pure ""
    if command.isEmpty then throw (IO.userError "judge.ts is gone")
  return none

-- the size of the file, and when it was last written
def getState (path : System.FilePath) : IO (Option (Nat × IO.FS.SystemTime)) := do
  if !(← path.pathExists) then return none
  let data ← path.metadata
  return some (data.byteSize.toNat, data.modified)

-- the names of the defs of the book, the number of its bytes, whether the file of the host has them, and the state of the file
-- when they were compared. The host writes the whole file at its start, so this does not wait for its end. The book is
-- not kept: the host needs the memory
def ask (bytes : System.FilePath) (path : System.FilePath) : IO (List String × Nat × Bool × Option (Nat × IO.FS.SystemTime)) := do
  let bk ← Script.book
  let ps := pieces bk
  let size := ps.foldl (· + ·.get.size) 0
  while (← getEnd path).isNone && ((← getState bytes).map (·.1)).getD 0 < size do IO.sleep 20
  let state ← getState bytes
  let same ← if state.isSome then isWritten bytes.toString ps else pure false
  return (bk.defs.map (·.k), size, same, state)

def judge : IO Unit := do
  let no (why : String) : IO Unit := IO.println s!"SOLVER: NOT ACCEPTED: {why}"
  let isFresh := (← IO.getEnv "FRESH") == some "1"
  if isFresh && whole.isNone then
    return ← no "the solver's program has no proof yet (whole, src/Solver/Talks.lean), so it gives only a forecast: a run without FRESH=1"
  let path ← Script.env "END"
  let bytes ← Script.env "BYTES"
  let (names, size, same, state) ← ask bytes path
  let mut code ← getEnd path
  while code.isNone do
    IO.sleep 20
    code ← getEnd path
  if code != some "0" then return ← no "its host stopped, so this is no verdict"
  let some talks := readTalks (← IO.FS.readFile (← Script.env "LOG")) |
    return ← no "the log of the host is not one of sessions that each got the whole book before the first question"
  if !same then return ← no "the host sent other bytes than those of the book"
  if (← getState bytes) != state then return ← no "the bytes of the book changed after they were compared"
  if !talks.all (Talk.sentAll size) then return ← no "a session was not sent the whole book"
  if names.isEmpty then return ← no "the book has no def"
  if !Talks.foundAll names talks then return ← no "not every def is found"
  if !isFresh then
    IO.println s!"SOLVER FORECAST: all {names.length} defs are found. No verdict without FRESH=1: the book may be of an earlier run"
    return
  let from_ := if (← IO.getEnv "STRICT") == some "1" then "each read the book" else "all from a snapshot of one that read the book"
  IO.println <| s!"SOLVER BOOK {← Script.env "HASH"}: ALL {names.length} DEFS ARE FOUND, in {talks.length} sessions, {from_}, by the " ++
    s!"solver of the accepted book {← Script.env "JUDGE"}, whose chain starts at the kernel's book {← Script.env "FIRST"}"

#eval judge

end Supersolver
