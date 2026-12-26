import Book.Prune
import Solver.Pieces
import Shared.Script

-- Write
-- =====
--
-- Writes the bytes of the pruned book (README 2.3) of a .bendtt file, as
-- the Lean writer of src/Shared/DataForm.lean writes them (2.3), by its fast
-- form (pieces_write, src/Solver/Pieces.lean): the input of the compiler of 2.5.
--
--   BOOK=prog.bendtt OUTPUT=prog.book lake lean src/Book/scripts/Write.lean
--   JOBS=jobs lake lean src/Book/scripts/Write.lean
--
-- With JOBS, it writes each line of that file, "book<TAB>output", in one process.

-- writes the bytes of the pruned book at path to output
def writeTo (path output : String) : IO Unit := do
  let ps := pieces (prune (← Script.bookAt path))
  IO.FS.withFile output .write fun h => ps.forM fun p => h.write p.get
  IO.println s!"{output}: {ps.foldl (· + ·.get.size) 0} bytes"

def writeBook : IO Unit := do
  match ← Script.jobs with
  | some jobs =>
    for job in jobs do
      match job with
      | [path, output] => writeTo path output
      | _ => throw (IO.userError s!"a job is book<TAB>output, not {job}")
  | none => writeTo (← Script.env "BOOK") (← Script.env "OUTPUT")

#eval writeBook
