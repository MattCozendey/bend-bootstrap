import Book.Prune
import Shared.DataForm
import Shared.Script

-- WriteAll
-- ========
--
-- Writes the bytes of the whole book of a .bendtt file, with no def pruned, as
-- the Lean writer of src/Shared/DataForm.lean writes them (2.3): what the
-- commands B, E and F of src/supersolver.bend take.
--
--   BOOK=prog.bendtt OUTPUT=prog.book lake lean src/Solver/scripts/WriteAll.lean
--   JOBS=jobs lake lean src/Solver/scripts/WriteAll.lean
--
-- With JOBS, it writes each line of that file, "book<TAB>output", in one process.

-- writes the bytes of the whole book at path to output
def writeTo (path output : String) : IO Unit := do
  let bs := write (← Script.bookAt path)
  IO.FS.writeBinFile output ⟨bs.toArray⟩
  IO.println s!"{output}: {bs.length} bytes"

def writeBook : IO Unit := do
  match ← Script.jobs with
  | some jobs =>
    for job in jobs do
      match job with
      | [path, output] => writeTo path output
      | _ => throw (IO.userError s!"a job is book<TAB>output, not {job}")
  | none => writeTo (← Script.env "BOOK") (← Script.env "OUTPUT")

#eval writeBook
