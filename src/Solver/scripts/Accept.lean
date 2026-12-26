import Book.Prune
import Shared.DataForm
import Shared.Script
import Solver.Logs

-- Accept
-- ======
--
-- What a book of src/main.bend needs to judge the next one (src/Solver/Chain.lean), besides that it is right: it holds
-- the laws of its own compiler and of its own solver, the program of src/Solver/Core/serve.bend (lacking). Lean compares
-- names, types and the defs that say what a law means; the proofs are what the kernel or the solver judged. Then it
-- writes the pruned books of the two programs into WORK, for the compiler. scripts/accepted.ts runs it.
--
--   BOOK=main.bendtt SERVE=serve.bendtt [WORK=folder] lake lean src/Solver/scripts/Accept.lean

namespace Supersolver

def accept : IO Unit := do
  let bk ← Script.book
  let serve ← Script.bookAt (← Script.env "SERVE")
  let lacks := lacking bk serve
  if !lacks.isEmpty then
    throw (IO.userError s!"the book lacks {lacks.length} of what the solver's proof speaks of: {", ".intercalate (lacks.take 5)}")
  let some work := (← IO.getEnv "WORK").filter (· != "") | return
  for (name, b) in [("main", bk), ("serve", serve)] do
    IO.FS.writeBinFile s!"{work}/{name}.book" ⟨(write (prune b)).toArray⟩

#eval accept

end Supersolver
