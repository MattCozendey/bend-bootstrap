import Book.Prune
import Shared.Script
import Solver.Pieces
import Solver.Talks

-- Accept
-- ======
--
-- What a book of src/main.bend needs to judge the next one (src/Solver/Chain.lean), besides that it is right: it holds
-- the laws of its own compiler and of its own solver, the program of src/Solver/Program/main.bend (lackingWhole). Lean compares
-- names, types and the defs that say what a law means; the proofs are what the kernel or the solver judged. Then it
-- writes the pruned books of the two programs into WORK, for the compiler. scripts/accepted.ts runs it.
--
--   BOOK=main.bendtt PROGRAM=solver.bendtt [WORK=folder] lake lean src/Solver/scripts/Accept.lean

namespace Supersolver

def accept : IO Unit := do
  let bk ← Script.book
  let program ← Script.bookAt (← Script.env "PROGRAM")
  let lacks := lackingWhole bk program
  if !lacks.isEmpty then
    throw (IO.userError s!"the book lacks {lacks.length} of what the solver's proof speaks of: {", ".intercalate (lacks.take 5)}")
  if whole.isNone then IO.println "the solver's program has no proof yet (whole, src/Solver/Talks.lean): it gives forecasts, and no book joins by it"
  let some work := (← IO.getEnv "WORK").filter (· != "") | return
  for (name, b) in [("main", bk), ("solver", program)] do
    -- write (prune b), by pieces_write
    IO.FS.withFile s!"{work}/{name}.book" .write fun h => (pieces (prune b)).forM fun p => h.write p.get

#eval accept

end Supersolver
