import Solver.scripts.Lean.Verdict
import Shared.Script

-- Missing
-- =======
--
-- Prints what missing (Verdict.lean) names for two books that `bend -o` wrote: BOOK, of src/main.bend, and
-- SOLVER, of src/Solver/Core/main.bend. No name is what found_def and found_book ask for.
--
--   BOOK=<main.bendtt> SOLVER=<solver.bendtt> lake env lean src/Solver/scripts/Lean/Missing.lean

namespace Supersolver

def printMissing : IO Unit := do
  let B ← Script.book
  let S := prune (← Script.bookAt (← Script.env "SOLVER"))
  let ms := missing B S
  IO.println s!"the solver has {S.defs.length} defs, main.bend's book {B.defs.length}; missing: {ms.length}"
  for m in ms do IO.println s!"  {m}"

#eval printMissing

end Supersolver
