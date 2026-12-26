import Solver.Whole.Program
import Shared.Script

-- MissingWhole
-- ============
--
-- Checks that the book of a .bendtt file (main.bend's) holds what found_whole asks of it (missingWhole,
-- src/Solver/Whole/Program.lean): the defs of the solver's program, as its own .bendtt file has them, the theory, the laws,
-- the reader, and the proofs of the laws.
--
--   bend src/main.bend -o main.bendtt
--   bend src/Solver/Program/main.bend -o program.bendtt
--   BOOK=main.bendtt PROGRAM=program.bendtt lake lean src/Solver/scripts/MissingWhole.lean -- --tstack=4194304

namespace Supersolver

def check : IO Unit := do
  let B ← Script.book
  let S := prune (← Script.bookAt (← Script.env "PROGRAM"))
  let bad := missingWhole B S
  IO.println s!"the program: {S.defs.length} defs, the laws: {Link.ours.length} defs; missing or different: {bad.length}"
  -- a fault comes before what is missing only because of it
  bad.take 20 |>.forM IO.println
  unless bad.isEmpty do throw (IO.userError "the book does not hold what found_whole asks")

#eval check

end Supersolver
