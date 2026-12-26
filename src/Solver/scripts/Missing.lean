import Solver.Logs
import Shared.Script

-- Missing
-- =======
--
-- Checks that the book of a .bendtt file (main.bend's) holds what found_def and found_book ask of
-- it: the defs of the theory and of the reader, and a proof of the solver's law, by its name and
-- type (missingLaw, src/Solver/Verdict.lean). With SOLVER, the .bendtt file of
-- src/Solver/Core/main.bend, also the solver's defs, as the program there has them (missingSolver).
-- With SERVE, that of src/Solver/Core/serve.bend, all that found_sessions and found_logs ask (lacking,
-- src/Solver/Logs.lean).
--
--   bend src/main.bend -o main.bendtt
--   bend src/Solver/Core/main.bend -o solver.bendtt
--   bend src/Solver/Core/serve.bend -o serve.bendtt
--   BOOK=main.bendtt [SOLVER=solver.bendtt] [SERVE=serve.bendtt] lake lean src/Solver/scripts/Missing.lean

namespace Supersolver

def check : IO Unit := do
  let B ← Script.book
  let bad := missingLaw B
  IO.println s!"{theoryVersion.length + reader.length} defs, 1 law; missing or different: {bad}"
  let off ← match ← IO.getEnv "SOLVER" with
    | some path =>
      let S := prune (← Script.bookAt path)
      let off := missingSolver B S
      IO.println s!"the solver: {S.defs.length} defs; missing or different: {off}"
      pure off
    | none => pure []
  let serve ← match ← IO.getEnv "SERVE" with
    | some path =>
      let S ← Script.bookAt path
      let serve := lacking B S
      IO.println s!"the solver with commands: {(prune S).defs.length} defs; missing or different: {serve}"
      pure serve
    | none => pure []
  if !(bad ++ off ++ serve).isEmpty then
    throw (IO.userError "the book does not hold what found_def, found_book and found_sessions ask")

#eval check

end Supersolver
