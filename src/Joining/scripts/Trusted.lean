import Joining.Server
import Solver.Gate
import Shared.Script

-- Trusted
-- =======
--
-- Checks that the book of a .bendtt file (main.bend's) holds what the theorems
-- ask of it: each def of trustedDefs and existsVersion, and a def of the type
-- of each law (Trusted.missing, src/Joining/Trusted.lean); and each law of
-- promises, with the defs that say what it means (Law.missing,
-- src/Joining/Promises.lean); and what the law of the gate asks (Gate.missing,
-- src/Solver/Gate.lean). With SERVER, the .bendtt file of src/server.bend,
-- also that the program there has the main that trusted_server is about, and
-- no other def that this book does not have (Server.missing,
-- src/Joining/Server.lean).
--
--   bend src/main.bend -o main.bendtt
--   bend src/server.bend -o server.bendtt
--   BOOK=main.bendtt [SERVER=server.bendtt] lake lean src/Joining/scripts/Trusted.lean

def check : IO Unit := do
  let B ← Script.book
  let defs := (trustedDefs ++ existsVersion ++ (promises ++ [gateLaw]).flatMap (·.defs)).map (·.k)
  let bad := (Trusted.missing B ++ promises.flatMap (·.missing B) ++ Gate.missing B).eraseDups
  IO.println s!"{defs.eraseDups.length} defs, {laws.length + promises.length + 1} laws; missing or different: {bad}"
  let off ← match ← IO.getEnv "SERVER" with
    | some path =>
      let program := prune (← Script.bookAt path)
      let off := Server.missing B program
      IO.println s!"the server: {program.defs.length} defs; missing or different: {off}"
      pure off
    | none => pure []
  if !(bad ++ off).isEmpty then throw (IO.userError "the book does not hold what the theorems ask")

#eval check
