import Joining.Server
import Solver.Front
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
-- src/Joining/Server.lean). With FRONT, that of src/front.bend, the same for
-- trusted_front (Front.missing, src/Solver/Front.lean).
--
--   bend src/main.bend -o main.bendtt
--   bend src/server.bend -o server.bendtt
--   bend src/front.bend -o front.bendtt
--   BOOK=main.bendtt [SERVER=server.bendtt] [FRONT=front.bendtt] lake lean src/Joining/scripts/Trusted.lean -- --tstack=4194304

def check : IO Unit := do
  let B ← Script.book
  let defs := (trustedDefs ++ existsVersion ++ (promises ++ [gateLaw]).flatMap (·.defs)).map (·.k)
  let bad := (Trusted.missing B ++ promises.flatMap (·.missing B) ++ Gate.missing B).eraseDups
  IO.println s!"{defs.eraseDups.length} defs, {laws.length + promises.length + 1} laws; missing or different: {bad}"
  -- what the program at the path in this variable lacks, when there is one
  let lacks (what var : String) (missing : Book → Book → List String) : IO (List String) := do
    let some path ← IO.getEnv var | pure []
    let program := prune (← Script.bookAt path)
    let off := missing B program
    IO.println s!"{what}: {program.defs.length} defs; missing or different: {off.take 20}"
    pure off
  let off := (← lacks "the server" "SERVER" Server.missing) ++ (← lacks "the front end" "FRONT" Front.missing)
  if !(bad ++ off).isEmpty then throw (IO.userError "the book does not hold what the theorems ask")

#eval check
