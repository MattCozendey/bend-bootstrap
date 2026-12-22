import Shared.Script
import Joining.Promises

-- Trusted
-- =======
--
-- Checks that the book of a .bendtt file (main.bend's) holds what the theorems
-- ask of it: each def of trustedDefs and existsVersion, and a def of the type
-- of each law (Trusted.missing, src/Joining/Trusted.lean); and each law of
-- promises, with the defs that say what it means (Law.missing,
-- src/Joining/Promises.lean).
--
--   bend src/main.bend -o main.bendtt
--   BOOK=main.bendtt lake lean src/Joining/scripts/Trusted.lean

def check : IO Unit := do
  let B ← Script.book
  let defs := (trustedDefs ++ existsVersion ++ promises.flatMap (·.defs)).map (·.k)
  let bad := (Trusted.missing B ++ promises.flatMap (·.missing B)).eraseDups
  IO.println s!"{defs.eraseDups.length} defs, {laws.length + promises.length} laws; missing or different: {bad}"
  if !bad.isEmpty then throw (IO.userError "the book does not hold what the theorems ask")

#eval check
