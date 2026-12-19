import Shared.Script
import Joining.Unified

-- Trusted
-- =======
--
-- Checks that the book of a .bendtt file (main.bend's) holds what
-- the current compiler requires, each definition of compilerRequirements currentBody and
-- existsVersion, and a def of the type of each law (currentMissing).
--
--   bend src/main.bend -o main.bendtt
--   BOOK=main.bendtt lake lean src/Joining/scripts/Trusted.lean

def check : IO Unit := do
  let b ← Script.book
  let bad := currentMissing b
  IO.println s!"{(compilerRequirements currentBody ++ existsVersion).length} defs, {laws.length} laws; missing or different: {bad}"
  if !bad.isEmpty then throw (IO.userError "the compiler definitions differ")
  unless serviceCheck b && sessionCheck b && deploymentCheck b do throw (IO.userError "the service routes or replay specification changed")

#eval check
