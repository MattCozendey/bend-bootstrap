import Lean
import Solver

-- Statements
-- ==========
--
-- Each line of frozen/statements.txt is a theorem that the project promises, and
-- its fingerprint: a hash of what its statement means. That is each constant
-- that the statement reaches, with its type, the value of each definition, and
-- the constructors of each inductive type, but never a theorem's proof. So a
-- change of a definition that a statement uses changes the fingerprint, and a
-- change of a proof does not. The script fails when a fingerprint differs from
-- the file's. With WRITE=1, it writes what it computes into the file instead:
-- for a new line, or a change that the owner approves.
--
--   [WRITE=1] lake lean src/Joining/scripts/Statements.lean

open Lean

namespace Statements

-- the file, from the root of the repo
def file : System.FilePath := "frozen/statements.txt"

-- the parts of a constant that its meaning depends on: its type, and the value
-- of a definition (the value of a theorem is its proof)
def parts : ConstantInfo → List Expr
  | .defnInfo d => [d.type, d.value]
  | .opaqueInfo d => [d.type, d.value]
  | c => [c.type]

-- the constants that the meaning of a constant names
def names : ConstantInfo → List Name
  | .inductInfo d => d.ctors ++ d.type.getUsedConstants.toList
  | c => (parts c).flatMap (·.getUsedConstants.toList)

-- each constant that the constants todo reach, with seen
partial def reach (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then reach env ns seen
    else reach env ((env.find? n).elim [] names ++ ns) (seen.insert n)

-- the hash of the constants that the statement of n reaches, in the order of
-- their names
def fingerprint (env : Environment) (n : Name) : String :=
  let ks := (reach env [n] {}).toList.toArray.qsort (·.toString < ·.toString)
  let h := ks.foldl (init := (7 : UInt64)) fun h k => match env.find? k with
    | some c => (parts c).foldl (fun h e => mixHash h e.hash) (mixHash h (hash k))
    | none => mixHash h (hash k)
  let digits := Nat.toDigits 16 h.toNat
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

def check : CoreM Unit := do
  let env ← getEnv
  let rows := (← IO.FS.lines file).toList.filter (· != "") |>.map (·.splitOn " ")
  let mut out := #[]
  let mut bad := #[]
  for row in rows do
    let (n, f) ← match row with
      | [n, f] => pure (n, f)
      | [n] => pure (n, "")
      | _ => throwError s!"a line is a name and a fingerprint, not {row}"
    let some (.thmInfo _) := env.find? n.toName | throwError s!"{n} is not a theorem"
    let g := fingerprint env n.toName
    out := out.push s!"{n} {g}"
    if g != f then bad := bad.push n
    IO.println s!"{n} {g}{if g == f then "" else s!" (the file says {f})"}"
  if (← IO.getEnv "WRITE") == some "1" then
    IO.FS.writeFile file (String.join (out.toList.map (· ++ "\n")))
  else if !bad.isEmpty then
    throwError s!"a statement changed: {bad}"

end Statements

#eval Statements.check
