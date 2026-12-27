import Shared.Script

-- BendLaws
-- ========
--
-- As Statements.lean, for the laws that only main.bend's book states, and no Lean theorem, and for what Trusted.lean leaves open:
-- it compares the defs of its lists, and not each other def that they use, such as the model of WASM. Each line of
-- frozen/laws.txt is a def that proves such a law, the programs that the law is about, and a fingerprint: a hash of what the law
-- means. That is the type of the def, and the type and the body of each def that it reaches. Of a program it is the type alone: a
-- program may change as long as its law holds. The code and the tables of the compiler are such programs. The script fails when a
-- fingerprint differs from the file's. With WRITE=1, it writes what it computes into the file instead: for a new line, or a change
-- that the owner approves.
--
--   bend src/main.bend -o main.bendtt
--   BOOK=main.bendtt [WRITE=1] lake lean src/Joining/scripts/BendLaws.lean -- --tstack=4194304

open Quan Term

namespace BendLaws

-- the file, from the root of the repo
def file : System.FilePath := "frozen/laws.txt"

def quan : Quan → UInt64
  | Q0 => 1 | Q1 => 2 | Q2 => 3

def mix (tag : UInt64) (hs : List UInt64) : UInt64 := hs.foldl mixHash tag

-- a hash of a term, and the names of the defs in it, before ks
def look : Term → List String → UInt64 × List String
  | Var i, ks => (mix 11 [hash i], ks)
  | Ref k, ks => (mix 12 [hash k], k :: ks)
  | Lab k, ks => (mix 13 [hash k], ks)
  | Enu l, ks => (mix 14 (l.map hash), ks)
  | Efq, ks => (15, ks)
  | Rfl, ks => (16, ks)
  | Typ a, ks => let (x, ks) := look a ks; (mix 17 [x], ks)
  | Prj a, ks => let (x, ks) := look a ks; (mix 18 [x], ks)
  | Lam q a, ks => let (x, ks) := look a ks; (mix 19 [quan q, x], ks)
  | Ann a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 20 [x, y], ks)
  | Term.Min a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 21 [x, y], ks)
  | Mat k a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 22 [hash k, x, y], ks)
  | Let q a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 23 [quan q, x, y], ks)
  | All q a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 24 [quan q, x, y], ks)
  | App q a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 25 [quan q, x, y], ks)
  | Sig q a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 26 [quan q, x, y], ks)
  | Tup q a b, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; (mix 27 [quan q, x, y], ks)
  | Eql a b c, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; let (z, ks) := look c ks; (mix 28 [x, y, z], ks)
  | Rwt a b c, ks => let (x, ks) := look a ks; let (y, ks) := look b ks; let (z, ks) := look c ks; (mix 29 [x, y, z], ks)

-- the hash of each def that todo reaches, with seen
partial def reach (B : Book) (programs : List String) (todo : List String) (seen : Std.HashMap String UInt64) :
    Except String (Std.HashMap String UInt64) := do
  match todo with
  | [] => pure seen
  | k :: ks =>
    if seen.contains k then reach B programs ks seen else
    let some d := B.get k | throw s!"{k} is not in the book"
    let (t, ks) := look d.T ks
    let (v, ks) := if programs.contains k then (0, ks) else look d.v ks
    reach B programs ks (seen.insert k (mix 30 [hash k, t, v, hash d.o]))

def fingerprint (B : Book) (law : String) (programs : List String) : Except String (Nat × String) := do
  let some d := B.get law | throw s!"{law} is not in the book"
  let (t, ks) := look d.T []
  let seen ← reach B programs ks {}
  for p in programs do unless seen.contains p do throw s!"{law} does not speak of {p}"
  let defs := seen.toArray.qsort (·.1 < ·.1)
  let h := defs.foldl (fun h (_, x) => mixHash h x) t
  let digits := Nat.toDigits 16 h.toNat
  pure (defs.size, String.ofList (List.replicate (16 - digits.length) '0' ++ digits))

def check : IO Unit := do
  let B ← Script.book
  let rows := (← IO.FS.lines file).toList.filter (· != "") |>.map (·.splitOn " ")
  let mut out := #[]
  let mut bad := #[]
  for row in rows do
    let [law, programs, f] := row | throw (IO.userError s!"a line is a def, its programs and a fingerprint, not {row}")
    let (n, g) ← IO.ofExcept (fingerprint B law ((programs.splitOn ",").filter (· != "-")))
    out := out.push s!"{law} {programs} {g}"
    if g != f then bad := bad.push law
    IO.println s!"{law}: {n} defs, {g}{if g == f then "" else s!" (the file says {f})"}"
  if (← IO.getEnv "WRITE") == some "1" then
    IO.FS.writeFile file (String.join (out.toList.map (· ++ "\n")))
  else if !bad.isEmpty then
    throw (IO.userError s!"a law changed: {bad}")

end BendLaws

#eval BendLaws.check
