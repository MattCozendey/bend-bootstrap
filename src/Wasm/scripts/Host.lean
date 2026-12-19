import Interpreter.Run
import Shared.DataForm
import Shared.Script

-- Host
-- ====
--
-- A test of kind a (bend2 skill): the model's Host section (Wasm.run of
-- src/Wasm/impl.bend), run by the Lean interpreter, against a real host
-- (src/Compiler/tests/host.ts in bun's engine). src/Wasm/tests/agree.ts runs
-- both on the same modules and inputs, and compares them.
--
--   BOOK=<main.bendtt> JOBS=<file> lake lean src/Wasm/scripts/Host.lean
--
-- BOOK is the book of src/main.bend, which holds the
-- model and the compiler. A job is a line of three files, separated by tabs: a
-- module, an input and an output. A module that ends in .book holds a
-- program's book (src/Book/scripts/Write.lean): Compiler.compile makes the
-- module of it, which the job writes to <output>.wasm. A job may also give
-- the engine (Wasm.Engine): two more fields, its pages, and its answers to
-- grows, one character each ('0' refuses a grow, '1' grants it); else it is
-- 2^16 pages and no answers. Then the job writes to the output the outcome of
-- Wasm.run on the module and the input, with 2^22 steps, on that engine: its
-- name (Wasm.Outcome), and for a result, a second line of its bytes in hex.
-- With the book of target.bend, the last two fields select the target
-- (baseline or fast) and the instruction budget.

open Quan Term

-- the name of an outcome and, for a result, its bytes; the labels of the book
-- carry the prefix of their file (bend -o)
def outcome : Term → String × Option (List UInt8)
  | Tup Q1 (Lab k) (Tup Q1 bs (Lab "()")) => (outcomeName k, unbytes bs)
  | Tup Q1 (Lab k) (Lab "()") => (outcomeName k, none)
  | _ => ("stuck", none)
where
  outcomeName (k : String) : String :=
    (Script.unprefixName ["Wasm_2f_impl_3a_Wasm.Outcome.", "impl_3a_Wasm.Outcome."] k).replace "__" "_"

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))

-- 2^22, enough for the compiled programs of agree.ts, as Nat.double applied 22
-- times, which the run unfolds as it needs
def fuel : Term := (List.range 22).foldl (fun t _ => App Q1 (Ref "Nat.double") t) (Form.nat 1)

-- the engine of m pages and the answers gs ('0' refuses a grow, '1' grants
-- it); past them, it grants each grow within the pages
def engine (pfx : String) (m : Nat) (gs : String) : Term :=
  ctor (pfx ++ "Wasm.Engine")
    [ctor "U32" [bits 32 m], list (gs.toList.map fun c => ctor (if c == '1' then "True" else "False") [])]

def main' : IO Unit := do
  let B ← Script.book
  let some jobs ← Script.jobs | throw (IO.userError "JOBS is not set")
  for job in jobs do
    let original := App Q1 (Ref "Wasm_2f_impl_3a_Wasm.run") fuel
    let (module, input, out, e, q, entry) ← match job with
      | [m, i, o] => pure (m, i, o, engine "Wasm_2f_impl_3a_" 65536 "", Q1, original)
      | [m, i, o, p, g] =>
        if p == "fast" || p == "baseline" then
          let selected := App Q1 (Ref "run") (ctor ("Target." ++ p) [])
          pure (m, i, o, engine "impl_3a_" 65536 "", Q2, App Q1 selected (Form.nat g.toNat!))
        else pure (m, i, o, engine "Wasm_2f_impl_3a_" p.toNat! g, Q1, original)
      | _ => throw (IO.userError s!"bad job {job}")
    let w ← if module.endsWith ".book" then do
        let p := (← IO.FS.readBinFile module).toList
        let (c, _) := steps B 40000000000 (App Q2 (Ref "Compiler_2f_impl_3a_Compiler.compile") (bytes p)) 0
        let some ws := unbytes c | throw (IO.userError s!"{module}: Compiler.compile gave no bytes")
        IO.FS.writeBinFile s!"{out}.wasm" ⟨ws.toArray⟩
        pure ws
      else pure (← IO.FS.readBinFile module).toList
    let i := (← IO.FS.readBinFile input).toList
    let run := App Q1 (App Q1 (App q entry (bytes w)) (bytes i)) e
    let (v, _) := steps B 40000000000 run 0
    let (name, bs) := outcome v
    IO.FS.writeFile out (name ++ "\n" ++ (bs.map hex).getD "" ++ "\n")

#eval main'
