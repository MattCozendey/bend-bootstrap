import Book.Go
import Book.Write

-- Read
-- ====
--
-- AGENTS.md 3.6.4: the Bend reader (src/Book/impl.bend) gives back
-- each book from the bytes that the Lean writer writes for it. The proof goes
-- through a Lean model of the reader's stack machine, over the terms of its
-- stack items: the model reads back the writer's bytes, and the Bend code does
-- what the model does (src/Book/).

open Quan Term

-- The opening defs token ignores its payload. Give that byte to
-- optimization without changing the definition stream or its size.
def writeWithBudget (budget : UInt8) (bk : Book) : List UInt8 :=
  Write.tok 11 budget ++ bk.defs.reverse.flatMap (Write.defn · ++ Write.tok 12)

theorem read_budget (budget : UInt8) : Contains B reader →
    Runs B (App Q1 (Ref "Book.read") (bytes (writeWithBudget budget bk))) (Form.some (Form.defs bk.defs)) := by
  intro h
  have same : (Read.run (writeWithBudget budget bk) []).bind Read.done = some (Form.defs bk.defs) := by
    have r := run_write (bk := bk)
    rw [write, run_tok (by decide)] at r
    rw [writeWithBudget, run_tok (by decide)]
    exact r
  have hk := h «reader.Book.read» (by simp [reader])
  have ev : Eval B (spine (Ref "Book.read") [(Q1, bytes (writeWithBudget budget bk))])
      (App Q1 (App Q1 (Ref "Book.read.go") (bytes (writeWithBudget budget bk))) (Form.some (list []))) := by
    refine Eval.walk hk (.cons (fun _ => value_bytes) .nil) ?_
    simp [«reader.Book.read», walk, bindsAt, Quan.live, Term.sub, Env.sub, Term.spine, Form.some, list, ctor, takes]
  exact .step ev (go_run h _ [] nofun same)

-- in a book that holds the reader, the reader gives back exactly the book
-- whose bytes the Lean writer wrote
theorem read_write : Contains B reader →
    Runs B (App Q1 (Ref "Book.read") (bytes (write bk))) (Form.some (Form.defs bk.defs)) := read_budget 0
