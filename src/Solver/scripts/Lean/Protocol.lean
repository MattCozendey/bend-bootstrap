import Solver.scripts.Lean.Proved

-- Protocol
-- ========
--
-- A proposal for the bytes of a question and of an answer (Protocol of ../Laws.lean): the owner has not
-- approved it. Both are books, as the Lean writer writes them, so our reader reads them (read_write), and
-- no two questions and no two answers have the same bytes. And found_book_of and found_def_of: what is left
-- of the two laws, for any protocol, once our compiler's no_wrong_result is used.
--
--   question  Q, then the book, with one more def before the others: its name is empty, its type is the enum
--             of the names of the open defs, and its body the enum of the names of the goals
--   answer    1 for found, then a book with a def for each body: its name is empty and its type the empty
--             enum. Any other first byte is no found

open Quan Term

namespace Supersolver

def questionDef (holes goals : List String) : Def := ⟨"", Enu holes, Enu goals, false⟩
def bodyDef (v : Term) : Def := ⟨"", Enu [], v, false⟩

def protocol : Protocol where
  ask bk holes goals := 81 :: write (Book.of (questionDef holes goals :: bk.defs))
  found bodies := 49 :: write (Book.of (bodies.map bodyDef))

theorem write_inj (h : write a = write b) : a.defs = b.defs := by
  have h1 := run_write (bk := a)
  have h2 := run_write (bk := b)
  rw [h] at h1
  have e : Form.defs a.defs = Form.defs b.defs := Option.some.inj (h1.symm.trans h2)
  obtain ⟨nm, hn⟩ := Sound.naming (Sound.defsNames a.defs ++ Sound.defsNames b.defs)
  rw [← Sound.defsF_utf nm fun k hk => hn k (by simp [hk]), ← Sound.defsF_utf nm fun k hk => hn k (by simp [hk])] at e
  exact Sound.map_inj' (Sound.defF_inj nm) e

theorem ask_inj (h : protocol.ask bk holes goals = protocol.ask bk' holes' goals') :
    bk.defs = bk'.defs ∧ holes = holes' ∧ goals = goals' := by
  have := write_inj (List.cons.inj h).2
  simp only [Book.of, questionDef, List.cons.injEq, Def.mk.injEq, Enu.injEq] at this
  exact ⟨this.2, this.1.2.1, this.1.2.2.1⟩

theorem found_inj (h : protocol.found vs = protocol.found vs') : vs = vs' := by
  have := write_inj (List.cons.inj h).2
  exact (List.map_inj_right fun a b e => (Def.mk.inj e).2.2.1).1 this

-- What is left
-- ------------

-- a book C that the kernel's theory accepts has the defs of the theory, and a value there of the type T
def Shown (T : Term) : Prop := ∃ C v, Sound.Code C ∧ Sound.Val v (Sound.mk C T)

-- a compiled solver that gives o gives what the solver's book gives
theorem Compiled.gives (hc : Book.check B = .ok ()) (ht : Trusted.missing B = []) (h : Compiled B S w)
    (hr : Runs B (wasmRun f w i e) (resultOf o)) : ∃ k, Gives (prune S) i o k := by
  obtain ⟨fuel, wc, k, f', e', hi, hw⟩ := h
  have hB := Trusted.of_missing ht
  obtain ⟨n, g⟩ := no_wrong_result hc hB hi hw
  exact no_wrong_result hc hB (interp_iff.2 ⟨prune_gives.1 g, Nat.le_refl n⟩) hr

-- the whole book: when the solver's own def gives found, there is a proof of what Law.Book gives
theorem found_book_of {p : Protocol} {missing : Book → Book → List String}
    (h : ∀ B S, Book.WellTyped B ∧ Book.Live B → missing B (prune S) = [] → ∀ bk holes bodies k,
      Gives (prune S) (p.ask bk holes []) (p.found bodies) k → Shown (Sound.bookT (fill bk holes bodies).defs)) :
    found_book_statement p missing := by
  intro B S w hc ht hm hw bk holes bodies f e hr
  obtain ⟨k, g⟩ := hw.gives hc ht hr
  obtain ⟨C, q, hC, hq⟩ := h B S (book_check _ hc) hm bk holes bodies k g
  exact Sound.book_val hq

theorem found_def_of {p : Protocol} {missing : Book → Book → List String}
    (h : ∀ B S, Book.WellTyped B ∧ Book.Live B → missing B (prune S) = [] → ∀ bk holes goals bodies k,
      Gives (prune S) (p.ask bk holes goals) (p.found bodies) k →
        ∀ g ∈ goals, Shown (Solver.provenOf (fill bk holes bodies).defs g)) :
    found_def_statement p missing := by
  intro B S w hc ht hm hw bk holes goals bodies f e hr g hg
  obtain ⟨k, r⟩ := hw.gives hc ht hr
  obtain ⟨C, q, hC, hq⟩ := h B S (book_check _ hc) hm bk holes goals bodies k r g hg
  exact Sound.proven_val hq

#print axioms found_book_of
#print axioms found_def_of
#print axioms ask_inj
#print axioms found_inj

end Supersolver
