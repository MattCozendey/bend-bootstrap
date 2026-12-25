import Solver.scripts.Lean.Proved

-- Fill
-- ====
--
-- Defs.fill of src/Solver/spec.bend, on data, is fill of ../Laws.lean.

open Quan Term

namespace Sound

reds! body_if := each Forms.bool fun b => cl "World.body.if" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds! body ["Name.is__eq", "World.body.if"] := [("Nil", cl "World.body" [(Q1, ctor "Nil" []), (Q1, Var 0), (Q2, Var 1), (Q1, Var 2)]),
  ("ConNil", cl "World.body" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Nil" []), (Q2, Var 2), (Q1, Var 3)]),
  ("ConCon", cl "World.body" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Con" [Var 2, Var 3]), (Q2, Var 4), (Q1, Var 5)])]
reds! fill' ["World.body"] := [("Nil", cl "Defs.fill" [(Q1, ctor "Nil" []), (Q2, Var 1), (Q2, Var 2)]),
  ("Con", cl "Defs.fill" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4]), (Q2, Var 10), (Q2, Var 11)])]

variable (nm : Naming)

theorem body_if_q [Code B] {x y : Qt B} : ⟪"World.body.if" Q1 (mk B (Form.bool b)) Q1 x Q1 y⟫ = if b then x else y := by
  cases b
  · exact body_if.False x y
  · exact body_if.True x y

theorem body_q [Code B] : ∀ {ks : List String} {vs : List Term},
    ⟪"World.body" Q1 (mk B (namesF nm ks)) Q1 (mk B (termsF nm vs)) Q2 (mk B (nameF nm k)) Q1 (mk B (termF nm v))⟫ =
      mk B (termF nm (((ks.zip vs).lookup k).getD v))
  | [], vs => body.Nil (mk B (termsF nm vs)) (mk B (nameF nm k)) (mk B (termF nm v))
  | j :: ks, [] => body.ConNil (mk B (nameF nm j)) (mk B (namesF nm ks)) (mk B (nameF nm k)) (mk B (termF nm v))
  | j :: ks, u :: vs => by
    refine (body.ConCon (mk B (nameF nm j)) (mk B (namesF nm ks)) (mk B (termF nm u)) (mk B (termsF nm vs)) (mk B (nameF nm k)) (mk B (termF nm v))).trans ?_
    rw [name_is_eq_q, body_if_q, body_q, List.zip_cons_cons, List.lookup_cons]
    by_cases h : j = k
    · subst h; simp
    · have : (k == j) = false := by simpa using fun e => h e.symm
      simp [h, this]

theorem fillDef_eq : Supersolver.fillDef hs vs d = ⟨d.k, d.T, ((hs.zip vs).lookup d.k).getD d.v, d.o⟩ := by
  unfold Supersolver.fillDef; cases (hs.zip vs).lookup d.k <;> rfl

-- Defs.fill(ds, holes, bodies) is the defs of fill
theorem fill_q [Code B] : ∀ {ds : List Def}, ⟪"Defs.fill" Q1 (mk B (defsF nm ds)) Q2 (mk B (namesF nm holes)) Q2 (mk B (termsF nm bodies))⟫ =
    mk B (defsF nm (ds.map (Supersolver.fillDef holes bodies)))
  | [] => fill'.Nil (mk B (namesF nm holes)) (mk B (termsF nm bodies))
  | d :: ds => by
    refine (fill'.Con (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o)) (mk B (defsF nm ds))
      (mk B (namesF nm holes)) (mk B (termsF nm bodies))).trans ?_
    rw [body_q, fill_q, List.map_cons, fillDef_eq]
    rfl

#print axioms fill_q

end Sound
