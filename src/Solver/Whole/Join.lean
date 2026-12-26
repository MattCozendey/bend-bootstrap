import Solver.Whole.Red

-- Join
-- ====
--
-- Law.Whole of spec.bend: when each def of a book ds has a value of Found.Def, from any sessions, these values
-- make one value of Defs.Found, and a proof of Law.Whole gives the whole book.

open Quan Term

namespace Sound

wvals sigmaW := cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, Var 0), (Q0, Var 1)]
wvals unitV := Ref "Unit"
wreds! whole := [("law", Ref "Law.Whole")]
wreds! defs_found ["Found.Def"] := [("Nil", cl "Defs.Found" [(Q2, Var 0), (Q1, ctor "Nil" [])]),
  ("Con", cl "Defs.Found" [(Q2, Var 0), (Q1, ctor "Con" [Var 1, Var 2])])]
wreds! defs_names := [("Nil", cl "Defs.names" [(Q1, ctor "Nil" [])]),
  ("Con", cl "Defs.names" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4])])]

variable {B : Book} [Whole B] {l : List (Qt B)}

-- den at the classes of closed or open terms xs is the class of the instance
omit [Whole B] in
theorem den_terms (xs : List Term) : den (xs.map (mk B)) t = mk B (sub (env xs) t) := by
  rw [den_eq]
  refine mk_eq.2 (conv_subs fun i => mk_eq.1 ?_)
  simp only [env, List.map_map, List.getElem?_map, List.length_map]
  cases xs[i]? with
  | none => rfl
  | some x => exact mk_out (mk B x)

theorem unit_val : Val (ctor "Unit" []) (den l (Ref "Unit")) := by
  refine (unitV.iff (l := l)).2 ?_
  simp only [unitV.arms, arms_cons, arms_nil, fields_end]; exact .inl ⟨_, rfl, rfl⟩

-- the other side of val_sigma
theorem sigma_val {X : Qt B} {p : Quan} {C : Term} (ha : Val a X) (hb : Val b (den (mk B a :: l) C)) :
    Val (ctor "Tuple" [a, b]) (⟪"Sigma" Q0 (mk B (Lab "Q1")) Q0 (mk B (Lab "Q1")) Q0 X Q0 (den l (Lam p C))⟫) := by
  refine (sigmaW.iff (l := [X, den l (Lam p C)])).2 ?_
  simp only [sigmaW.arms, arms_cons, arms_nil, fields_val, fields_end]
  exact .inl ⟨_, rfl, a, _, rfl, ha, b, _, rfl, hb.to den_beta.symm, rfl⟩

-- ds: the class of any book. Values for the names one by one are a value for all of them
theorem defs_found_val {D : Qt B} : ∀ {ks : List Term}, (∀ k ∈ ks, ∃ v, Val v (⟪"Found.Def" Q2 D Q2 (mk B k)⟫)) →
    ∃ v, Val v (⟪"Defs.Found" Q2 D Q1 (mk B (list ks))⟫)
  | [], _ => ⟨_, (unit_val (l := [])).to (defs_found.Nil D).symm⟩
  | k :: ks, h => by
    obtain ⟨a, ha⟩ := h k (.head _)
    obtain ⟨b, hb⟩ := defs_found_val (ks := ks) fun j hj => h j (.tail _ hj)
    exact ⟨_, (sigma_val ha (by exact hb)).to (defs_found.Con D (mk B k) (mk B (list ks))).symm⟩

theorem defs_names_q : ∀ {ds : List Def}, ⟪"Defs.names" Q1 (mk B (Form.defs ds))⟫ = mk B (list (ds.map (Form.name ·.k)))
  | [] => defs_names.Nil
  | d :: ds => by
    refine (defs_names.Con (mk B (Form.name d.k)) (mk B (Form.term d.T)) (mk B (Form.term d.v)) (mk B (Form.bool d.o)) (mk B (Form.defs ds))).trans ?_
    rw [defs_names_q]; rfl

theorem form_defs_val (ds : List Def) : Val (Form.defs ds) (den l defsT) := by
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  rw [← defsF_utf nm hn]
  exact (val_defs nm).2 ⟨ds, rfl⟩

-- the whole book, from its parts. w: the def whose type is Law.Whole
theorem whole_book {ds : List Def} (hk : Book.get B w = some d) (hT : d.T = Ref "Law.Whole")
    (h : ∀ d ∈ ds, ∃ v, Val v (⟪"Found.Def" Q2 (mk B (Form.defs ds)) Q2 (mk B (Form.name d.k))⟫)) :
    (ds.map (·.k)).Nodup ∧ Book.WellTyped (Book.of ds) ∧ Book.Live (Book.of ds) := by
  obtain ⟨f, hf⟩ := Has.val (hT ▸ _root_.Has.ref hk)
  obtain ⟨f, hf⟩ := val_app (hf.to whole.law) (form_defs_val ds)
  obtain ⟨g, hg⟩ := defs_found_val (D := mk B (Form.defs ds)) (ks := ds.map (Form.name ·.k)) fun k hk => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hk; exact h d hd
  rw [← defs_names_q] at hg
  obtain ⟨v, hv⟩ := val_app hf hg
  refine book_val (hv.to ?_)
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds)
  have p : Plain (Form.defs ds) := defsF_utf nm hn ▸ plain_defs nm
  unfold bookT defsGoodT distinctT
  have : den [mk B g, mk B (Form.defs ds)] (Lam Q0 (App Q1 (Ref "Defs.Distinct") (Var 2))) = mk B (Lam Q0 (cl "Defs.Distinct" [(Q1, Form.defs ds)])) := by
    rw [show [mk B g, mk B (Form.defs ds)] = [g, Form.defs ds].map (mk B) from rfl, den_terms]
    simp [Sound.cl, spine, sub, Subst.up, env, p.ren]
  exact congrArg (qApp Q0 (mk B (spine (Ref "Sigma") [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, cl "Defs.Good" [(Q1, Form.defs ds), (Q1, Form.nat 0), (Q1, Form.defs ds)])]))) this

end Sound
