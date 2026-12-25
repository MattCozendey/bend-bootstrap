import Solver.scripts.Lean.Renamed
import Solver.scripts.Lean.Fill

-- Claim
-- =====
--
-- What a proof of Law.Run (src/Solver/Core/run_law.bend) about the def m says, in a book B that has it, the
-- theory and the reader under the names of theoryVersion: when m gives the answer found for a question, the
-- filled book is proven, or each goal in it.

open Quan Term

set_option maxRecDepth 100000

namespace Sound

variable {B : Book}

-- Law.Run(m), as `bend -o` writes it: Bend puts a λ around a def that is an argument
def lawT (m : String) : Term := App Q1 (Ref "Law.Run") (Lam Q2 (App Q2 (Ref m) (Var 0)))

-- the types of the claim, on data
def goalsT (ds : List Def) (gs : List String) : Term := cl "Goals.Proven" [(Q2, Form.defs ds), (Q1, list (gs.map Form.name))]
def claimT (m : String) (i : List UInt8) : Term :=
  App Q1 (App Q1 (Ref "Answer.Claim") (App Q1 (App Q1 (Ref "Tagged.book") (App Q2 (Ref m) (bytes i))) (Ref "U32.lit49")))
    (App Q1 (App Q1 (Ref "Tagged.book") (bytes i)) (Ref "U32.lit81"))

theorem types_of [Code B] : Contains B baseTypes := by
  intro d hd
  simp only [baseTypes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Code.has «theoryVersion.Nat» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Nat.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.List» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.List.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Nil» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Nil.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Con» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Con.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Bool» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Bool.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Maybe» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Maybe.arms» (by simp [theoryVersion])

theorem law_at [Code B] (hk : Book.get B l = some d) (hT : d.T = lawT m) : ∃ v, Val v (mk B (claimT m i)) := by
  have h0 := _root_.Has.ref hk
  rw [hT] at h0
  have cl : Book.Closed B := (Code.lv (B := B)).1
  have hg : Book.get B "Law.Run" = some «theoryVersion.Law.Run» := Code.has «theoryVersion.Law.Run» (by simp [theoryVersion])
  have p : Pars B (lawT m) (inst (match «theoryVersion.Law.Run».v with | Lam _ f => f | t => t) (Lam Q2 (App Q2 (Ref m) (Var 0)))) :=
    .step (.app (.delta hg (cl _ _ hg)) par_refl) (.step (.beta par_refl par_refl) .refl)
  simp [«theoryVersion.Law.Run», Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at p
  have hb : Typed B [] (bytes i) listBytes := typed_bytes types_of cl
  have h1 := h0.at ⟨_, p, .refl⟩
  have h2 := Typed.app h1.typed hb
  have pb : Plain (bytes i) := plain_bytes
  let T : Term := App Q1 (App Q1 (Ref "Answer.Claim") (App Q1 (App Q1 (Ref "Tagged.book")
    (App Q2 (Lam Q2 (App Q2 (Ref m) (Var 0))) (bytes i))) (Ref "U32.lit49"))) (App Q1 (App Q1 (Ref "Tagged.book") (bytes i)) (Ref "U32.lit81"))
  have h3 : _root_.Has B (App Q2 (Ref l) (bytes i)) T := by
    refine ⟨fun s => ?_, live_app.2 ⟨h0.live, fun _ => pb.live⟩, ?_⟩
    · simp only [Term.sub, pb.sub]
    · simpa [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, Ren.up, T] using h2
  obtain ⟨v, hv⟩ := Has.val h3
  exact ⟨v, hv.to (mk_eq.2 ⟨_, .step (.app (.app par_refl (.app (.app par_refl (.beta par_refl par_refl)) par_refl)) par_refl) .refl, .refl⟩)⟩

reds! tagged ["Byte.is__eq", "Byte.from__u32", "Tagged.book.if"] := [("Con", cl "Tagged.book" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, Var 2)])]
reds! tagged_if ["Book.read"] := [("True", cl "Tagged.book.if" [(Q1, ctor "True" []), (Q1, Var 0)])]
reds! bodies' := [("Nil", cl "Defs.bodies" [(Q1, ctor "Nil" [])]),
  ("Con", cl "Defs.bodies" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4])])]
reds! goals ["Proven"] := [("Con", cl "Goals.Proven" [(Q2, Var 0), (Q1, ctor "Con" [Var 1, Var 2])])]
reds! found ["Defs.Good", "Defs.Distinct", "Goals.Proven"] := [("Nil", cl "Found.Claim" [(Q2, Var 0), (Q1, ctor "Nil" [])]),
  ("Con", cl "Found.Claim" [(Q2, Var 0), (Q1, ctor "Con" [Var 1, Var 2])])]
reds! claim ["Found.Claim", "Defs.fill", "Defs.bodies"] := [("all", cl "Answer.Claim" [(Q1, ctor "Some" [Var 0]),
  (Q1, ctor "Some" [ctor "Con" [ctor "Def" [Var 1, ctor "Term.Enu" [Var 2], ctor "Term.Enu" [Var 3], Var 4], Var 5]])])]
reds! tag := [("found", cl "Byte.from__u32" [(Q1, Ref "U32.lit49")]), ("ask", cl "Byte.from__u32" [(Q1, Ref "U32.lit81")])]

theorem tagged_q [Code B] (hr : Contains B reader) (e : qApp Q1 (mk B (Ref "Byte.from__u32")) x = mk B (byte b)) :
    ⟪"Tagged.book" Q1 (mk B (bytes (b :: write bk))) Q1 x⟫ = mk B (Form.some (Form.defs bk.defs)) := by
  refine (tagged.Con (mk B (byte b)) (mk B (bytes (write bk))) x).trans ?_
  rw [e, byte_is_eq_q, beq_self_eq_true]
  refine (tagged_if.True (mk B (bytes (write bk)))).trans ?_
  exact mk_eq.2 ⟨_, (read_write hr).pars (Code.lv (B := B)).1, .refl⟩

variable (nm : Naming)

theorem bodies_q [Code B] : ∀ {vs : List Term}, ⟪"Defs.bodies" Q1 (mk B (defsF nm (vs.map Supersolver.bodyDef)))⟫ = mk B (termsF nm vs)
  | [] => bodies'.Nil
  | v :: vs => by
    refine (bodies'.Con (mk B (nameF nm "")) (mk B (termF nm (Enu []))) (mk B (termF nm v)) (mk B (Form.bool false)) (mk B (defsF nm (vs.map Supersolver.bodyDef)))).trans ?_
    rw [bodies_q]; rfl

theorem goals_val [Code B] {ds : List Def} : ∀ {gs : List String}, (∃ v, Val v (⟪"Goals.Proven" Q2 (mk B (defsF nm ds)) Q1 (mk B (namesF nm gs))⟫)) →
    ∀ g ∈ gs, ∃ v, Val v (⟪"Proven" Q0 (mk B (defsF nm ds)) Q0 (mk B (nameF nm g))⟫)
  | j :: gs, ⟨v, h⟩, g, hg => by
    have h := h.to (goals.Con (mk B (defsF nm ds)) (mk B (nameF nm j)) (mk B (namesF nm gs)))
    obtain ⟨a, b, ha, hb⟩ := val_sigma h
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨a, ha⟩
    · exact goals_val ⟨b, hb⟩ g hg

-- what Law.Run gives in B, when the def m gives the answer found for the question of the book bk
theorem claim_sound [Code B] (hr : Contains B reader) (hk : Book.get B l = some d) (hT : d.T = lawT m)
    (hm : Pars B (App Q2 (Ref m) (bytes (Supersolver.protocol.ask bk holes goals))) (bytes (Supersolver.protocol.found bodies))) :
    (goals = [] → ∃ v, Val v (mk B (bookT (Supersolver.fill bk holes bodies).defs))) ∧
    ∀ g ∈ goals, ∃ v, Val v (mk B (Solver.provenOf (Supersolver.fill bk holes bodies).defs g)) := by
  obtain ⟨v, h⟩ := law_at (i := Supersolver.protocol.ask bk holes goals) hk hT
  let q := Supersolver.questionDef holes goals :: bk.defs
  let a := bodies.map Supersolver.bodyDef
  let fs := (Supersolver.fill bk holes bodies).defs
  obtain ⟨nm, _, hn⟩ := name_all (goals ++ (defsNames q ++ (defsNames a ++ defsNames fs)))
  have eq : defsF nm q = Form.defs q := defsF_utf nm fun k hk => hn k (by simp [hk])
  have ea : defsF nm a = Form.defs a := defsF_utf nm fun k hk => hn k (by simp [hk])
  have ef : defsF nm fs = Form.defs fs := defsF_utf nm fun k hk => hn k (by simp [hk])
  have eg {g} (hg : g ∈ goals) : nameF nm g = Form.name g := nameF_utf nm (hn g (by simp [hg]))
  have e1 : mk B (App Q2 (Ref m) (bytes (Supersolver.protocol.ask bk holes goals))) = mk B (bytes (49 :: write (Book.of a))) :=
    mk_eq.2 ⟨_, hm, .refl⟩
  have e : mk B (claimT m (Supersolver.protocol.ask bk holes goals)) =
      ⟪"Found.Claim" Q2 (mk B (defsF nm fs)) Q1 (mk B (namesF nm goals))⟫ := by
    have t1 : ⟪"Tagged.book" Q1 (mk B (bytes (49 :: write (Book.of a)))) Q1 (mk B (Ref "U32.lit49"))⟫ = mk B (Form.some (Form.defs a)) :=
      tagged_q hr tag.found
    have t2 : ⟪"Tagged.book" Q1 (mk B (bytes (81 :: write (Book.of q)))) Q1 (mk B (Ref "U32.lit81"))⟫ = mk B (Form.some (Form.defs q)) :=
      tagged_q hr tag.ask
    have s : mk B (claimT m (Supersolver.protocol.ask bk holes goals)) =
        ⟪"Answer.Claim" Q1 (⟪"Tagged.book" Q1 (mk B (App Q2 (Ref m) (bytes (Supersolver.protocol.ask bk holes goals)))) Q1 (mk B (Ref "U32.lit49"))⟫)
          Q1 (⟪"Tagged.book" Q1 (mk B (bytes (81 :: write (Book.of q)))) Q1 (mk B (Ref "U32.lit81"))⟫)⟫ := rfl
    rw [s, e1, t1, t2, ← ea, ← eq]
    refine (claim.all (mk B (defsF nm a)) (mk B (nameF nm "")) (mk B (namesF nm holes)) (mk B (namesF nm goals)) (mk B (Form.bool false)) (mk B (defsF nm bk.defs))).trans ?_
    rw [bodies_q, fill_q]; rfl
  have h := h.to e
  refine ⟨fun hg => ⟨v, ?_⟩, fun g hg => ?_⟩
  · subst hg
    refine (h.to (found.Nil (mk B (defsF nm fs)))).to ?_
    unfold bookT defsGoodT distinctT
    show _ = mk B (cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, cl "Defs.Good" [(Q1, Form.defs fs), (Q1, Form.nat 0), (Q1, Form.defs fs)]), (Q0, Lam Q0 (cl "Defs.Distinct" [(Q1, Form.defs fs)]))])
    rw [← ef]
    have c s : sub s (defsF nm fs) = defsF nm fs := (plain_defs nm).sub
    have r s : ren s (defsF nm fs) = defsF nm fs := (plain_defs nm).ren
    have : den [mk B (defsF nm fs)] (Lam Q0 (App Q1 (Ref "Defs.Distinct") (Var 1))) = mk B (Lam Q0 (cl "Defs.Distinct" [(Q1, defsF nm fs)])) := by
      rw [den_cons]
      simp [Sound.cl, spine, sub, Subst.up, env, r]
    rw [this]; rfl
  · cases goals with
    | nil => cases hg
    | cons j gs =>
      obtain ⟨w, hw⟩ := goals_val nm (ds := fs) (gs := j :: gs) ⟨v, h.to (found.Con (mk B (defsF nm fs)) (mk B (nameF nm j)) (mk B (namesF nm gs)))⟩ g hg
      refine ⟨w, hw.to ?_⟩
      rw [ef, eg hg]; rfl

#print axioms claim_sound

end Sound
