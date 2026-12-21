import Joining.Laws

-- OrLaw
-- =====
--
-- The laws whose "there is" part has a property other than one equation
-- (exists_conv, Join.lean): no_other_failure's, for all values of Data
-- types, an Or of equations; enough_memory's, for all values and a proof of
-- an equation, an equation. A proof of such a property is taken apart a
-- piece at a time: the witness (exists_proof), each ∀ (all_proof), each Or
-- (or_value), and the equation (eql_conv). And in_subset, whose property is
-- no equation (Empty).

open Quan Term

set_option linter.unusedSimpArgs false
-- simp on the laws' types goes as deep as Word(64n)'s Form.nat 64
set_option maxRecDepth 20000

-- Base's Or and Either, under their names in main.bend's book
def orVersion : List Def := [«trustedVersion.Or», «trustedVersion.Either», «trustedVersion.Either.arms»]

-- a closed typed term whose evaluation is accessible runs to a value it
-- reduces to (as Join.lean's)
private theorem runs_acc' (wt : Book.WellTyped B) (lv : Book.Live B) :
    Acc (fun u t => Eval B t u) t → Typed B [] t A → ∃ v, Runs B t v ∧ Pars B t v := by
  intro hacc
  induction hacc with
  | intro t _ ih =>
    intro ht
    rcases progress B t A wt lv ht with hv | ⟨u, e⟩
    · exact ⟨t, Runs.refl hv, .refl⟩
    · have pu := eval_pars lv.1 e
      obtain ⟨v, r, p⟩ := ih u e (pars_sr wt ht pu)
      exact ⟨v, Runs.step e r, pars_trans pu p⟩

private theorem one_ren : sub (Subst.one v) (ren Nat.succ t) = t := by
  rw [sub_ren]; exact sub_var t

-- Base's Exists A P unfolds to a Σ over the one label "Tuple" (as Join.lean's)
private theorem exists_pars (cl : Book.Closed B)
    (hE : Book.get B "Exists" = some «existsVersion.Exists»)
    (hS : Book.get B "Sigma" = some «existsVersion.Sigma») :
    Pars B (App Q0 (App Q0 (Ref "Exists") A) P)
      (Sig Q1 (Enu ["Tuple"])
        (App Q1
          (App Q0
            (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") (ren Nat.succ (Lab "Q1"))) (ren Nat.succ (Lab "Q1")))
              (ren Nat.succ A))
            (ren Nat.succ (Lam Q0 (App Q0 (ren Nat.succ P) (Var 0)))))
          (Var 0))) := by
  refine .step (.app (.app (.delta hE (cl _ _ hE)) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Exists»]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.app (.app (.app (.delta hS (cl _ _ hS)) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Sigma»]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  exact .refl

-- Sigma.arms at "Tuple" unfolds to the Σ of the two fields (as Join.lean's)
private theorem arms_pars (cl : Book.Closed B)
    (hA : Book.get B "Sigma.arms" = some «existsVersion.Sigma.arms») :
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Sigma.arms") q0) q1) A) P) (Lab "Tuple"))
      (Sig Q1 A (Sig Q1 (App Q0 (ren Nat.succ P) (Var 0)) (Enu ["()"]))) := by
  refine .step (.app (.app (.app (.app (.app (.delta hA (cl _ _ hA)) par_refl) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«existsVersion.Sigma.arms»]
  refine .step (.app (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.up]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.up, sub_succ]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.hit par_refl) ?_
  exact .refl

-- Base's Or X Y unfolds to a Σ over Inl and Inr
private theorem or_pars (cl : Book.Closed B) (ho : Contains B orVersion) :
    Pars B (App Q0 (App Q0 (Ref "Or") X) Y)
      (Sig Q1 (Enu ["Inl", "Inr"]) (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms")
        (Lab "Q1")) (Lab "Q1")) (ren Nat.succ X)) (ren Nat.succ Y)) (Var 0))) := by
  have hO := ho «trustedVersion.Or» (by simp [orVersion])
  have hE := ho «trustedVersion.Either» (by simp [orVersion])
  refine .step (.app (.app (.delta hO (cl _ _ hO)) par_refl) par_refl) ?_
  dsimp only [«trustedVersion.Or»]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.app (.app (.app (.delta hE (cl _ _ hE)) par_refl) par_refl) par_refl) par_refl) ?_
  dsimp only [«trustedVersion.Either»]
  refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up]
  refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren, Term.ren]
  exact .refl

-- Either.arms at Inl, and at Inr, unfolds to the Σ of its field
private theorem either_pars (cl : Book.Closed B) (ho : Contains B orVersion) :
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms") q0) q1) X) Y) (Lab "Inl"))
      (Sig Q1 X (Enu ["()"])) ∧
    Pars B (App Q1 (App Q0 (App Q0 (App Q0 (App Q0 (Ref "Either.arms") q0) q1) X) Y) (Lab "Inr"))
      (Sig Q1 Y (Enu ["()"])) := by
  have hA := ho «trustedVersion.Either.arms» (by simp [orVersion])
  constructor <;>
  · refine .step (.app (.app (.app (.app (.app (.delta hA (cl _ _ hA)) par_refl) par_refl) par_refl) par_refl) par_refl) ?_
    dsimp only [«trustedVersion.Either.arms»]
    refine .step (.app (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.up]
    refine .step (.app (.app (.app (.beta par_refl par_refl) par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.up, sub_succ]
    refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ]
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, sub_succ, one_ren]
    first
      | exact .step (.hit par_refl) .refl
      | exact .step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl)

-- a run keeps a closed, live term closed and live (the kernel's ev)
private theorem steps_live (lv : Book.Live B) (s : Steps B n t u) :
    Term.Closed t → Term.Live B t → Term.Closed u ∧ Term.Live B u := by
  induction s with
  | refl => exact fun hc hl => ⟨hc, hl⟩
  | step e _ ih => exact fun hc hl => ih (pars_closed (eval_pars lv.1 e) hc) (ev lv e (closed_ren hc) hl).1

-- the fields of a closed, live pair at a live quantity are closed and live
private theorem tup_closed_live (hc : Term.Closed (Tup Q1 a b)) (hl : Term.Live B (Tup Q1 a b)) :
    (Term.Closed a ∧ Term.Live B a) ∧ (Term.Closed b ∧ Term.Live B b) := by
  simp only [Term.Live, Term.live, Quan.live, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hl
  have h σ := hc σ
  simp only [Term.sub, Tup.injEq] at h
  exact ⟨⟨fun σ => (h σ).2.1, hl.1⟩, ⟨fun σ => (h σ).2.2, hl.2⟩⟩

-- a closed, live term of type A runs to a value of type A
theorem runs_value (hc : Book.check B = .ok ()) (hcl : Term.Closed t) (hl : Term.Live B t)
    (ht : Typed B [] t A) : ∃ v, Value B v ∧ Typed B [] v A ∧ Runs B t v := by
  obtain ⟨wt, lv⟩ := book_check B hc
  obtain ⟨v, r, pv⟩ := runs_acc' wt lv (halts B t lv hcl hl) ht
  have vv : Value B v := by obtain ⟨_, _, vv⟩ := r; exact vv
  exact ⟨v, vv, pars_sr wt ht pv, r⟩

-- in a book that --verdict accepts and that holds Base's Exists, a closed,
-- live proof that there is a y : A such that P, for a Data type A, has a
-- witness w: a Data value of type A, with a closed, live proof of P at w
theorem exists_proof (hc : Book.check B = .ok ()) (hk : Contains B existsVersion)
    (hcl : Term.Closed e) (hl : Term.Live B e)
    (ht : Typed B [] e (App Q0 (App Q0 (Ref "Exists") A) (Lam Q0 P))) (hA : Typed B [] A T2) :
    ∃ w q, Data w ∧ Typed B [] w A ∧ Term.Closed q ∧ Term.Live B q ∧ Typed B [] q (Term.inst P w) := by
  obtain ⟨wt, lv⟩ := book_check B hc
  have hE := hk «existsVersion.Exists» (by simp [existsVersion])
  have hS := hk «existsVersion.Sigma» (by simp [existsVersion])
  have hR := hk «existsVersion.Sigma.arms» (by simp [existsVersion])
  obtain ⟨v, ⟨_, sv, vv⟩, pv⟩ := runs_acc' wt lv (halts B e lv hcl hl) ht
  have cv := steps_live lv sv hcl hl
  have hv := pars_sr wt ht pv
  -- the pair of the label and the rest
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv hv ⟨_, exists_pars lv.1 hE hS, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  obtain ⟨k, hk', rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_singleton] at hk'; subst hk'
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb
  -- the pair of the witness and the rest
  obtain ⟨w, b', rfl, hw, hb'⟩ := canon_sig wt vb hb ⟨_, arms_pars lv.1 hR, .refl⟩
  have ⟨vw, vb'⟩ := value_tup vb
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hb'
  -- the pair of the proof and the unit; the proof is closed and live
  obtain ⟨q, u, rfl, hq, -⟩ := canon_sig wt vb' hb' crefl
  have cq := (tup_closed_live (tup_closed_live (tup_closed_live cv.1 cv.2).2.1 (tup_closed_live cv.1 cv.2).2.2).2.1
    (tup_closed_live (tup_closed_live cv.1 cv.2).2.1 (tup_closed_live cv.1 cv.2).2.2).2.2).1
  have hP : Pars B (App Q0 (Lam Q0 (App Q0 (ren Nat.succ (Lam Q0 P)) (Var 0))) w) (Term.inst P w) := by
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, one_ren]
    exact .step (.beta par_refl par_refl) .refl
  exact ⟨w, q, canon_data wt (vw rfl) hw hA, hw, cq.1, cq.2, Typed.conv hq (.conv ⟨_, hP, .refl⟩)⟩

-- a closed, live proof of a ∀, applied to a plain value of its domain, is a
-- closed, live proof of its body at that value
theorem all_proof (hcl : Term.Closed q) (hl : Term.Live B q) (ht : Typed B [] q (All k G P))
    (hg : Plain g) (hgt : Typed B [] g G) :
    Term.Closed (App k q g) ∧ Term.Live B (App k q g) ∧ Typed B [] (App k q g) (Term.inst P g) :=
  ⟨fun σ => by simp only [Term.sub, hcl σ, hg.sub], live_app.2 ⟨hl, fun _ => hg.live⟩, Typed.app ht hgt⟩

-- a closed value of Base's Or X Y holds a closed value of X, or of Y
theorem or_value (wt : Book.WellTyped B) (cl : Book.Closed B) (ho : Contains B orVersion) (vv : Value B v)
    (hv : Typed B [] v (App Q0 (App Q0 (Ref "Or") X) Y)) :
    ∃ q, Value B q ∧ (Typed B [] q X ∨ Typed B [] q Y) := by
  obtain ⟨l, r, rfl, hl', hr⟩ := canon_sig wt vv hv ⟨_, or_pars cl ho, .refl⟩
  obtain ⟨vl, vr⟩ := value_tup vv
  obtain ⟨j, hj, rfl⟩ := canon_enu wt (vl rfl) hl'
  simp only [Term.inst, Term.sub, Subst.one, one_ren] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl
  · obtain ⟨q, u', e, hq, -⟩ := canon_sig wt vr hr ⟨_, (either_pars cl ho).1, .refl⟩
    rw [e] at vr
    exact ⟨q, (value_tup vr).1 rfl, .inl hq⟩
  · obtain ⟨q, u', e, hq, -⟩ := canon_sig wt vr hr ⟨_, (either_pars cl ho).2, .refl⟩
    rw [e] at vr
    exact ⟨q, (value_tup vr).1 rfl, .inr hq⟩

theorem Trusted.ors (hB : Trusted B) : Contains B orVersion := by
  intro d hd
  simp only [orVersion, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · have := hB.get (d := «trustedVersion.Or») (by simp [trustedVersion])
    simpa [Rename.defn, Rename.term, «trustedVersion.Or»] using this
  · have := hB.get (d := «trustedVersion.Either») (by simp [trustedVersion])
    simpa [Rename.defn, Rename.term, «trustedVersion.Either»] using this
  · have := hB.get (d := «trustedVersion.Either.arms») (by simp [trustedVersion])
    simpa [Rename.defn, Rename.term, «trustedVersion.Either.arms»] using this

-- a closed, live call on closed, live arguments
theorem live_args (hk : Book.get B k = some d) (h : ∀ a ∈ xs, Term.Live B a.2) :
    Term.Live B (spine (Ref k) xs) := by
  refine live_spine.2 ⟨?_, fun a ha _ => h a ha⟩
  obtain ⟨j, hj⟩ := index_of_get hk
  simp [Term.Live, Term.live, called, unspine, hj, index_lt hj]

theorem typed_wasm (hB : Trusted B) (cl : Book.Closed B) :
    Typed B [] (wasmOf f (compileOf p) i e) (Ref (impl "Wasm.Outcome")) := by
  have hT := hB.types
  have h1 := Typed.ref (Γ := []) (σ := Var) (hB.get (d := «trustedVersion.Wasm.run») (by simp [trustedVersion]))
  have h2 := Typed.ref (Γ := []) (σ := Var) (hB.get (d := «trustedVersion.Compiler.compile») (by simp [trustedVersion]))
  rw [sub_var] at h1 h2
  simp [Rename.defn, Rename.term, «trustedVersion.Wasm.run», «trustedVersion.Compiler.compile»] at h1 h2
  have hc := Typed.app h2 (typed_bytes hT cl (bs := p))
  simp [Term.inst, Term.sub, Subst.one] at hc
  have := Typed.app (Typed.app (Typed.app (Typed.app h1 (typed_nat hT cl (n := f))) hc)
    (typed_bytes hT cl (bs := i))) (typed_engine hB cl (e := e))
  simpa [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, wasmOf, compileOf, spine] using this

theorem typed_outcome (hB : Trusted B) : Typed B [] (Ref (impl "Wasm.Outcome")) T2 := by
  have := Typed.ref (Γ := []) (σ := Var) (hB.get (d := «trustedVersion.Wasm.Outcome») (by simp [trustedVersion]))
  simpa [sub_var, Rename.defn, Rename.term, «trustedVersion.Wasm.Outcome»] using this

-- the run of WASM on Compiler.compile(p) runs to a plain term that it converts to
theorem wasm_runs (hc : Book.check B = .ok ()) (hB : Trusted B) (pr : Plain r)
    (c : Conv B (wasmOf f (compileOf p) i e) r) : Runs B (wasmOf f (compileOf p) i e) r := by
  have ⟨_, lv⟩ := book_check B hc
  have cl := lv.1
  have hk : Book.get B (impl "Wasm.run") = _ := hB.get (d := «trustedVersion.Wasm.run») (by simp [trustedVersion])
  have hcmp : Book.get B (impl "Compiler.compile") = _ :=
    hB.get (d := «trustedVersion.Compiler.compile») (by simp [trustedVersion])
  have pc : Term.Closed (compileOf p) := closed_call (xs := [(Q2, bytes p)]) (by simp [plain_bytes])
  have lc : Term.Live B (compileOf p) := live_call' (xs := [(Q2, bytes p)]) hcmp (by simp [plain_bytes])
  have cw' : Term.Closed (wasmOf f (compileOf p) i e) :=
    closed_spine.2 ⟨fun _ => rfl, by simp [plain_nat.closed, pc, plain_bytes.closed, plain_engine.closed]⟩
  have lw : Term.Live B (wasmOf f (compileOf p) i e) :=
    live_args hk (fun a ha => by
      simp only [wasmOf, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact plain_nat.live
      · exact lc
      · exact plain_bytes.live
      · exact plain_engine.live)
  exact conv_runs hc cw' lw (typed_wasm hB cl) (typed_outcome hB) pr c

-- a closed value of an equation's type converts its sides
theorem eql_conv (wt : Book.WellTyped B) (v : Value B q) (h : Typed B [] q (Eql x z T)) : Conv B x z :=
  (canon_eql wt v h).2

-- the law no_other_failure: in one fuel f for all of the engine's other
-- choices, gs, a, cs and x
theorem law_no_other_failure (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hg : Runs B (givesOf p i n) (Form.some (bytes o))) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [resultOf o, outOfMemory, outOfStack, refused],
      Runs B (wasmOf f (compileOf p) i ⟨m, gs, a, cs, x⟩) r := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have h0 := hB.law (l := «trustedVersion.Compiler_2f_spec_3a_no__other__failure») (by simp [laws])
  simp [Rename.term, «trustedVersion.Compiler_2f_spec_3a_no__other__failure»] at h0
  have h1 := Typed.app (Typed.app (Typed.app (Typed.app (Typed.app h0 (typed_bytes hT cl (bs := p)))
    (typed_bytes hT cl (bs := i))) (typed_nat hT cl (n := n))) (typed_bytes hT cl (bs := o)))
    (typed_bits hT cl (n := 64) (v := m.toNat))
  simp [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at h1
  have hg' : Runs B (App Q1 (App Q1 (App Q1 (Ref (impl "Program.gives")) (bytes p)) (bytes i)) (Form.nat n))
      (Tup Q1 (Lab "Some") (Tup Q1 (bytes o) (Lab "()"))) := hg
  have h2 := Typed.app h1 (runs_rfl hc hg' (T := maybeList))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, ren_bytes, sub_nat, ren_nat,
    sub_bits, ren_bits] at h2
  obtain ⟨d, hd, -⟩ := hB.declares «trustedVersion.Compiler_2f_spec_3a_no__other__failure» (by simp [laws])
  have hN : Typed B [] (Ref "Nat") T2 := by
    have := Typed.ref (Γ := []) (σ := Var) (hT «evalVersion.Nat» (by simp [baseTypes]))
    simpa [sub_var, «evalVersion.Nat»] using this
  have pa : ∀ a ∈ [(Q2, bytes p), (Q2, bytes i), (Q2, Form.nat n), (Q2, bytes o), (Q2, bits 64 m.toNat),
      (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_bits, Plain.rfl]
  obtain ⟨w, q, dw, tw, cq, lq, tq⟩ := exists_proof hc hB.exists_ (closed_call pa) (live_call' hd pa) h2 hN
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl (data_value dw) tw
  refine ⟨f, fun gs a cs x => ?_⟩
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits] at tq
  have hb : Typed B [] (Form.bool a) (Ref "Bool") := by
    have := typed_bool hT cl (a = true)
    cases ha : a <;> simpa [Form.bool, ha] using this
  obtain ⟨c1, l1, t1⟩ := all_proof cq lq tq plain_bools (by simpa [listBools] using typed_bools hT cl (gs := gs))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_bools,
    ren_bools] at t1
  obtain ⟨c2, l2, t2⟩ := all_proof c1 l1 t1 plain_bool hb
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_bools,
    ren_bools, sub_bool, ren_bool] at t2
  obtain ⟨c3, l3, t3⟩ := all_proof c2 l2 t2 plain_nats (by simpa [listNats] using typed_nats hT cl (cs := cs))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_bools,
    ren_bools, sub_bool, ren_bool, sub_nats, ren_nats] at t3
  obtain ⟨c4, l4, t4⟩ := all_proof c3 l3 t3 plain_bools (by simpa [listBools] using typed_bools hT cl (gs := x))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_bools,
    ren_bools, sub_bool, ren_bool, sub_nats, ren_nats] at t4
  obtain ⟨v, vv, tv, -⟩ := runs_value hc c4 l4 t4
  have run (r : Term) (pr : Plain r) (c : Conv B (App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Wasm.run")) (Form.nat f))
      (App Q2 (Ref (impl "Compiler.compile")) (bytes p))) (bytes i))
      (Tup Q1 (Lab (impl "Wasm.Engine")) (Tup Q1 (bits 64 m.toNat) (Tup Q1 (Form.bools gs) (Tup Q1 (Form.bool a)
        (Tup Q1 (Form.nats cs) (Tup Q1 (Form.bools x) (Lab "()")))))))) r) :
      Runs B (wasmOf f (compileOf p) i ⟨m, gs, a, cs, x⟩) r :=
    wasm_runs hc hB pr (by simpa [wasmOf, engineOf, compileOf, spine, ctor] using c)
  obtain ⟨q1, v1, h1 | h1⟩ := or_value wt cl hB.ors vv tv
  · exact ⟨resultOf o, by simp, run (resultOf o) (plain_ctor (by simp [plain_bytes])) (by simpa [resultOf, ctor] using eql_conv wt v1 h1)⟩
  obtain ⟨q2, v2, h2 | h2⟩ := or_value wt cl hB.ors v1 h1
  · exact ⟨outOfMemory, by simp, run outOfMemory (plain_ctor nofun) (by simpa [outOfMemory, ctor] using eql_conv wt v2 h2)⟩
  obtain ⟨q3, v3, h3 | h3⟩ := or_value wt cl hB.ors v2 h2
  · exact ⟨outOfStack, by simp, run outOfStack (plain_ctor nofun) (by simpa [outOfStack, ctor] using eql_conv wt v3 h3)⟩
  · exact ⟨refused, by simp, run refused (plain_ctor nofun) (by simpa [refused, ctor] using eql_conv wt v3 h3)⟩

-- a closed, live term has no type Base's Empty, a Σ over no label
theorem not_empty (hc : Book.check B = .ok ()) (hB : Trusted B) (hcl : Term.Closed t) (hl : Term.Live B t)
    (ht : Typed B [] t (Ref "Empty")) : False := by
  have ⟨wt, lv⟩ := book_check B hc
  have hE : Book.get B "Empty" = some «trustedVersion.Empty» := by
    simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using
      hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
  obtain ⟨v, ⟨_, _, vv⟩, pv⟩ := runs_acc' wt lv (halts B t lv hcl hl) ht
  have hv := pars_sr wt ht pv
  obtain ⟨a, b, rfl, ha, -⟩ := canon_sig wt vv hv ⟨_, .step (.delta hE (lv.1 _ _ hE)) .refl, .refl⟩
  obtain ⟨k, hk, -⟩ := canon_enu wt ((value_tup vv).1 rfl) ha
  simp at hk

-- the law in_subset: no run of the compiled program is unsupported
theorem law_in_subset (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hr : Runs B (wasmOf f (compileOf p) i e) unsupported) : False := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have h0 := hB.law (l := «trustedVersion.Compiler_2f_spec_3a_in__subset») (by simp [laws])
  simp [Rename.term, «trustedVersion.Compiler_2f_spec_3a_in__subset»] at h0
  have h1 := Typed.app (Typed.app (Typed.app (Typed.app h0 (typed_nat hT cl (n := f)))
    (typed_bytes hT cl (bs := p))) (typed_bytes hT cl (bs := i))) (typed_engine hB cl (e := e))
  simp [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at h1
  have hr' : Runs B (App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Wasm.run")) (Form.nat f))
      (App Q2 (Ref (impl "Compiler.compile")) (bytes p))) (bytes i)) (engineOf e))
      (Tup Q1 (Lab (impl "Wasm.Outcome.unsupported")) (Lab "()")) := hr
  have h2 := Typed.app h1 (runs_rfl hc hr' (T := Ref (impl "Wasm.Outcome")))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, ren_bytes, sub_nat, ren_nat,
    sub_engine, ren_engine] at h2
  obtain ⟨d, hd, -⟩ := hB.declares «trustedVersion.Compiler_2f_spec_3a_in__subset» (by simp [laws])
  have pa : ∀ a ∈ [(Q2, Form.nat f), (Q2, bytes p), (Q2, bytes i), (Q2, engineOf e), (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_engine, Plain.rfl]
  exact not_empty hc hB (closed_call pa) (live_call' hd pa) h2

-- Nat.is_le(Program.need(p, i, n), Program.memory(m))
def bigOf (p i : List UInt8) (n : Nat) (m : UInt64) : Term :=
  App Q1 (App Q1 (Ref (impl "Nat.is__le")) (spine (Ref (impl "Program.need")) [(Q2, bytes p), (Q1, bytes i),
    (Q1, Form.nat n)])) (App Q1 (Ref (impl "Program.memory")) (bits 64 m.toNat))

-- Wasm.holds(cs, Program.frames())
def holdsOf (cs : List Nat) : Term :=
  App Q2 (App Q1 (Ref (impl "Wasm.holds")) (Form.nats cs)) (Ref (impl "Program.frames"))

-- the law enough_memory: in one fuel f for all of the engine's answers cs
-- to calls that hold Program.frames() frames, and all its bits x
theorem law_enough_memory (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hg : Runs B (givesOf p i n) (Form.some (bytes o))) (hb : Runs B (bigOf p i n m) (Form.bool true)) :
    ∃ f, ∀ cs, Runs B (holdsOf cs) (Form.bool true) → ∀ x,
      Runs B (wasmOf f (compileOf p) i ⟨m, [], true, cs, x⟩) (resultOf o) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have h0 := hB.law (l := «trustedVersion.Compiler_2f_spec_3a_enough__memory») (by simp [laws])
  simp [Rename.term, «trustedVersion.Compiler_2f_spec_3a_enough__memory»] at h0
  have h1 := Typed.app (Typed.app (Typed.app (Typed.app (Typed.app h0 (typed_bytes hT cl (bs := p)))
    (typed_bytes hT cl (bs := i))) (typed_nat hT cl (n := n))) (typed_bytes hT cl (bs := o)))
    (typed_bits hT cl (n := 64) (v := m.toNat))
  simp [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren] at h1
  have hg' : Runs B (App Q1 (App Q1 (App Q1 (Ref (impl "Program.gives")) (bytes p)) (bytes i)) (Form.nat n))
      (Tup Q1 (Lab "Some") (Tup Q1 (bytes o) (Lab "()"))) := hg
  have h2 := Typed.app h1 (runs_rfl hc hg' (T := maybeList))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, ren_bytes, sub_nat, ren_nat,
    sub_bits, ren_bits] at h2
  have hb' : Runs B (App Q1 (App Q1 (Ref (impl "Nat.is__le")) (App Q1 (App Q1 (App Q2 (Ref (impl "Program.need"))
      (bytes p)) (bytes i)) (Form.nat n))) (App Q1 (Ref (impl "Program.memory")) (bits 64 m.toNat)))
      (Tup Q1 (Lab "True") (Lab "()")) := hb
  have h3 := Typed.app h2 (runs_rfl hc hb' (T := Ref "Bool"))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, ren_bytes, sub_nat, ren_nat,
    sub_bits, ren_bits] at h3
  obtain ⟨d, hd, -⟩ := hB.declares «trustedVersion.Compiler_2f_spec_3a_enough__memory» (by simp [laws])
  have hN : Typed B [] (Ref "Nat") T2 := by
    have := Typed.ref (Γ := []) (σ := Var) (hT «evalVersion.Nat» (by simp [baseTypes]))
    simpa [sub_var, «evalVersion.Nat»] using this
  have pa : ∀ a ∈ [(Q2, bytes p), (Q2, bytes i), (Q2, Form.nat n), (Q2, bytes o), (Q2, bits 64 m.toNat),
      (Q1, Rfl), (Q1, Rfl)], Plain a.2 := by
    simp [plain_nat, plain_bytes, plain_bits, Plain.rfl]
  obtain ⟨w, q, dw, tw, cq, lq, tq⟩ := exists_proof hc hB.exists_ (closed_call pa) (live_call' hd pa) h3 hN
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl (data_value dw) tw
  refine ⟨f, fun cs hh x => ?_⟩
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits] at tq
  obtain ⟨c1, l1, t1⟩ := all_proof cq lq tq plain_nats (by simpa [listNats] using typed_nats hT cl (cs := cs))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_nats,
    ren_nats] at t1
  have hh' : Runs B (App Q2 (App Q1 (Ref (impl "Wasm.holds")) (Form.nats cs)) (Ref (impl "Program.frames")))
      (Tup Q1 (Lab "True") (Lab "()")) := hh
  obtain ⟨c2, l2, t2⟩ := all_proof c1 l1 t1 Plain.rfl (runs_rfl hc hh' (T := Ref "Bool"))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_nats,
    ren_nats] at t2
  obtain ⟨c3, l3, t3⟩ := all_proof c2 l2 t2 plain_bools (by simpa [listBools] using typed_bools hT cl (gs := x))
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, sub_bytes, sub_nat, sub_bits, sub_nats,
    ren_nats, sub_bools, ren_bools] at t3
  obtain ⟨v, vv, tv, -⟩ := runs_value hc c3 l3 t3
  exact wasm_runs hc hB (plain_ctor (by simp [plain_bytes]))
    (by simpa [wasmOf, engineOf, compileOf, spine, ctor, resultOf, Form.bools, Form.bool, list] using eql_conv wt vv tv)
