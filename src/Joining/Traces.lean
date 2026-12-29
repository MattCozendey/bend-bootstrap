import Joining.Proved
import Joining.NeedRun
import Joining.Generated.Sessions

-- Traces
-- ======
--
-- The Bend values that the theorems of Promises.lean pass to the laws besides those of
-- Values.lean: the answers of a host, which are a list of lists of bytes, and the trace of a
-- session (Session/impl.bend, Targets/Wasm/Model/impl.bend). They are plain, and typed in a book that holds
-- the defs of their types. And the closed values of a type List<&2, A> are the lists of closed
-- values of A: lists of Nats (canon_nats), and lists of bytes (canon_bytes).

open Quan Term

set_option linter.unusedSimpArgs false

-- List<&2, A>
def listOf (A : Term) : Term := App Q0 (App Q0 (Ref "List") (Lab "Q2")) A

-- what a session gives: the requests reqs and then the output out, or the requests reqs, the
-- last of which has no answer yet
inductive Trace where
  | halt (reqs : List (List UInt8)) (out : List UInt8)
  | yield (reqs : List (List UInt8))

-- a list of lists of bytes, as a value of Base's List<&2, List<&2, Word(8n)>>
def Form.texts (rs : List (List UInt8)) : Term := list (rs.map bytes)

-- the trace, as a value of Session.Trace
def traceOf : Trace → Term
  | .halt reqs out => ctor "Session_2f_impl_3a_Session.Trace.halt" [Form.texts reqs, bytes out]
  | .yield reqs => ctor "Session_2f_impl_3a_Session.Trace.yield" [Form.texts reqs]

-- the trace, as a value of Outcome (Targets/shared/outcome.bend)
def outcomeOf : Trace → Term
  | .halt reqs out => ctor "Targets_2f_shared_2f_outcome_3a_Outcome.halt" [Form.texts reqs, bytes out]
  | .yield reqs => ctor "Targets_2f_shared_2f_outcome_3a_Outcome.yield" [Form.texts reqs]

-- the outcomes that are no trace: Outcome.out_of_memory{} and so on
def outOfMemory : Term := ctor "Targets_2f_shared_2f_outcome_3a_Outcome.out__of__memory" []
def outOfStack : Term := ctor "Targets_2f_shared_2f_outcome_3a_Outcome.out__of__stack" []
def refused : Term := ctor "Targets_2f_shared_2f_outcome_3a_Outcome.refused" []
-- what the model of a machine does not cover
def unsupported : Term := ctor "Targets_2f_shared_2f_outcome_3a_Outcome.unsupported" []

theorem plain_texts : Plain (Form.texts rs) := plain_list (by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  exact plain_bytes)

theorem plain_trace : Plain (traceOf tr) := by
  cases tr <;> exact plain_ctor (by simp [plain_texts, plain_bytes])

theorem plain_outcome : Plain (outcomeOf tr) := by
  cases tr <;> exact plain_ctor (by simp [plain_texts, plain_bytes])

-- the names that main.bend's book gives four of our names (Impl.lean)
theorem impl_compile : impl "Compiler.compile" = "Targets_2f_Wasm_2f_impl_3a_Compiler.compile" := by decide +kernel
theorem impl_engine : impl "Wasm.Engine" = "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.Engine" := by decide +kernel
theorem impl_holds : impl "Wasm.holds" = "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.holds" := by decide +kernel
theorem impl_frames : impl "Program.frames" = "Program_2f_impl_3a_Program.frames" := by decide +kernel

theorem engine_form : engineOf e = ctor "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.Engine"
    [bits 64 e.pages.toNat, Form.bools e.grows, Form.bool e.accepts, Form.nats e.calls, Form.bools e.bits] := by
  rw [engineOf, impl_engine]

theorem holds_form : holdsOf cs = App Q2 (App Q1 (Ref "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.holds") (Form.nats cs)) (Ref "Program_2f_impl_3a_Program.frames") := by
  rw [holdsOf, impl_holds, impl_frames]

theorem plain_end : Plain (ctor k []) := plain_ctor (fs := []) nofun

theorem plain_some (h : Plain x) : Plain (Form.some x) := plain_ctor (by simpa using h)

-- Lists
-- -----

section
variable {B : Book}

private theorem bt (hT : Contains B baseTypes) (cl : Book.Closed B) (d : Def) (h : d ∈ baseTypes := by simp [baseTypes]) :
    Par B (Ref d.k) d.v := .delta (hT d h) (cl _ _ (hT d h))

private theorem list_pars (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A) :
    Pars B (listOf A) (Sig Q1 (Enu ["Nil", "Con"]) (App Q1 (App Q0 (App Q0 (Ref "List.arms") (Lab "Q2")) A) (Var 0))) := by
  have hr r : ren r A = A := closed_ren hA
  refine .step (.app (.app (bt hT cl «evalVersion.List») par_refl) par_refl) ?_
  refine .step (.app (.beta par_refl par_refl) par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
  refine .step (.beta par_refl par_refl) ?_
  simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
  exact .refl

private theorem arm_pars (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A) :
    Pars B (App Q1 (App Q0 (App Q0 (Ref "List.arms") (Lab "Q2")) A) (Lab "Nil")) (Enu ["()"]) ∧
    Pars B (App Q1 (App Q0 (App Q0 (Ref "List.arms") (Lab "Q2")) A) (Lab "Con")) (Sig Q1 A (Sig Q1 (listOf A) (Enu ["()"]))) := by
  have hr r : ren r A = A := closed_ren hA
  constructor <;>
  · refine .step (.app (.app (.app (bt hT cl «evalVersion.List.arms») par_refl) par_refl) par_refl) ?_
    refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
    first
      | exact .step (.hit par_refl) .refl
      | exact .step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl)

theorem typed_list (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A) (h : ∀ x ∈ xs, Typed B [] x A) :
    Typed B [] (list xs) (listOf A) := by
  induction xs with
  | nil =>
    refine typed_pair (.lab (by simp)) ?_ (list_pars hT cl hA)
    refine typed_label (ks := ["()"]) (by simp) ?_
    simp only [Term.inst, Term.sub, Subst.one, hA _]
    exact (arm_pars hT cl hA).1
  | cons x xs ih =>
    refine typed_pair (.lab (by simp)) ?_ (list_pars hT cl hA)
    simp only [Term.inst, Term.sub, Subst.one, hA _]
    refine typed_pair (Bt := Sig Q1 (listOf A) (Enu ["()"])) (h x (by simp)) ?_ (arm_pars hT cl hA).2
    simp only [Term.inst, Term.sub, listOf, hA _]
    refine typed_pair (Bt := Enu ["()"]) (ih fun y hy => h y (by simp [hy])) (typed_label (ks := ["()"]) (by simp) ?_) .refl
    simp only [Term.inst, Term.sub]; exact .refl

theorem canon_unit (wt : Book.WellTyped B) (v : Value B u) (h : Typed B [] u T) (c : Conv B T (Enu ["()"])) : u = Lab "()" := by
  obtain ⟨k, hk, rfl⟩ := canon_enu wt v (.conv h (.conv c))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rw [hk]

private theorem canon_list_lt (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A) :
    ∀ s v, sizeOf v < s → Value B v → Typed B [] v (listOf A) → ∃ xs, v = list xs ∧ ∀ x ∈ xs, Value B x ∧ Typed B [] x A := by
  intro s
  induction s with
  | zero => intro w hs; omega
  | succ s ih =>
  intro v hs vv h
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv h ⟨_, list_pars hT cl hA, .refl⟩
  have ⟨va, vb⟩ := value_tup vv
  obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Term.inst, Term.sub, Subst.one, hA _] at hb
  rcases hk with rfl | rfl
  · rw [canon_unit wt vb hb ⟨_, (arm_pars hT cl hA).1, .refl⟩]
    exact ⟨[], rfl, nofun⟩
  · obtain ⟨x, c, rfl, hx, hc⟩ := canon_sig wt vb hb ⟨_, (arm_pars hT cl hA).2, .refl⟩
    have ⟨vx, vc⟩ := value_tup vb
    simp only [Term.inst, Term.sub, listOf, hA _] at hc
    obtain ⟨xs, u, rfl, hxs, hu⟩ := canon_sig wt vc hc crefl
    have ⟨vxs, vu⟩ := value_tup vc
    simp only [Term.inst, Term.sub] at hu
    rw [canon_unit wt vu hu crefl]
    obtain ⟨ys, rfl, hy⟩ := ih xs (by simp at hs; omega) (vxs rfl) hxs
    exact ⟨x :: ys, rfl, by simpa using ⟨⟨vx rfl, hx⟩, hy⟩⟩

-- a closed value of the type List<&2, A> is the list of some closed values of the type A
theorem canon_list (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A)
    (v : Value B l) (h : Typed B [] l (listOf A)) : ∃ xs, l = list xs ∧ ∀ x ∈ xs, Value B x ∧ Typed B [] x A :=
  canon_list_lt wt hT cl hA _ l (Nat.lt_succ_self _) v h

theorem canon_nats (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B)
    (v : Value B l) (h : Typed B [] l (listOf (Ref "Nat"))) : ∃ ns, l = Form.nats ns := by
  obtain ⟨xs, rfl, hx⟩ := canon_list wt hT cl (fun _ => rfl) v h
  clear v h
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨n, rfl⟩ := canon_nat wt hT cl (hx x (by simp)).1 (hx x (by simp)).2
    obtain ⟨ns, e⟩ := ih fun y hy => hx y (by simp [hy])
    exact ⟨n :: ns, by simp only [Form.nats, List.map_cons, list] at *; rw [e]⟩

-- Maybe<&2, A>
def maybeOf (A : Term) : Term := App Q0 (App Q0 (Ref "Maybe") (Lab "Q2")) A

-- a closed value of the type Maybe<&2, A> that converts to Some{y} is Some{x}, for a closed
-- value x of A
theorem canon_some (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B) (hA : Term.Closed A)
    (v : Value B m) (h : Typed B [] m (maybeOf A)) (c : Conv B m (Form.some y)) :
    ∃ x, m = Form.some x ∧ Value B x ∧ Typed B [] x A ∧ Conv B x y := by
  have hr r : ren r A = A := closed_ren hA
  have mp : Pars B (maybeOf A) (Sig Q1 (Enu ["None", "Some"]) (App Q1 (App Q0 (App Q0 (Ref "Maybe.arms") (Lab "Q2")) A) (Var 0))) := by
    refine .step (.app (.app (bt hT cl «evalVersion.Maybe») par_refl) par_refl) ?_
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
    exact .refl
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt v h ⟨_, mp, .refl⟩
  have ⟨va, vb⟩ := value_tup v
  -- its label is that of Some{y}
  obtain ⟨u, p1, p2⟩ := c
  obtain ⟨a1, b1, rfl, pa, pb⟩ := pars_pair p1
  obtain ⟨a2, b2, e, qa, qb⟩ := pars_pair p2
  cases e
  cases pars_fix qa
  obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
  cases pars_fix pa
  simp only [Term.inst, Term.sub, Subst.one, hA _] at hb
  have ap : Pars B (App Q1 (App Q0 (App Q0 (Ref "Maybe.arms") (Lab "Q2")) A) (Lab "Some")) (Sig Q1 A (Enu ["()"])) := by
    refine .step (.app (.app (.app (bt hT cl «evalVersion.Maybe.arms») par_refl) par_refl) par_refl) ?_
    refine .step (.app (.app (.beta par_refl par_refl) par_refl) par_refl) ?_
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, hr, hA _]
    exact .step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl)
  obtain ⟨x, t, rfl, hx, ht⟩ := canon_sig wt vb hb ⟨_, ap, .refl⟩
  have ⟨vx, vt⟩ := value_tup vb
  simp only [Term.inst, Term.sub] at ht
  rw [canon_unit wt vt ht crefl] at pb ⊢
  obtain ⟨x1, t1, rfl, px, -⟩ := pars_pair pb
  obtain ⟨y1, t2, e, py, -⟩ := pars_pair qb
  cases e
  exact ⟨x, rfl, vx rfl, hx, x1, px, py⟩

-- Bytes
-- -----

private theorem word_pars (hT : Contains B baseTypes) (cl : Book.Closed B) :
    Pars B (App Q1 (Ref "Word") (Form.nat 0)) (Sig Q1 (Enu ["WNil"]) (App Q1 (Ref "Word.Nil.arms") (Var 0))) ∧
    Pars B (App Q1 (Ref "Word") (Form.nat (n + 1)))
      (Sig Q1 (Enu ["WCon"]) (App Q1 (App Q0 (Ref "Word.Con.arms") (Form.nat n)) (Var 0))) := by
  constructor
  · refine .step (.app (bt hT cl «evalVersion.Word») par_refl) ?_
    refine .step (.split par_refl par_refl par_refl) ?_
    refine .step (.app (.hit par_refl) par_refl) ?_
    refine .step (.hit par_refl) ?_
    exact .step (bt hT cl «evalVersion.Word.Nil») .refl
  · refine .step (.app (bt hT cl «evalVersion.Word») par_refl) ?_
    refine .step (.split par_refl par_refl par_refl) ?_
    refine .step (.app (.miss (by decide) par_refl) par_refl) ?_
    refine .step (.app (.hit par_refl) par_refl) ?_
    refine .step (.split par_refl par_refl par_refl) ?_
    refine .step (.app (.beta par_refl par_refl) par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, Quan.fld]
    refine .step (.hit par_refl) ?_
    refine .step (.app (bt hT cl «evalVersion.Word.Con») par_refl) ?_
    refine .step (.beta par_refl par_refl) ?_
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, plain_nat.ren, plain_nat.sub]
    exact .refl

private theorem canon_bool (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B)
    (v : Value B g) (h : Typed B [] g (Ref "Bool")) : ∃ a, g = Form.bool a := by
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt v h ⟨_, .step (bt hT cl «evalVersion.Bool») .refl, .refl⟩
  have ⟨va, vb⟩ := value_tup v
  obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Term.inst, Term.sub, Subst.one] at hb
  rcases hk with rfl | rfl
  · rw [canon_unit wt vb hb ⟨_, .step (.app (bt hT cl «evalVersion.Bool.arms») par_refl) (.step (.hit par_refl) .refl), .refl⟩]
    exact ⟨false, rfl⟩
  · rw [canon_unit wt vb hb ⟨_, .step (.app (bt hT cl «evalVersion.Bool.arms») par_refl)
      (.step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl)), .refl⟩]
    exact ⟨true, rfl⟩

private theorem canon_bits (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B) :
    Value B v → Typed B [] v (App Q1 (Ref "Word") (Form.nat n)) → ∃ x, x < 2 ^ n ∧ v = bits n x := by
  induction n generalizing v with
  | zero =>
    intro vv h
    obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv h ⟨_, (word_pars (n := 0) hT cl).1, .refl⟩
    have ⟨va, vb⟩ := value_tup vv
    obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp only [Term.inst, Term.sub, Subst.one] at hb
    rw [canon_unit wt vb hb ⟨_, .step (.app (bt hT cl «evalVersion.Word.Nil.arms») par_refl) (.step (.hit par_refl) .refl), .refl⟩]
    exact ⟨0, by decide, rfl⟩
  | succ n ih =>
    intro vv h
    obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt vv h ⟨_, (word_pars hT cl).2, .refl⟩
    have ⟨va, vb⟩ := value_tup vv
    obtain ⟨k, hk, rfl⟩ := canon_enu wt (va rfl) ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp only [Term.inst, Term.sub, Subst.one, Subst.up, plain_nat.ren, plain_nat.sub] at hb
    have r : Pars B (App Q1 (App Q0 (Ref "Word.Con.arms") (Form.nat n)) (Lab "WCon"))
        (Sig Q1 (Ref "Bool") (Sig Q1 (App Q1 (Ref "Word") (Form.nat n)) (Enu ["()"]))) := by
      refine .step (.app (.app (bt hT cl «evalVersion.Word.Con.arms») par_refl) par_refl) ?_
      refine .step (.app (.beta par_refl par_refl) par_refl) ?_
      simp only [Term.inst, Term.sub, Subst.one, Subst.up, plain_nat.ren, plain_nat.sub]
      exact .step (.hit par_refl) .refl
    obtain ⟨g, c, rfl, hg, hc⟩ := canon_sig wt vb hb ⟨_, r, .refl⟩
    have ⟨vg, vc⟩ := value_tup vb
    simp only [Term.inst, Term.sub, plain_nat.sub] at hc
    obtain ⟨w, u, rfl, hw, hu⟩ := canon_sig wt vc hc crefl
    have ⟨vw, vu⟩ := value_tup vc
    simp only [Term.inst, Term.sub] at hu
    rw [canon_unit wt vu hu crefl]
    obtain ⟨g, rfl⟩ := canon_bool wt hT cl (vg rfl) hg
    obtain ⟨x, hx, rfl⟩ := ih (vw rfl) hw
    refine ⟨2 * x + g.toNat, by cases g <;> simp [Nat.pow_succ] <;> omega, ?_⟩
    have h1 : (2 * x + g.toNat) % 2 = g.toNat := by cases g <;> simp <;> omega
    have h2 : (2 * x + g.toNat) / 2 = x := by cases g <;> simp <;> omega
    simp only [bits, h1, h2]
    cases g <;> rfl

theorem canon_bytes (wt : Book.WellTyped B) (hT : Contains B baseTypes) (cl : Book.Closed B)
    (v : Value B l) (h : Typed B [] l (listOf (App Q1 (Ref "Word") (Form.nat 8)))) : ∃ w, l = bytes w := by
  obtain ⟨xs, rfl, hx⟩ := canon_list wt hT cl (fun _ => by simp only [Term.sub, plain_nat.sub]) v h
  clear v h
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨b, hb, rfl⟩ := canon_bits wt hT cl (hx x (by simp)).1 (hx x (by simp)).2
    obtain ⟨w, e⟩ := ih fun y hy => hx y (by simp [hy])
    refine ⟨UInt8.ofNat b :: w, ?_⟩
    have : (UInt8.ofNat b).toNat = b := by simp [Nat.mod_eq_of_lt hb]
    simp only [bytes, List.map_cons, list, byte, this] at *; rw [e]

-- Types
-- -----

theorem has_engine (hB : Trusted B) (cl : Book.Closed B) : Has B (engineOf e) (Ref "Targets_2f_Wasm_2f_Model_2f_impl_3a_Wasm.Engine") := by
  have h := typed_engine hB cl (e := e)
  rw [impl_engine] at h
  exact plain_engine.has h

theorem typed_texts (hT : Contains B baseTypes) (cl : Book.Closed B) : Typed B [] (Form.texts rs) (listOf listBytes) := by
  refine typed_list hT cl (fun _ => ?_) fun x hx => ?_
  · simp [listBytes, word8, Term.sub]
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact typed_bytes hT cl

theorem typed_trace (hT : Contains B baseTypes) (cl : Book.Closed B) (hS : Contains B sessionVersion) :
    Typed B [] (traceOf tr) (Ref "Session_2f_impl_3a_Session.Trace") := by
  have h1 := hS «sessionVersion.Session_2f_impl_3a_Session.Trace» (by simp [sessionVersion])
  have h2 := hS «sessionVersion.Session_2f_impl_3a_Session.Trace.arms» (by simp [sessionVersion])
  cases tr <;>
  · refine typed_pair (A := Enu ["Session_2f_impl_3a_Session.Trace.halt", "Session_2f_impl_3a_Session.Trace.yield"])
      (Bt := App Q1 (Ref "Session_2f_impl_3a_Session.Trace.arms") (Var 0)) (.lab (by simp)) ?_ (.step (.delta h1 (cl _ _ h1)) .refl)
    simp only [Term.inst, Term.sub, Subst.one, List.foldr]
    first
      | refine typed_pair (Bt := Sig Q1 listBytes (Enu ["()"])) (typed_texts hT cl) ?_
          (.step (.app (.delta h2 (cl _ _ h2)) par_refl) (.step (.hit par_refl) .refl))
        simp only [Term.inst, Term.sub, Subst.one, listBytes, word8, sub_nat]
        exact typed_pair (Bt := Enu ["()"]) (typed_bytes hT cl) (typed_label (ks := ["()"]) (by simp) .refl) .refl
      | refine typed_pair (Bt := Enu ["()"]) (typed_texts hT cl) (typed_label (ks := ["()"]) (by simp) .refl) ?_
        exact .step (.app (.delta h2 (cl _ _ h2)) par_refl) (.step (.miss (by decide) par_refl) (.step (.hit par_refl) .refl))

-- Outcome.of(tr)
theorem outcome_run (hS : Contains B sessionVersion) :
    Runs B (App Q1 (Ref "Targets_2f_shared_2f_target_3a_Outcome.of") (traceOf tr)) (outcomeOf tr) := by
  have hk := hS «sessionVersion.Targets_2f_shared_2f_target_3a_Outcome.of» (by simp [sessionVersion])
  cases tr <;>
    exact Kit.call hk (.cons (fun _ => plain_trace.value) .nil)
      (by simp [«sessionVersion.Targets_2f_shared_2f_target_3a_Outcome.of», traceOf, ctor, walk, bindsAt, Quan.live, Quan.fld, takes, Term.sub,
        Env.sub, Term.spine]; rfl) (.refl plain_outcome.value)

end
