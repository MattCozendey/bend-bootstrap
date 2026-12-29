import Joining.Traces

-- Target
-- ======
--
-- What the law of a target (Right, Targets/shared/target.bend) says about runs, once for all machines. A
-- Target has the names that it gives the law: the types of its drivers and of their sizes,
-- its model, and what it says of a driver, of a size and of an outcome. A driver is any closed,
-- live term of its type: nothing here looks into one, so a machine may have any number of lanes
-- and any schedule of them.

open Quan Term

set_option linter.unusedSimpArgs false
-- the law's terms hold Word(64n)'s Form.nat 64
set_option maxRecDepth 20000

structure Target where
  driver : Term
  size : Term
  sizeOf : String
  isOpen : String
  isLimit : String
  isEnough : String
  run : String
  -- how many times the model may use its fuel
  fuel : Quan
  -- the outcomes that is_limit holds of
  ends : List Term

namespace Target

-- run(f, c, i, rs, d): the model with the fuel f and the program c, for the input i, the answers rs of the host to
-- the requests, and the driver d
def runOf (m : Target) (f : Nat) (c : Term) (i : List UInt8) (rs : List (List UInt8)) (d : Term) : Term :=
  spine (Ref m.run) [(m.fuel, Form.nat f), (Q1, c), (Q1, bytes i), (Q1, Form.texts rs), (Q1, d)]

-- is_enough(p, i, rs, ns, s): the size s has the memory that the book with the bytes p needs
def fits (m : Target) (p i : List UInt8) (rs : List (List UInt8)) (ns : List Nat) (s : Term) : Term :=
  spine (Ref m.isEnough) [(Q2, bytes p), (Q1, bytes i), (Q1, Form.texts rs), (Q1, Form.nats ns), (Q1, s)]

-- is_limit(o)
def limits (m : Target) (o : Term) : Term := App Q1 (Ref m.isLimit) o

end Target

-- Session.gives(p, i, rs, ns): what the book with the bytes p gives for the input i and the answers rs, when its
-- turns take the numbers of steps ns
def tracesOf (p i : List UInt8) (rs : List (List UInt8)) (ns : List Nat) : Term :=
  spine (Ref "Session_2f_impl_3a_Session.gives") [(Q1, bytes p), (Q1, bytes i), (Q1, Form.texts rs), (Q1, Form.nats ns)]

-- the program w is right for the book with the bytes p: it gives no wrong trace; when the book gives a trace, it gives it or
-- comes to a limit of the machine, in one fuel for all drivers of a size; with enough memory, on an open driver, it gives it;
-- and it is never outside of what the model covers
def Target.Right (m : Target) (B : Book) (w p : List UInt8) : Prop :=
  (∀ f i rs d tr, Has B d m.driver → Runs B (m.runOf f (bytes w) i rs d) (outcomeOf tr) →
    ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) ∧
  (∀ i rs ns tr s, Has B s m.size → Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    ∃ f, ∀ d, Has B d m.driver → Pars B (App Q1 (Ref m.sizeOf) d) s →
      ∃ r ∈ outcomeOf tr :: m.ends, Runs B (m.runOf f (bytes w) i rs d) r) ∧
  (∀ i rs ns tr s, Has B s m.size → Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    Pars B (m.fits p i rs ns s) (Form.bool true) →
    ∃ f, ∀ d, Has B d m.driver → Pars B (App Q1 (Ref m.sizeOf) d) s → Pars B (App Q1 (Ref m.isOpen) d) (Form.bool true) →
      Runs B (m.runOf f (bytes w) i rs d) (outcomeOf tr)) ∧
  (∀ f i rs d, Has B d m.driver → ¬ Runs B (m.runOf f (bytes w) i rs d) unsupported)

-- Values of the laws, with the types that they ask for
-- ----------------------------------------------------

section
variable {B : Book} (hT : Contains B baseTypes) (cl : Book.Closed B)
include hT cl

theorem has_nat : Has B (Form.nat n) (Ref "Nat") := plain_nat.has (typed_nat hT cl)
theorem has_bytes : Has B (bytes p) listBytes := plain_bytes.has (typed_bytes hT cl)
theorem has_texts : Has B (Form.texts rs) (listOf listBytes) := plain_texts.has (typed_texts hT cl)
theorem has_nats : Has B (Form.nats ns) listNats := plain_nats.has (typed_nats hT cl)
theorem has_bits : Has B (bits 64 v) (App Q1 (Ref "Word") (Form.nat 64)) := plain_bits.has (typed_bits hT cl)
theorem has_bool : Has B (Form.bool a) (Ref "Bool") := by
  have := typed_bool hT cl (a = true)
  exact plain_bool.has (by cases ha : a <;> simpa [Form.bool, ha] using this)

end

theorem betas_nat : (Form.nat n).betas = Form.nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Form.nat, ctor, List.foldr, Term.betas, ih]

theorem proved_ground {T' : Term} (h : Proved B e T) (hT : sub (Env.sub e) T = T' := by rfl) : Proved B [] T' :=
  ⟨nofun, by simpa [env_nil, hT] using h.2.1, by simpa [env_nil, hT] using h.2.2⟩

theorem proved_push {T : Term} (h : Proved B [] (sub (Env.sub e) T)) (he : ∀ a ∈ e, Term.Closed a ∧ Term.Live B a) :
    Proved B e T :=
  ⟨he, by simpa [env_nil] using h.2.1, by simpa [env_nil] using h.2.2⟩

def outcomeType : Term := Ref "Targets_2f_shared_2f_outcome_3a_Outcome"

-- the types of a machine are closed, and no redex; and in B, ends has each outcome that is_limit holds of
structure Target.Ground (m : Target) (B : Book) : Prop where
  driver : Term.Closed m.driver
  size : Term.Closed m.size
  driver_betas : m.driver.betas = m.driver
  size_betas : m.size.betas = m.size
  ends : ∀ o, Value B o → Has B o outcomeType → Pars B (m.limits o) (Form.bool true) → o ∈ m.ends

-- the law
-- -------

-- k(x0, .., xn), each at the quantity 1, as a function of n + 1 variables that the law passes on
private def eta1 (k : String) : Term := Lam Q1 (App Q1 (Ref k) (Var 0))
private def eta5 (q : Quan) (k : String) : Term :=
  Lam Q1 (Lam Q1 (Lam Q1 (Lam Q1 (Lam Q1 (spine (Ref k) [(q, Var 4), (Q1, Var 3), (Q1, Var 2), (Q1, Var 1), (Q1, Var 0)])))))

-- T.Right(Driver, Size, size, is_open, is_limit, is_enough, run, c, p), as the spec of a target has it
def Target.law (m : Target) (c p : Term) : Term :=
  spine (Ref "Targets_2f_shared_2f_target_3a_Right") [(Q0, m.driver), (Q0, m.size), (Q1, eta1 m.sizeOf), (Q1, eta1 m.isOpen),
    (Q1, eta1 m.isLimit), (Q1, eta5 Q2 m.isEnough), (Q1, eta5 m.fuel m.run), (Q1, c), (Q1, p)]

-- the type of a law, once its def d is unfolded
local macro "law_type" d:term "," g:term " at " h:ident : tactic =>
  `(tactic| simp [$d:term, eta1, eta5, Term.spine, Term.betas, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, Ren.up, betas_nat,
    closed_ren ($g).driver, closed_ren ($g).size, ($g).driver _, ($g).size _, ($g).driver_betas, ($g).size_betas] at $h:ident)

section
variable {B : Book}

private theorem bytes_type (cl : Book.Closed B) (hS : Contains B sessionVersion) : Conv B listBytes (Ref "Targets_2f_shared_2f_target_3a_Bytes") := by
  have h := hS «sessionVersion.Targets_2f_shared_2f_target_3a_Bytes» (by simp [sessionVersion])
  exact ⟨_, .refl, .step (.delta h (cl _ _ h)) .refl⟩

private theorem texts_type (cl : Book.Closed B) (hS : Contains B sessionVersion) :
    Conv B (listOf listBytes) (listOf (Ref "Targets_2f_shared_2f_target_3a_Bytes")) := by
  have h := hS «sessionVersion.Targets_2f_shared_2f_target_3a_Bytes» (by simp [sessionVersion])
  exact ⟨_, .refl, .step (.app par_refl (.delta h (cl _ _ h))) .refl⟩

-- a proof of the law of a program that runs to the bytes w says that w is right. The law is k(c, p), where k is what the
-- spec of the target calls it
theorem Target.right (m : Target) (g : m.Ground B) (hc : Book.Sound B) (hB : Trusted B) {c : Term}
    (hk : Book.get B k = some d) (hd : (spine d.v [(Q1, Var 1), (Q1, Var 0)]).betas.betas = m.law (Var 1) (Var 0))
    (h : Proved B [] (App Q1 (App Q1 (Ref k) c) (bytes p))) (hw : Pars B c (bytes w)) : m.Right B w p := by
  have hT := hB.types
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have hS := hB.sessions
  have hE := hB.exists_
  have hP := hB.base «baseVersion.Pair» (by simp [baseVersion])
  have hi {i} : Has B (bytes i) (Ref "Targets_2f_shared_2f_target_3a_Bytes") := (has_bytes hT cl).at (bytes_type cl hS)
  have hrs {rs} : Has B (Form.texts rs) (listOf (Ref "Targets_2f_shared_2f_target_3a_Bytes")) := (has_texts hT cl).at (texts_type cl hS)
  have out {tr} := (outcome_run hS (tr := tr)).pars cl
  -- the law at w, with w and p as variables
  have h := h.red hc (pars_map (fun t => App Q1 (App Q1 (Ref k) t) (bytes p)) (fun r => .app (.app par_refl r) par_refl) hw)
  have h : Proved B [bytes p, bytes w] (App Q1 (App Q1 (Ref k) (Var 1)) (Var 0)) :=
    proved_push h (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact ⟨plain_bytes.closed, plain_bytes.live⟩)
  have h := h.unfold hc hk
  rw [hd] at h
  have h := h.unfold hc (hS «sessionVersion.Targets_2f_shared_2f_target_3a_Right» (by simp [sessionVersion]))
  law_type «sessionVersion.Targets_2f_shared_2f_target_3a_Right», g at h
  have ⟨p1, h⟩ := h.pair hc hE hP
  have ⟨p2, h⟩ := h.pair hc hE hP
  have ⟨p3, p4⟩ := h.pair hc hE hP
  have p1 := p1.unfold hc (hS «sessionVersion.Targets_2f_shared_2f_target_3a_NoWrongTrace» (by simp [sessionVersion]))
  law_type «sessionVersion.Targets_2f_shared_2f_target_3a_NoWrongTrace», g at p1
  have p2 := p2.unfold hc (hS «sessionVersion.Targets_2f_shared_2f_target_3a_NoOtherFailure» (by simp [sessionVersion]))
  law_type «sessionVersion.Targets_2f_shared_2f_target_3a_NoOtherFailure», g at p2
  have p3 := p3.unfold hc (hS «sessionVersion.Targets_2f_shared_2f_target_3a_EnoughMemory» (by simp [sessionVersion]))
  law_type «sessionVersion.Targets_2f_shared_2f_target_3a_EnoughMemory», g at p3
  have p4 := p4.unfold hc (hS «sessionVersion.Targets_2f_shared_2f_target_3a_InSubset» (by simp [sessionVersion]))
  law_type «sessionVersion.Targets_2f_shared_2f_target_3a_InSubset», g at p4
  refine ⟨fun f i rs d tr hd hr => ?_, fun i rs ns tr s hs hg => ?_, fun i rs ns tr s hs hg hm => ?_, fun f i rs d hd hr => ?_⟩
  · have q := ((((p1.app (has_nat hT cl (n := f))).app (hi (i := i))).app (hrs (rs := rs))).app
      (by simpa [g.driver _] using hd)).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))
    obtain ⟨_, vs, hs, q⟩ := ((q.app (pars_eq (hr.pars cl) out)).sigma hc hE).2
    obtain ⟨ns, rfl⟩ := canon_nats wt hT cl vs hs.typed
    exact ⟨ns, q.gives hc (plain_some plain_trace)⟩
  · have q := ((((p2.app (hi (i := i))).app (hrs (rs := rs))).app (has_nats hT cl (ns := ns))).app
      (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (a := s) (by simpa [g.size _] using hs)
    obtain ⟨_, vf, hf, q⟩ := ((q.app (pars_eq (hg.pars cl) .refl)).sigma hc hE).2
    obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
    refine ⟨f, fun d hd hz => ?_⟩
    have q := (q.app (a := d) (by simpa [g.driver _] using hd)).app (pars_eq hz .refl)
    rcases q.either hc hB.either with r | r
    · exact ⟨_, List.mem_cons_self, (r.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS)⟩
    · -- a run that is_limit holds of gives an outcome of ends
      have hX := ((((p4.app (has_nat hT cl (n := f))).app (hi (i := i))).app (hrs (rs := rs))).app
        (a := d) (by simpa [g.driver _] using hd)).asks (X := m.runOf f (bytes w) i rs d)
      obtain ⟨o, vo, ho, ro, po⟩ := hX.value hc
      have t := (r.gives hc plain_bool (X := m.limits (m.runOf f (bytes w) i rs d)) (w := Form.bool true)).pars cl
      obtain ⟨u, a, b⟩ := confluent _ _ _ _ t (pars_app .refl po)
      rw [plain_bool.fix a] at b
      exact ⟨o, List.mem_cons_of_mem _ (g.ends o vo ho b), ro⟩
  · have q := ((((p3.app (hi (i := i))).app (hrs (rs := rs))).app (has_nats hT cl (ns := ns))).app
      (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (a := s) (by simpa [g.size _] using hs)
    obtain ⟨_, vf, hf, q⟩ := (((q.app (pars_eq (hg.pars cl) .refl)).app (pars_eq hm .refl)).sigma hc hE).2
    obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
    refine ⟨f, fun d hd hz ho => ?_⟩
    have q := ((q.app (a := d) (by simpa [g.driver _] using hd)).app (pars_eq hz .refl)).app (pars_eq ho .refl)
    exact (q.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS)
  · have q := (((p4.app (has_nat hT cl (n := f))).app (hi (i := i))).app (hrs (rs := rs))).app
      (a := d) (by simpa [g.driver _] using hd)
    have hE : Book.get B "Empty" = some «trustedVersion.Empty» := by
      simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
    exact (q.app (pars_eq (hr.pars cl) .refl)).empty hc hE

-- an outcome is a trace, or one of the others
theorem outcome_cases (hc : Book.Sound B) (hB : Trusted B) (v : Value B o) (h : Has B o outcomeType) :
    (∃ x, o = Tup Q1 (Lab "Targets_2f_shared_2f_outcome_3a_Outcome.halt") x ∨ o = Tup Q1 (Lab "Targets_2f_shared_2f_outcome_3a_Outcome.yield") x) ∨
    o ∈ ["out__of__memory", "out__of__stack", "refused", "no__result", "unsupported", "trap", "not__done"].map
      fun k => ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) [] := by
  have ⟨wt, lv⟩ := hc
  have h1 := hB.sessions «sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome» (by simp [sessionVersion])
  have h2 := hB.sessions «sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome.arms» (by simp [sessionVersion])
  obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig wt v h.typed ⟨_, .step (.delta h1 (lv.1 _ _ h1)) .refl, .refl⟩
  have ⟨va, vb⟩ := value_tup v
  obtain ⟨j, hj, rfl⟩ := canon_enu wt (va rfl) ha
  simp only [Term.inst, Term.sub, Subst.one] at hb
  have p := pars_leaf (xs := [(Q1, Lab j)]) lv.1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [«sessionVersion.Targets_2f_shared_2f_outcome_3a_Outcome.arms», leaf, Term.spine, Term.sub] at p
  all_goals first
    | exact .inl ⟨_, .inl rfl⟩
    | exact .inl ⟨_, .inr rfl⟩
    | (cases canon_unit wt vb hb ⟨_, p, .refl⟩; exact .inr (by decide))

-- the outcomes that are no trace
def failures : List String := ["out__of__memory", "out__of__stack", "refused", "no__result", "unsupported", "trap", "not__done"]

-- Ground.ends, from what is_limit gives for each outcome: no trace is a limit, and a failure is none or is in ends
theorem Target.ends_of (m : Target) (hc : Book.Sound B) (hB : Trusted B)
    (hh : ∀ x, Pars B (m.limits (Tup Q1 (Lab "Targets_2f_shared_2f_outcome_3a_Outcome.halt") x)) (Form.bool false))
    (hy : ∀ x, Pars B (m.limits (Tup Q1 (Lab "Targets_2f_shared_2f_outcome_3a_Outcome.yield") x)) (Form.bool false))
    (hf : ∀ k ∈ failures, ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) [] ∈ m.ends ∨
      Pars B (m.limits (ctor ("Targets_2f_shared_2f_outcome_3a_Outcome." ++ k) [])) (Form.bool false)) :
    ∀ o, Value B o → Has B o outcomeType → Pars B (m.limits o) (Form.bool true) → o ∈ m.ends := by
  intro o v h p
  have no {t : Term} (a : Pars B t (Form.bool true)) (b : Pars B t (Form.bool false)) : False := by
    obtain ⟨u, a, b⟩ := confluent _ _ _ _ a b
    rw [plain_bool.fix a] at b
    exact absurd (plain_bool.fix b) (by decide)
  rcases outcome_cases hc hB v h with ⟨x, rfl | rfl⟩ | i
  · exact (no p (hh x)).elim
  · exact (no p (hy x)).elim
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 i
    exact (hf k hk).resolve_right (no p)

end
