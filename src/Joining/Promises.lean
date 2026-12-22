import Joining.Compiler
import Joining.Traces
import Joining.Generated.Build
import Joining.Generated.Compile
import Joining.Generated.Incremental

-- Promises
-- ========
--
-- What the laws of main.bend's book besides those of Compiler.lean say about runs, in each
-- book B that --verdict accepts (Book.check B = .ok ()) and that holds the law with this type,
-- and the defs that say what it means (Law.missing): incremental equals fresh
-- (Incremental/Engine/spec.bend), the log is the truth and every function has the right origin
-- (Compiler/Build/spec.bend), and the four laws of sessions (Compiler/spec.bend). An argument
-- of a law is a closed, live term of its type (Has), or the Bend value of a Lean one.
-- src/Joining/scripts/Trusted.lean checks that main.bend's book holds each law (promises).

open Quan Term

set_option linter.unusedSimpArgs false
-- the laws' types hold Word(64n)'s Form.nat 64
set_option maxRecDepth 20000

-- a law, by its name and type, and the defs that say what it means
structure Law where
  defs : List Def
  law : String × Term

-- the names of these defs, and of the law, that B lacks or holds otherwise
def Law.missing (l : Law) (B : Book) : List String :=
  (l.defs.filter fun d => match Book.get B d.k with
    | some e => !(e.k == d.k && e.T == d.T && e.v == d.v && e.o == d.o)
    | none => true).map (·.k) ++
  (match Book.get B l.law.1 with
    | some e => if e.T == l.law.2 then [] else [l.law.1]
    | none => [l.law.1])

def freshLaw : Law := ⟨baseTypes ++ incrementalVersion, «incrementalVersion.Incremental_2f_Engine_2f_spec_3a_incremental__equals__fresh»⟩
def logLaw : Law := ⟨baseTypes ++ buildVersion, «buildVersion.Compiler_2f_Build_2f_spec_3a_the__log__is__the__truth»⟩
def originLaw : Law :=
  ⟨baseTypes ++ existsVersion ++ buildVersion, «buildVersion.Compiler_2f_Build_2f_spec_3a_every__function__has__the__right__origin»⟩
def traceLaw : Law := ⟨sessionVersion, «sessionVersion.Compiler_2f_spec_3a_no__wrong__trace»⟩
def failureLaw : Law := ⟨sessionVersion, «sessionVersion.Compiler_2f_spec_3a_no__other__failure__in__sessions»⟩
def memoryLaw : Law := ⟨sessionVersion, «sessionVersion.Compiler_2f_spec_3a_enough__memory__in__sessions»⟩
def subsetLaw : Law := ⟨sessionVersion, «sessionVersion.Compiler_2f_spec_3a_in__subset__in__sessions»⟩
-- no law, but what compiles_build asks: the def of Compiler.compile, and that Compiler.fuel is a Nat
def compileLaw : Law := ⟨compileVersion, «compileVersion.Compiler_2f_impl_3a_Compiler.fuel»⟩

def promises : List Law := [freshLaw, logLaw, originLaw, traceLaw, failureLaw, memoryLaw, subsetLaw, compileLaw]

theorem Law.holds {l : Law} (h : l.missing B = []) : Contains B l.defs := by
  have h1 := (List.append_eq_nil_iff.1 h).1
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at h1
  intro d m
  have := h1 d m
  revert this
  cases hg : Book.get B d.k with
  | none => simp
  | some d' =>
    obtain ⟨k, T, v, o⟩ := d
    obtain ⟨k', T', v', o'⟩ := d'
    simp only [Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      Option.some.injEq]
    intro ⟨⟨⟨hk, hT⟩, hv⟩, ho⟩
    subst hk hT hv ho
    rfl

theorem Law.get {l : Law} (h : l.missing B = []) : ∃ d, Book.get B l.law.1 = some d ∧ d.T = l.law.2 := by
  have h2 := (List.append_eq_nil_iff.1 h).2
  cases hg : Book.get B l.law.1 with
  | none => simp [hg] at h2
  | some d =>
    by_cases e : d.T = l.law.2
    · exact ⟨d, rfl, e⟩
    · simp [hg, e] at h2

theorem Law.proved {l : Law} (hc : Book.check B = .ok ()) (h : l.missing B = []) : Proved B [] l.law.2 :=
  have ⟨_, hg, hT⟩ := Law.get h
  hT ▸ Proved.law hc hg

-- Values of the theorems, with the types that the laws ask for
-- ------------------------------------------------------------

section
variable {B : Book} (hT : Contains B baseTypes) (cl : Book.Closed B)
include hT cl

private theorem has_nat : Has B (Form.nat n) (Ref "Nat") := plain_nat.has (typed_nat hT cl)
private theorem has_bytes : Has B (bytes p) listBytes := plain_bytes.has (typed_bytes hT cl)
private theorem has_texts : Has B (Form.texts rs) (listOf listBytes) := plain_texts.has (typed_texts hT cl)
private theorem has_nats : Has B (Form.nats ns) listNats := plain_nats.has (typed_nats hT cl)
private theorem has_bools : Has B (Form.bools gs) listBools := plain_bools.has (typed_bools hT cl)
private theorem has_bits : Has B (bits 64 v) (App Q1 (Ref "Word") (Form.nat 64)) := plain_bits.has (typed_bits hT cl)
private theorem has_bool : Has B (Form.bool a) (Ref "Bool") := by
  have := typed_bool hT cl (a = true)
  exact plain_bool.has (by cases ha : a <;> simpa [Form.bool, ha] using this)

end

-- a book as a compile takes it: List<&2, Def>
def bookOf : Term := listOf (Ref "Book_2f_impl_3a_Def")

-- An incremental compile
-- ----------------------

-- Own{}
def own : Term := ctor "Compiler_2f_Build_2f_impl_3a_Own" []

-- Own.runtime(Own{}): the runtime of the compiler, which it puts into each module
def runtimeOf : Term := App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Own.runtime") own

-- Books.same(ds, Book.steps(xs, Nil{})): ds has the same defs as the book that the changes xs
-- make of the empty one, in any order
def sameOf (xs ds : Term) : Term :=
  App Q2 (App Q2 (Ref "Incremental_2f_Engine_2f_spec_3a_Books.same") ds)
    (App Q1 (App Q1 (Ref "Incremental_2f_Engine_2f_spec_3a_Book.steps") xs) (list []))

-- Session.module(Session.steps(xs, Session{Engine.open(rt, n), Nil{}})): the module that a host has
-- after the changes xs, when it follows the patches of an engine that starts with nothing
def incrementalOf (n : Nat) (xs : Term) : Term :=
  App Q1 (Ref "Incremental_2f_Engine_2f_spec_3a_Session.module")
    (App Q1 (App Q1 (Ref "Incremental_2f_Engine_2f_spec_3a_Session.steps") xs)
      (ctor "Incremental_2f_Engine_2f_spec_3a_Session"
        [App Q1 (App Q1 (Ref "Incremental_2f_Engine_2f_impl_3a_Engine.open") runtimeOf) (Form.nat n), list []]))

-- Book.build(rt, n, ds): the module of the book ds, compiled from nothing
def freshOf (n : Nat) (ds : Term) : Term :=
  App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Book.build") runtimeOf) (Form.nat n)) ds

section
variable {B : Book}

theorem own_has (cl : Book.Closed B) (h : Contains B incrementalVersion) : Has B own (Ref "Compiler_2f_Build_2f_impl_3a_Own") := by
  have hO := h «incrementalVersion.Compiler_2f_Build_2f_impl_3a_Own» (by simp [incrementalVersion])
  have hA := h «incrementalVersion.Compiler_2f_Build_2f_impl_3a_Own.arms» (by simp [incrementalVersion])
  refine (plain_ctor (fs := []) nofun).has (typed_pair (A := Enu ["Compiler_2f_Build_2f_impl_3a_Own"])
    (Bt := App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Own.arms") (Var 0)) (.lab (by simp)) ?_
    (.step (.delta hO (cl _ _ hO)) .refl))
  exact typed_label (ks := ["()"]) (by simp)
    (.step (.app (.delta hA (cl _ _ hA)) par_refl) (.step (.hit par_refl) .refl))

-- incremental equals fresh: whatever changes xs the engine got, one after the other, the host has the bytes w that a
-- compile from nothing gives of the book that they leave, or of a book ds with the same defs in another order
theorem incremental_equals_fresh (hc : Book.check B = .ok ())
    (h : freshLaw.missing B = [])
    (hx : Has B xs (listOf (Ref "Incremental_2f_Engine_2f_spec_3a_Step"))) (hd : Has B ds bookOf)
    (hs : Has B s (sameOf xs ds)) :
    ∃ w : List UInt8, Runs B (incrementalOf n xs) (bytes w) ∧ Runs B (freshOf n ds) (bytes w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [freshLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [freshLaw, m])
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have o := own_has cl hI
  have p := (((((Law.proved hc h).app o).app (has_nat hT cl (n := n))).app hx).app hd).app hs
  obtain ⟨v, vv, hv, r, -⟩ := (p.first (X := incrementalOf n xs)).value hc
  obtain ⟨w, rfl⟩ := canon_bytes wt hT cl vv hv.typed
  exact ⟨w, r, (p.eq hc plain_bytes).1 r⟩

end

-- The log of a compile
-- --------------------

-- Known.of(n, ds): what the compiler knows of the book ds, with the fuel n for its optimizer
def knownOf (n : Nat) (ds : Term) : Term :=
  App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Known.of") (Form.nat n)) ds

-- Known.out(Known.of(n, ds), s, d): what it makes of the side s of the def d
def outOf (n : Nat) (ds s d : Term) : Term :=
  App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Known.out") (knownOf n ds)) s) d

-- Known.replay(Known.of(0n, ds), s, Out.log(..), d): the functions that its log gives, when it is done again on
-- the source of d, with no fuel
def replayOf (n : Nat) (ds s d : Term) : Term :=
  App Q2 (App Q1 (App Q1 (App Q2 (Ref "Compiler_2f_Build_2f_spec_3a_Known.replay") (knownOf 0 ds)) s)
    (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Out.log") (outOf n ds s d))) d

-- Out.obj(..): its functions
def objectOf (n : Nat) (ds s d : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Out.obj") (outOf n ds s d)

section
variable {B : Book}

-- the log is the truth: the log that the compiler writes for the side s of the def d of the book ds, done again on
-- the source of d, gives the functions that the compiler made: it gives w exactly when w is Some of these
theorem the_log_is_the_truth (hc : Book.check B = .ok ())
    (h : logLaw.missing B = [])
    (hds : Has B ds bookOf) (hs : Has B s (Ref "Compiler_2f_Native_2f_impl_3a_Side"))
    (hd : Has B d (Ref "Book_2f_impl_3a_Def")) (hw : Plain w) :
    Runs B (replayOf n ds s d) w ↔ Runs B (Form.some (objectOf n ds s d)) w := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [logLaw, m])
  have cl := (book_check B hc).2.1
  have p := (((Law.proved hc h).app (has_nat hT cl (n := n))).app hds).app hs |>.app hd
  exact p.eq hc hw

end

-- Sessions
-- --------

-- Bytes.build(n, p): the module of the book with the bytes p, compiled with the fuel n
def buildOf (n : Nat) (p : List UInt8) : Term :=
  App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.build") (Form.nat n)) (bytes p)

-- Wasm.run_session(f, c, i, rs, e): the Bend version of WASM, run with the fuel f on the module c, for
-- the input i, the answers rs of the host to the requests, and the engine e
def sessionOf (f : Nat) (c : Term) (i : List UInt8) (rs : List (List UInt8)) (e : Engine) : Term :=
  spine (Ref "Wasm_2f_impl_3a_Wasm.run__session")
    [(Q2, Form.nat f), (Q1, c), (Q1, bytes i), (Q1, Form.texts rs), (Q1, engineOf e)]

-- the same on the module with the bytes w
def sessionRun (f : Nat) (w i : List UInt8) (rs : List (List UInt8)) (e : Engine) : Term := sessionOf f (bytes w) i rs e

-- Session.gives(p, i, rs, ns): what the book with the bytes p gives for the input i and the answers rs, when its
-- turns take the numbers of steps ns
def tracesOf (p i : List UInt8) (rs : List (List UInt8)) (ns : List Nat) : Term :=
  spine (Ref "Session_2f_impl_3a_Session.gives") [(Q1, bytes p), (Q1, bytes i), (Q1, Form.texts rs), (Q1, Form.nats ns)]

-- the outcomes of a session that are no trace: Wasm.SessionOutcome.out_of_memory{} and so on
def sessionOutOfMemory : Term := ctor "Wasm_2f_impl_3a_Wasm.SessionOutcome.out__of__memory" []
def sessionOutOfStack : Term := ctor "Wasm_2f_impl_3a_Wasm.SessionOutcome.out__of__stack" []
def sessionRefused : Term := ctor "Wasm_2f_impl_3a_Wasm.SessionOutcome.refused" []
def sessionUnsupported : Term := ctor "Wasm_2f_impl_3a_Wasm.SessionOutcome.unsupported" []

-- Nat.is_le(Session.need(p, i, rs, ns), Program.memory(m)): m pages hold what the session needs
def sessionFits (p i : List UInt8) (rs : List (List UInt8)) (ns : List Nat) (m : UInt64) : Term :=
  App Q1 (App Q1 (Ref "Nat.is__le") (spine (Ref "Session_2f_impl_3a_Session.need") [(Q2, bytes p), (Q1, bytes i),
    (Q1, Form.texts rs), (Q1, Form.nats ns)])) (App Q1 (Ref "Program_2f_impl_3a_Program.memory") (bits 64 m.toNat))

section
variable {B : Book}

-- the sides of an equation in a law of sessions, at the values of the theorem
local macro "session_sides" : tactic => `(tactic| (simp only [sessionOf, engine_form]; rfl))

-- the compiler with the fuel n, as the laws of sessions name it: p => Bytes.build(n, p), where n is the variable 0
private def compilerAt : Term := Lam Q1 (App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.build") (Var 1)) (Var 0))

theorem betas_nat : (Form.nat n).betas = Form.nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Form.nat, ctor, List.foldr, Term.betas, ih]

-- the type of a law of sessions, once its def d is unfolded
local macro "session_type" d:term " at " h:ident : tactic =>
  `(tactic| simp [$d:term, compilerAt, Term.betas, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, Ren.up, betas_nat] at $h:ident)

-- a law of sessions says for each fuel n what the def d says of this compiler
private theorem session_law {l : Law} (hc : Book.check B = .ok ()) (hT : Contains B baseTypes) (h : l.missing B = [])
    (hl : l.law.2 = All Q2 (Ref "Nat") (App Q1 (Ref d.k) compilerAt)) (hd : d ∈ l.defs) :
    Proved B [Form.nat n] (App Q1 d.v compilerAt).betas.betas := by
  have p := Law.proved hc h
  rw [hl] at p
  exact (p.app (has_nat hT (book_check B hc).2.1)).unfold hc (Law.holds h d hd)

-- a session of Bytes.build(n, p) goes on as one of the module w that this gives
private theorem session_pars (cl : Book.Closed B) (hw : Runs B (buildOf n p) (bytes w)) :
    Pars B (sessionOf f (buildOf n p) i rs e) (sessionRun f w i rs e) :=
  pars_map (sessionOf f · i rs e) (fun h => .app (.app (.app (.app par_refl h) par_refl) par_refl) par_refl) (hw.pars cl)

-- so what a law says of the first one holds for the second one
private theorem session_gives (hc : Book.check B = .ok ()) (hw : Runs B (buildOf n p) (bytes w)) (q : Proved B env (Eql x z T))
    (hX : sub (Env.sub env) x = sessionOf f (buildOf n p) i rs e) (hv : Plain v) (hz : Runs B (sub (Env.sub env) z) v)
    (hx : x.first = true := by rfl) (hz' : z.first = true := by rfl) : Runs B (sessionRun f w i rs e) v := by
  have h := q.first hX hx
  refine h.pars_runs hc (session_pars (book_check B hc).2.1 hw) ?_ hv ((q.eq hc hv hX rfl hx hz').2 hz)
  have l := h.live
  simp only [sessionOf, sessionRun, Term.spine, live_app] at l ⊢
  exact ⟨⟨⟨⟨l.1.1.1.1, fun _ => plain_bytes.live⟩, l.1.1.2⟩, l.1.2⟩, l.2⟩

-- no wrong trace: a trace that a session of the module w gives is one that the book gives
theorem no_wrong_trace (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : traceLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hr : Runs B (sessionRun f w i rs e) (outcomeOf tr)) :
    ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) := by
  have hT := hB.types
  have hS : Contains B sessionVersion := Law.holds h
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace») hc hT h rfl (by simp [traceLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace» at p0
  have p1 := (((((p0.app (has_nat hT cl (n := f))).app (has_bytes hT cl (p := p))).app (has_bytes hT cl (p := i))).app
    (has_texts hT cl (rs := rs))).app (has_engine hB cl (e := e))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))
  have p2 := p1.app (pars_eq (pars_trans (session_pars cl hw) (hr.pars cl)) ((outcome_run hS).pars cl))
  obtain ⟨_, vs, hs, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨ns, rfl⟩ := canon_nats wt hT cl vs hs.typed
  exact ⟨ns, q.gives hc (plain_some plain_trace)⟩

-- no other failure: when the book gives a trace, a session of the module w on an engine of m pages gives it, runs out
-- of memory or of call stack, or the engine refuses the module, in one fuel f for all of the engine's other choices
theorem no_other_failure_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : failureLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [outcomeOf tr, sessionOutOfMemory, sessionOutOfStack, sessionRefused],
      Runs B (sessionRun f w i rs ⟨m, gs, a, cs, x⟩) r := by
  have hT := hB.types
  have hS : Contains B sessionVersion := Law.holds h
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure») hc hT h rfl (by simp [failureLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure» at p0
  have p1 := (((((p0.app (has_bytes hT cl (p := p))).app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app
    (has_nats hT cl (ns := ns))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (has_bits hT cl (v := m.toNat))
  have p2 := p1.app (runs_eq hc hg (.refl (plain_some plain_trace).value))
  obtain ⟨_, vf, hf, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
  refine ⟨f, fun gs a cs x => ?_⟩
  have q1 := (((q.app (has_bools hT cl (gs := gs))).app (has_bool hT cl (a := a))).app (has_nats hT cl (ns := cs))).app (has_bools hT cl (gs := x))
  rcases q1.either hc hB.ors with r | r
  · exact ⟨_, by simp, session_gives hc hw r (by session_sides) plain_outcome (outcome_run hS)⟩
  rcases r.either hc hB.ors with r | r
  · exact ⟨sessionOutOfMemory, by simp, session_gives hc hw r (by session_sides) plain_end (.refl plain_end.value)⟩
  rcases r.either hc hB.ors with r | r
  · exact ⟨sessionOutOfStack, by simp, session_gives hc hw r (by session_sides) plain_end (.refl plain_end.value)⟩
  · exact ⟨sessionRefused, by simp, session_gives hc hw r (by session_sides) plain_end (.refl plain_end.value)⟩

-- enough memory: with the memory that Session.need asks, on an engine that grants each grow within its pages, accepts
-- the module, and holds frames frames at each call, a session of the module w gives the trace that the book gives, in
-- one fuel f for all such answers cs to calls and all bits x
theorem enough_memory_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : memoryLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)))
    (hm : Runs B (sessionFits p i rs ns m) (Form.bool true)) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x,
      Runs B (sessionRun f w i rs ⟨m, [], true, cs, x⟩) (outcomeOf tr) := by
  have hT := hB.types
  have hS : Contains B sessionVersion := Law.holds h
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory») hc hT h rfl (by simp [memoryLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory» at p0
  have p1 := (((((p0.app (has_bytes hT cl (p := p))).app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app
    (has_nats hT cl (ns := ns))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (has_bits hT cl (v := m.toNat))
  have p2 := (p1.app (runs_eq hc hg (.refl (plain_some plain_trace).value))).app (runs_eq hc hm (.refl (plain_bool (a := true)).value))
  obtain ⟨_, vf, hf, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
  refine ⟨f, fun cs hd x => ?_⟩
  have hh := hB.holdsRun hd
  rw [holds_form] at hh
  have q1 := ((q.app (has_nats hT cl (ns := cs))).app (runs_eq hc hh (.refl (plain_bool (a := true)).value))).app (has_bools hT cl (gs := x))
  exact session_gives hc hw q1 (by session_sides) plain_outcome (outcome_run hS)

-- in subset: a session of the module w is never unsupported
theorem in_subset_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : subsetLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) : ¬ Runs B (sessionRun f w i rs e) sessionUnsupported := by
  intro hr
  have hT := hB.types
  have cl := (book_check B hc).2.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.InSubset») hc hT h rfl (by simp [subsetLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.InSubset» at p0
  have p1 := ((((p0.app (has_nat hT cl (n := f))).app (has_bytes hT cl (p := p))).app (has_bytes hT cl (p := i))).app
    (has_texts hT cl (rs := rs))).app (has_engine hB cl (e := e))
  have hE : Book.get B "Empty" = some «trustedVersion.Empty» := by
    simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
  exact (p1.app (pars_eq (pars_trans (session_pars cl hw) (hr.pars cl)) .refl)).empty hc hE

-- the module w that our compiler, run by the interpreter, writes for the bytes p is Bytes.build(n, p), where n is
-- Compiler.fuel(): so the theorems on sessions hold for w
theorem compiles_build (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : compileLaw.missing B = [])
    (hw : interp B fuel p = some (w, k)) : ∃ n, Runs B (buildOf n p) (bytes w) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := book_check B hc
  have cl := lv.1
  have h1 := Law.holds h «compileVersion.Compiler_2f_impl_3a_Compiler.compile» (by simp [compileLaw, compileVersion])
  -- the fuel is a number
  have ⟨_, hg, hN⟩ := Law.get h
  obtain ⟨v, vv, hv, -, pv⟩ := (hN ▸ Has.ref hg).value hc
  obtain ⟨n, rfl⟩ := canon_nat wt hT cl vv hv.typed
  -- Compiler.compile(p) steps to Bytes.build(Compiler.fuel(), p)
  have r := hB.compiles hw
  rw [compileOf, impl_compile] at r
  have e : Eval B (App Q2 (Ref "Compiler_2f_impl_3a_Compiler.compile") (bytes p))
      (App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.build") (Ref "Compiler_2f_impl_3a_Compiler.fuel")) (bytes p)) :=
    Eval.walk (xs := [(Q2, bytes p)]) h1 (.cons (fun _ => plain_bytes.value) .nil)
      (by simp [«compileVersion.Compiler_2f_impl_3a_Compiler.compile», walk, bindsAt, Quan.live, takes, Term.sub, Env.sub, Term.spine, unspine, Gives.dbytes])
  have hp : Has B (App Q2 (Ref "Compiler_2f_impl_3a_Compiler.compile") (bytes p)) _ :=
    ⟨fun s => by simp only [Term.sub, plain_bytes.sub], live_app.2 ⟨(Has.ref h1).live, fun _ => plain_bytes.live⟩, .app (Has.ref h1).typed (typed_bytes hT cl)⟩
  have hb := (steps_has hc (.step e .refl) hp).1
  have l := hb.live
  simp only [live_app] at l
  refine ⟨n, hb.pars_runs hc (u := buildOf n p) ?_ ?_ plain_bytes (Runs.of_steps (.step e .refl) r)⟩
  · exact pars_map (fun x => App Q2 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.build") x) (bytes p)) (fun h => .app (.app par_refl h) par_refl) pv
  · simp only [buildOf, live_app]
    exact ⟨⟨l.1.1, fun _ => plain_nat.live⟩, l.2⟩

end

-- Origins
-- -------

-- Obj.of(Runtime.funs()): the functions of the runtime
def runtimeFunctions : Term :=
  App Q1 (Ref "Compiler_2f_Object_2f_impl_3a_Obj.of") (Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs")

-- Module.functions(Book.build(rt, n, ds)): the functions of the module of the book ds, read back from its
-- bytes, each with the origin that its name says
def functionsOf (n : Nat) (ds : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Build_2f_spec_3a_Module.functions")
    (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Book.build") runtimeFunctions) (Form.nat n)) ds)

-- Tried.made(c, n, ds): what the compiler makes the functions of ds of, when it links c: the book, the book
-- without the optimizer, or no book
def madeOf (c : Term) (n : Nat) (ds : Term) : Term :=
  App Q1 (App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_spec_3a_Tried.made") c) (Form.nat n)) ds

-- Made.own(m, rt): the compiler's own functions
def compilersOwn (m : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_spec_3a_Made.own") m) runtimeFunctions

-- Part{Home.rt{}, Made.own(m, rt)}: their home
def compilersHome (m : Term) : Term :=
  ctor "Compiler_2f_Link_2f_numbers_3a_Part" [ctor "Compiler_2f_Native_2f_impl_3a_Home.rt" [], compilersOwn m]

-- Parts.linked(Made.own(m, rt), ps): the program of the homes ps
def linkedOf (m ps : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Link_2f_numbers_3a_Parts.linked") (compilersOwn m)) ps

-- Parts.are_made(ps, m, Defs.of(ds)): each home of ps has the functions that the compiler makes of its def in ds
def areMade (ps m ds : Term) : Term :=
  App Q0 (App Q0 (App Q1 (Ref "Compiler_2f_Build_2f_spec_3a_Parts.are__made") ps) m)
    (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") ds)

-- Parts.are_new(ps, [own]): each home of ps is there once, and is not the compiler's own
def areNew (ps m : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Link_2f_numbers_3a_Parts.are__new") ps) (list [compilersHome m])

-- Slots.are_of(Linked.slots(l), Con{own, ps}): each function of the program is one of its home's
def areOf (ps m : Term) : Term :=
  App Q0 (App Q1 (Ref "Compiler_2f_Build_2f_spec_3a_Slots.are__of")
    (App Q1 (Ref "Compiler_2f_Link_2f_numbers_3a_Linked.slots") (linkedOf m ps))) (ctor "Con" [compilersHome m, ps])

-- Linked.functions(l, own, ps): the functions of the program, each with its home, and its code with the numbers
-- of the functions that it names
def originsOf (ps m : Term) : Term :=
  App Q2 (App Q2 (App Q2 (Ref "Compiler_2f_Build_2f_spec_3a_Linked.functions") (linkedOf m ps)) (compilersOwn m)) ps

section
variable {B : Book}

-- every function has the right origin: for a book ds, there is a choice c of what the compiler links, and there are
-- homes ps, each once, each with the functions that the compiler makes of its def in ds, such that the functions read
-- back from the bytes of the module, with the origins that their names say, are those of the program of ps
theorem every_function_has_the_right_origin (hc : Book.check B = .ok ())
    (h : originLaw.missing B = [])
    (hds : Has B ds bookOf) :
    ∃ c ps, (Value B c ∧ Has B c (Ref "Compiler_2f_Build_2f_spec_3a_Tried")) ∧
      (Value B ps ∧ Has B ps (listOf (Ref "Compiler_2f_Link_2f_numbers_3a_Part"))) ∧
      (∃ q, Has B q (areMade ps (madeOf c n ds) ds)) ∧
      Runs B (areNew ps (madeOf c n ds)) (Form.bool true) ∧
      (∃ q, Has B q (areOf ps (madeOf c n ds))) ∧
      ∀ w, Plain w → (Runs B (functionsOf n ds) w ↔ Runs B (Form.some (originsOf ps (madeOf c n ds))) w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [originLaw, m])
  have hS : Contains B existsVersion := fun d m => Law.holds h d (by simp [originLaw, m])
  have hP := Law.holds h «buildVersion.Pair» (by simp [originLaw, buildVersion])
  have p := ((Law.proved hc h).app (has_nat hT (book_check B hc).2.1 (n := n))).app hds
  obtain ⟨c, vc, hc', p⟩ := p.exists hc hS
  obtain ⟨ps, vps, hps, p⟩ := p.exists hc hS
  have ⟨made, p⟩ := p.pair hc hS hP
  have ⟨new, p⟩ := p.pair hc hS hP
  have ⟨of, p⟩ := p.pair hc hS hP
  exact ⟨c, ps, ⟨vc, hc'⟩, ⟨vps, hps⟩, made.2.1, new.gives hc plain_bool, of.2.1, fun w hw => p.eq hc hw⟩

end
