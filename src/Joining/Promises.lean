import Joining.Compiler
import Joining.Traces
import Joining.Generated.Base
import Joining.Generated.Build
import Joining.Generated.Compile
import Joining.Generated.Incremental
import Joining.Generated.Server

-- Promises
-- ========
--
-- What the laws of main.bend's book besides those of Compiler.lean say about runs, in each
-- book B that --verdict accepts (Book.check B = .ok ()) and that holds the law with this type,
-- and the defs that say what it means, with all that these need of Base (Law.missing):
-- incremental equals fresh (Incremental/Engine/spec.bend), the log is the truth and every function
-- has the right origin (Compiler/Wasm/Build/spec.bend), the laws of the compile server
-- (Session/Server/spec.bend), and the four laws of sessions (Compiler/Wasm/spec.bend). An argument of a
-- law is a closed, live term of its type (Has), or the Bend value of a Lean one.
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

def freshLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ incrementalVersion, «incrementalVersion.Incremental_2f_Engine_2f_spec_3a_incremental__equals__fresh»⟩
def logLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ buildVersion, «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_the__log__is__the__truth»⟩
def originLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ buildVersion, «buildVersion.Compiler_2f_Wasm_2f_Build_2f_spec_3a_every__function__has__the__right__origin»⟩
def traceLaw : Law := ⟨baseVersion ++ sessionVersion, «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_no__wrong__trace»⟩
def failureLaw : Law := ⟨baseVersion ++ sessionVersion, «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_no__other__failure__in__sessions»⟩
def memoryLaw : Law := ⟨baseVersion ++ sessionVersion, «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_enough__memory__in__sessions»⟩
def subsetLaw : Law := ⟨baseVersion ++ sessionVersion, «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_in__subset__in__sessions»⟩
def incrementalRightLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ orVersion ++ sessionVersion ++ incrementalVersion,
    «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_incremental__is__right»⟩
def clientRightLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ orVersion ++ sessionVersion ++ incrementalVersion ++ serverVersion,
    «sessionVersion.Compiler_2f_Wasm_2f_spec_3a_a__client__has__a__right__module»⟩
def clientLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ incrementalVersion ++ serverVersion, «serverVersion.Session_2f_Server_2f_spec_3a_a__client__has__the__fresh__module»⟩
def partLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ incrementalVersion ++ serverVersion,
    «serverVersion.Session_2f_Server_2f_spec_3a_a__module__has__a__last__part»⟩
def tellsLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ orVersion ++ buildVersion ++ incrementalVersion ++ serverVersion,
    «serverVersion.Session_2f_Server_2f_spec_3a_the__server__tells__the__log»⟩
def workLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ existsVersion ++ incrementalVersion ++ serverVersion,
    «serverVersion.Session_2f_Server_2f_spec_3a_an__untouched__group__is__not__optimized__again»⟩
-- no law of a spec, but what trusted_server asks (Server.lean): a server that takes more requests answers the first ones
-- the same
def sameLaw : Law :=
  ⟨baseTypes ++ baseVersion ++ incrementalVersion ++ serverVersion, «serverVersion.Session_2f_Server_2f_proof_3a_serves.same»⟩
-- no law, but what compiles_build asks: the def of Compiler.compile, and that Compiler.fuel is a Nat
def compileLaw : Law := ⟨compileVersion, «compileVersion.Compiler_2f_Wasm_2f_impl_3a_Compiler.fuel»⟩

def promises : List Law :=
  [freshLaw, logLaw, originLaw, traceLaw, failureLaw, memoryLaw, subsetLaw, incrementalRightLaw, clientRightLaw, compileLaw, clientLaw, partLaw, tellsLaw, workLaw, sameLaw]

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

theorem Law.proved {l : Law} (hc : Book.Sound B) (h : l.missing B = []) : Proved B [] l.law.2 :=
  have ⟨_, hg, hT⟩ := Law.get h
  hT ▸ Proved.law hc hg

-- Values of the theorems, with the types that the laws ask for
-- ------------------------------------------------------------

section
variable {B : Book} (hT : Contains B baseTypes) (cl : Book.Closed B)
include hT cl

theorem has_nat : Has B (Form.nat n) (Ref "Nat") := plain_nat.has (typed_nat hT cl)
theorem has_bytes : Has B (bytes p) listBytes := plain_bytes.has (typed_bytes hT cl)
theorem has_texts : Has B (Form.texts rs) (listOf listBytes) := plain_texts.has (typed_texts hT cl)
private theorem has_nats : Has B (Form.nats ns) listNats := plain_nats.has (typed_nats hT cl)
private theorem has_bools : Has B (Form.bools gs) listBools := plain_bools.has (typed_bools hT cl)
private theorem has_bits : Has B (bits 64 v) (App Q1 (Ref "Word") (Form.nat 64)) := plain_bits.has (typed_bits hT cl)
theorem has_bool : Has B (Form.bool a) (Ref "Bool") := by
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
def runtimeOf : Term := App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Own.runtime") own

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

-- Book.build(rt, n, ds): the module of the book ds, compiled from nothing with the fuel n
def freshOf (n ds : Term) : Term :=
  App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Book.build") runtimeOf) n) ds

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
sound theorem incremental_equals_fresh (hc : Book.check B = .ok ())
    (h : freshLaw.missing B = [])
    (hx : Has B xs (listOf (Ref "Incremental_2f_Engine_2f_spec_3a_Step"))) (hd : Has B ds bookOf)
    (hs : Has B s (sameOf xs ds)) :
    ∃ w : List UInt8, Runs B (incrementalOf n xs) (bytes w) ∧ Runs B (freshOf (Form.nat n) ds) (bytes w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [freshLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [freshLaw, m])
  have ⟨wt, lv⟩ := hc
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
  App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") (knownOf n ds)) s) d

-- Maybe<&2, List<&2, Dr.Choice>>: the type of an optimizer log
def logType : Term :=
  App Q0 (App Q0 (Ref "Maybe") (Lab "Q2")) (listOf (Ref "Compiler_2f_Drive_2f_impl_3a_Choice"))

-- Out.log(Known.out(kn, s, d)): the log written for the side s of the def d
def outLogOf (kn s d : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.log")
    (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") kn) s) d)

-- Out.obj(Known.out(kn, s, d)): the functions made for the side s of the def d
def outObjOf (kn s d : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.obj")
    (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") kn) s) d)

-- Log.Perm(a, b): log b is a permutation of log a
def logPermOf (a b : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Log.Perm") a) b

-- Known.replay(Known.of(0n, ds), s, lg, d): the functions that log lg gives when replayed on
-- the source of d, with no fuel
def replayLogOf (ds s lg d : Term) : Term :=
  App Q2 (App Q1 (App Q1 (App Q2 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Known.replay") (knownOf 0 ds)) s) lg) d

-- Out.obj(..): its functions
def objectOf (n : Nat) (ds s d : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.obj") (outOf n ds s d)

section
variable {B : Book}

-- the log is the truth: there is a permutation lg of the log that the compiler writes for the side s of the def d
-- of the book ds whose replay on the source of d gives the functions that the compiler made
sound theorem the_log_is_the_truth (hc : Book.check B = .ok ())
    (h : logLaw.missing B = [])
    (hds : Has B ds bookOf) (hs : Has B s (Ref "Compiler_2f_Native_2f_impl_3a_Side"))
    (hd : Has B d (Ref "Book_2f_impl_3a_Def")) :
    ∃ lg, (Value B lg ∧ Has B lg logType) ∧
      (∃ q, Has B q (logPermOf (outLogOf (knownOf n ds) s d) lg)) ∧
      ∀ w, Plain w → (Runs B (replayLogOf ds s lg d) w ↔ Runs B (Form.some (objectOf n ds s d)) w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [logLaw, m])
  have hS : Contains B existsVersion := fun d m => Law.holds h d (by simp [logLaw, m])
  have hP := Law.holds h «baseVersion.Pair» (by simp [logLaw, baseVersion])
  have cl := hc.2.1
  have p := (((Law.proved hc h).app (has_nat hT cl (n := n))).app hds).app hs |>.app hd
  obtain ⟨lg, vlg, hlg, p⟩ := p.exists hc hS
  have ⟨perm, eqp⟩ := p.pair hc hS hP
  exact ⟨lg, ⟨vlg, hlg⟩, perm.2.1, fun w hw => eqp.eq hc hw⟩

end

-- Sessions
-- --------

-- Bytes.build(n, p): the module of the book with the bytes p, compiled with the fuel n
def buildOf (n : Nat) (p : List UInt8) : Term :=
  App Q2 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Form.nat n)) (bytes p)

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
private def compilerAt : Term := Lam Q1 (App Q2 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Var 1)) (Var 0))

theorem betas_nat : (Form.nat n).betas = Form.nat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Form.nat, ctor, List.foldr, Term.betas, ih]

-- the type of a law of sessions, once its def d is unfolded
local macro "session_type" d:term " at " h:ident : tactic =>
  `(tactic| simp [$d:term, compilerAt, Term.spine, Term.betas, Term.inst, Term.sub, Subst.one, Subst.up, Term.ren, Ren.up, betas_nat] at $h:ident)

-- a law of sessions says for each fuel n what the def d says of this compiler
private theorem session_law {l : Law} (hc : Book.Sound B) (hT : Contains B baseTypes) (h : l.missing B = [])
    (hl : l.law.2 = All Q2 (Ref "Nat") (App Q1 (Ref d.k) compilerAt)) (hd : d ∈ l.defs) :
    Proved B [Form.nat n] (App Q1 d.v compilerAt).betas.betas := by
  have p := Law.proved hc h
  rw [hl] at p
  exact (p.app (has_nat hT hc.2.1)).unfold hc (Law.holds h d hd)

private theorem proved_ground {T' : Term} (h : Proved B e T) (hT : sub (Env.sub e) T = T' := by rfl) : Proved B [] T' :=
  ⟨nofun, by simpa [env_nil, hT] using h.2.1, by simpa [env_nil, hT] using h.2.2⟩

private theorem proved_push {T : Term} (h : Proved B [] (sub (Env.sub e) T)) (he : ∀ a ∈ e, Term.Closed a ∧ Term.Live B a) :
    Proved B e T :=
  ⟨he, by simpa [env_nil] using h.2.1, by simpa [env_nil] using h.2.2⟩

private theorem proved_push2 {T : Term} (h : Proved B [] (sub (Env.sub [a, b]) T)) (ha : Plain a) (hb : Plain b) :
    Proved B [a, b] T :=
  proved_push h (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact ⟨ha.closed, ha.live⟩; exact ⟨hb.closed, hb.live⟩)

private theorem proved_push3 {T : Term} (h : Proved B [] (sub (Env.sub [a, b, c]) T)) (ha : Plain a) (hb : Plain b) (hc : Plain c) :
    Proved B [a, b, c] T :=
  proved_push h (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl; exact ⟨ha.closed, ha.live⟩; exact ⟨hb.closed, hb.live⟩; exact ⟨hc.closed, hc.live⟩)

private theorem module_no_wrong_trace_at (hc : Book.Sound B) (hB : Trusted B) (hS : Contains B sessionVersion)
    (hp : Proved B [bytes p, bytes w, Form.nat f]
      (App Q1 (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Var 2)) (Var 1)) (Var 0)))
    (hr : Runs B (sessionRun f w i rs e) (outcomeOf tr)) :
    ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have p0 := hp.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace.at» (by simp [sessionVersion]))
  session_type «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace.at» at p0
  have p1 := (((p0.app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app
    (has_engine hB cl (e := e))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))
  have p2 := p1.app (pars_eq (hr.pars cl) ((outcome_run hS).pars cl))
  obtain ⟨_, vs, hs, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨ns, rfl⟩ := canon_nats wt hT cl vs hs.typed
  exact ⟨ns, q.gives hc (plain_some plain_trace)⟩

private theorem module_no_other_failure (hc : Book.Sound B) (hB : Trusted B) (hS : Contains B sessionVersion)
    (hp : Proved B [bytes p, bytes w]
      (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoOtherFailure") (Var 1)) (Var 0)))
    (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [outcomeOf tr, sessionOutOfMemory, sessionOutOfStack, sessionRefused],
      Runs B (sessionRun f w i rs ⟨m, gs, a, cs, x⟩) r := by
  have hT := hB.types
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have p0 := hp.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.NoOtherFailure» (by simp [sessionVersion]))
  session_type «sessionVersion.Session_2f_spec_3a_Module.NoOtherFailure» at p0
  have p1 := ((((p0.app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app
    (has_nats hT cl (ns := ns))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (has_bits hT cl (v := m.toNat))
  have p2 := p1.app (runs_eq hc hg (.refl (plain_some plain_trace).value))
  obtain ⟨_, vf, hf, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
  refine ⟨f, fun gs a cs x => ?_⟩
  have q1 := (((q.app (has_bools hT cl (gs := gs))).app (has_bool hT cl (a := a))).app (has_nats hT cl (ns := cs))).app (has_bools hT cl (gs := x))
  rcases q1.either hc hB.ors with r | r
  · exact ⟨_, by simp, (r.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS)⟩
  rcases r.either hc hB.ors with r | r
  · exact ⟨sessionOutOfMemory, by simp, r.gives hc plain_end⟩
  rcases r.either hc hB.ors with r | r
  · exact ⟨sessionOutOfStack, by simp, r.gives hc plain_end⟩
  · exact ⟨sessionRefused, by simp, r.gives hc plain_end⟩

private theorem module_enough_memory (hc : Book.Sound B) (hB : Trusted B) (hS : Contains B sessionVersion)
    (hp : Proved B [bytes p, bytes w]
      (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.EnoughMemory") (Var 1)) (Var 0)))
    (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)))
    (hm : Runs B (sessionFits p i rs ns m) (Form.bool true)) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x,
      Runs B (sessionRun f w i rs ⟨m, [], true, cs, x⟩) (outcomeOf tr) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have p0 := hp.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.EnoughMemory» (by simp [sessionVersion]))
  session_type «sessionVersion.Session_2f_spec_3a_Module.EnoughMemory» at p0
  have p1 := ((((p0.app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app
    (has_nats hT cl (ns := ns))).app (plain_trace.has (typed_trace hT cl hS (tr := tr)))).app (has_bits hT cl (v := m.toNat))
  have p2 := (p1.app (runs_eq hc hg (.refl (plain_some plain_trace).value))).app
    (runs_eq hc hm (.refl (plain_bool (a := true)).value))
  obtain ⟨_, vf, hf, q⟩ := (p2.sigma hc hB.exists_).2
  obtain ⟨f, rfl⟩ := canon_nat wt hT cl vf hf.typed
  refine ⟨f, fun cs hd x => ?_⟩
  have hh := hB.holdsRun hd
  rw [holds_form] at hh
  have q1 := ((q.app (has_nats hT cl (ns := cs))).app (runs_eq hc hh (.refl (plain_bool (a := true)).value))).app (has_bools hT cl (gs := x))
  exact (q1.eq hc plain_outcome (hX := rfl) (hZ := rfl)).2 (outcome_run hS)

private theorem module_in_subset_at (hc : Book.Sound B) (hB : Trusted B) (hS : Contains B sessionVersion)
    (hp : Proved B [bytes w, Form.nat f]
      (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.InSubset.at") (Var 1)) (Var 0))) :
    ¬ Runs B (sessionRun f w i rs e) sessionUnsupported := by
  intro hr
  have hT := hB.types
  have cl := hc.2.1
  have p0 := hp.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.InSubset.at» (by simp [sessionVersion]))
  session_type «sessionVersion.Session_2f_spec_3a_Module.InSubset.at» at p0
  have p1 := ((p0.app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := rs))).app (has_engine hB cl (e := e))
  have hE : Book.get B "Empty" = some «trustedVersion.Empty» := by
    simpa [Rename.defn, Rename.term, «trustedVersion.Empty»] using hB.get (d := «trustedVersion.Empty») (by simp [trustedVersion])
  exact (p1.app (pars_eq (hr.pars cl) .refl)).empty hc hE

-- all four session laws (README 2.5) for one compiled module w of a book with bytes p
def ModuleRight (B : Book) (w p : List UInt8) : Prop :=
  (∀ f i rs e tr, Runs B (sessionRun f w i rs e) (outcomeOf tr) →
    ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) ∧
  (∀ i rs ns tr m, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    ∃ f, ∀ gs a cs x, ∃ r ∈ [outcomeOf tr, sessionOutOfMemory, sessionOutOfStack, sessionRefused],
      Runs B (sessionRun f w i rs ⟨m, gs, a, cs, x⟩) r) ∧
  (∀ i rs ns tr m, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) →
    Runs B (sessionFits p i rs ns m) (Form.bool true) →
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x,
      Runs B (sessionRun f w i rs ⟨m, [], true, cs, x⟩) (outcomeOf tr)) ∧
  (∀ f i rs e, ¬ Runs B (sessionRun f w i rs e) sessionUnsupported)

private theorem module_right_of_proved {c : Term} (hc : Book.Sound B) (hB : Trusted B)
    (hS : Contains B sessionVersion) (hE : Contains B existsVersion)
    (hP : Book.get B "Pair" = some «baseVersion.Pair»)
    (hp : Proved B [] (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.Right") c) (bytes p)))
    (hw : Runs B c (bytes w)) : ModuleRight B w p := by
  have hT := hB.types
  have cl := hc.2.1
  have hp' := hp.red hc (pars_map (fun t => App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.Right") t) (bytes p))
    (fun r => .app (.app par_refl r) par_refl) (hw.pars cl))
  have p0 : Proved B [bytes p, bytes w] (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.Right") (Var 1)) (Var 0)) :=
    proved_push2 hp' plain_bytes plain_bytes
  have p0 := p0.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.Right» (by simp [sessionVersion]))
  session_type «sessionVersion.Session_2f_spec_3a_Module.Right» at p0
  have ⟨p1, p234⟩ := p0.pair hc hE hP
  have ⟨p2, p34⟩ := p234.pair hc hE hP
  have ⟨p3, p4⟩ := p34.pair hc hE hP
  refine ⟨fun f i rs e tr hr => ?_, fun i rs ns tr m hg => ?_, fun i rs ns tr m hg hm => ?_, fun f i rs e => ?_⟩
  · have q1 := p1.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace» (by simp [sessionVersion]))
    session_type «sessionVersion.Session_2f_spec_3a_Module.NoWrongTrace» at q1
    have q2 : Proved B [bytes p, bytes w, Form.nat f]
        (App Q1 (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Var 2)) (Var 1)) (Var 0)) :=
      proved_push3 (proved_ground (q1.app (has_nat hT cl (n := f))) (by simp only [Term.sub, Env.sub])) plain_bytes plain_bytes plain_nat
    exact module_no_wrong_trace_at hc hB hS q2 hr
  · exact module_no_other_failure hc hB hS p2 hg
  · exact module_enough_memory hc hB hS p3 hg hm
  · have q4 := p4.unfold hc (hS «sessionVersion.Session_2f_spec_3a_Module.InSubset» (by simp [sessionVersion]))
    session_type «sessionVersion.Session_2f_spec_3a_Module.InSubset» at q4
    have q5 : Proved B [bytes w, Form.nat f]
        (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.InSubset.at") (Var 1)) (Var 0)) :=
      proved_push2 (proved_ground (q4.app (has_nat hT cl (n := f))) (by simp only [Term.sub, Env.sub])) plain_bytes plain_nat
    exact module_in_subset_at hc hB hS q5

-- no wrong trace: a trace that a session of the module w gives is one that the book gives
sound theorem no_wrong_trace (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : traceLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hr : Runs B (sessionRun f w i rs e) (outcomeOf tr)) :
    ∃ ns, Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)) := by
  have hT := hB.types
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [traceLaw, m])
  have cl := hc.2.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace») hc hT h rfl (by simp [traceLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.NoWrongTrace» at p0
  have p1 : Proved B [] (App Q1 (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Form.nat f)) (buildOf n p)) (bytes p)) :=
    proved_ground ((p0.app (has_nat hT cl (n := f))).app (has_bytes hT cl (p := p)))
      (by simp only [buildOf, Term.sub, Env.sub, plain_nat.sub, plain_bytes.sub])
  have p2 := p1.red hc (pars_map (fun t => App Q1 (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoWrongTrace.at") (Form.nat f)) t) (bytes p))
    (fun r => .app (.app (.app par_refl par_refl) r) par_refl) (hw.pars cl))
  exact module_no_wrong_trace_at hc hB hS (proved_push3 p2 plain_bytes plain_bytes plain_nat) hr

-- no other failure: when the book gives a trace, a session of the module w on an engine of m pages gives it, runs out
-- of memory or of call stack, or the engine refuses the module, in one fuel f for all of the engine's other choices
sound theorem no_other_failure_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : failureLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr))) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [outcomeOf tr, sessionOutOfMemory, sessionOutOfStack, sessionRefused],
      Runs B (sessionRun f w i rs ⟨m, gs, a, cs, x⟩) r := by
  have hT := hB.types
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [failureLaw, m])
  have cl := hc.2.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure») hc hT h rfl (by simp [failureLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.NoOtherFailure» at p0
  have p1 : Proved B [] (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoOtherFailure") (buildOf n p)) (bytes p)) :=
    proved_ground (p0.app (has_bytes hT cl (p := p)))
      (by simp only [buildOf, Term.sub, Env.sub, plain_nat.sub, plain_bytes.sub])
  have p2 := p1.red hc (pars_map (fun t => App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.NoOtherFailure") t) (bytes p))
    (fun r => .app (.app par_refl r) par_refl) (hw.pars cl))
  exact module_no_other_failure hc hB hS (proved_push2 p2 plain_bytes plain_bytes) hg

-- enough memory: with the memory that Session.need asks, on an engine that grants each grow within its pages, accepts
-- the module, and holds frames frames at each call, a session of the module w gives the trace that the book gives, in
-- one fuel f for all such answers cs to calls and all bits x
sound theorem enough_memory_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : memoryLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) (hg : Runs B (tracesOf p i rs ns) (Form.some (traceOf tr)))
    (hm : Runs B (sessionFits p i rs ns m) (Form.bool true)) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x,
      Runs B (sessionRun f w i rs ⟨m, [], true, cs, x⟩) (outcomeOf tr) := by
  have hT := hB.types
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [memoryLaw, m])
  have cl := hc.2.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory») hc hT h rfl (by simp [memoryLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.EnoughMemory» at p0
  have p1 : Proved B [] (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.EnoughMemory") (buildOf n p)) (bytes p)) :=
    proved_ground (p0.app (has_bytes hT cl (p := p)))
      (by simp only [buildOf, Term.sub, Env.sub, plain_nat.sub, plain_bytes.sub])
  have p2 := p1.red hc (pars_map (fun t => App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.EnoughMemory") t) (bytes p))
    (fun r => .app (.app par_refl r) par_refl) (hw.pars cl))
  exact module_enough_memory hc hB hS (proved_push2 p2 plain_bytes plain_bytes) hg hm

-- in subset: a session of the module w is never unsupported
sound theorem in_subset_in_sessions (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : subsetLaw.missing B = [])
    (hw : Runs B (buildOf n p) (bytes w)) : ¬ Runs B (sessionRun f w i rs e) sessionUnsupported := by
  have hT := hB.types
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [subsetLaw, m])
  have cl := hc.2.1
  have p0 := session_law (n := n) (d := «sessionVersion.Session_2f_spec_3a_Session.InSubset») hc hT h rfl (by simp [subsetLaw, sessionVersion])
  session_type «sessionVersion.Session_2f_spec_3a_Session.InSubset» at p0
  have p1 : Proved B [] (App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.InSubset.at") (Form.nat f)) (buildOf n p)) :=
    proved_ground ((p0.app (has_nat hT cl (n := f))).app (has_bytes hT cl (p := p)))
      (by simp only [buildOf, Term.sub, Env.sub, plain_nat.sub, plain_bytes.sub])
  have p2 := p1.red hc (pars_map (fun t => App Q1 (App Q1 (Ref "Session_2f_spec_3a_Module.InSubset.at") (Form.nat f)) t)
    (fun r => .app par_refl r) (hw.pars cl))
  exact module_in_subset_at hc hB hS (proved_push2 p2 plain_bytes plain_nat)

-- the module w that our compiler, run by the interpreter, writes for the bytes p is Bytes.build(n, p), where n is
-- Compiler.fuel(): so the theorems on sessions hold for w
sound theorem compiles_build (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : compileLaw.missing B = [])
    (hw : interp B fuel p = some (w, k)) : ∃ n, Runs B (buildOf n p) (bytes w) := by
  have hT := hB.types
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have h1 := Law.holds h «compileVersion.Compiler_2f_Wasm_2f_impl_3a_Compiler.compile» (by simp [compileLaw, compileVersion])
  -- the fuel is a number
  have ⟨_, hg, hN⟩ := Law.get h
  obtain ⟨v, vv, hv, -, pv⟩ := (hN ▸ Has.ref hg).value hc
  obtain ⟨n, rfl⟩ := canon_nat wt hT cl vv hv.typed
  -- Compiler.compile(p) steps to Bytes.build(Compiler.fuel(), p)
  have r := hB.compiles hw
  rw [compileOf, impl_compile] at r
  have e : Eval B (App Q2 (Ref "Compiler_2f_Wasm_2f_impl_3a_Compiler.compile") (bytes p))
      (App Q2 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") (Ref "Compiler_2f_Wasm_2f_impl_3a_Compiler.fuel")) (bytes p)) :=
    Eval.walk (xs := [(Q2, bytes p)]) h1 (.cons (fun _ => plain_bytes.value) .nil)
      (by simp [«compileVersion.Compiler_2f_Wasm_2f_impl_3a_Compiler.compile», walk, bindsAt, Quan.live, takes, Term.sub, Env.sub, Term.spine, unspine, Gives.dbytes])
  have hp : Has B (App Q2 (Ref "Compiler_2f_Wasm_2f_impl_3a_Compiler.compile") (bytes p)) _ :=
    ⟨fun s => by simp only [Term.sub, plain_bytes.sub], live_app.2 ⟨(Has.ref h1).live, fun _ => plain_bytes.live⟩, .app (Has.ref h1).typed (typed_bytes hT cl)⟩
  have hb := (steps_has hc (.step e .refl) hp).1
  have l := hb.live
  simp only [live_app] at l
  refine ⟨n, hb.pars_runs hc (u := buildOf n p) ?_ ?_ plain_bytes (Runs.of_steps (.step e .refl) r)⟩
  · exact pars_map (fun x => App Q2 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Bytes.build") x) (bytes p)) (fun h => .app (.app par_refl h) par_refl) pv
  · simp only [buildOf, live_app]
    exact ⟨⟨l.1.1, fun _ => plain_nat.live⟩, l.2⟩

end

-- Origins
-- -------

-- Obj.of(Runtime.funs()): the functions of the runtime
def runtimeFunctions : Term :=
  App Q1 (Ref "Compiler_2f_Wasm_2f_Object_2f_impl_3a_Obj.of") (Ref "Compiler_2f_Runtime_2f_impl_3a_Runtime.funs")

-- Module.functions(Book.build(rt, n, ds)): the functions of the module of the book ds, read back from its
-- bytes, each with the origin that its name says
def functionsOf (n : Nat) (ds : Term) : Term :=
  App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Module.functions")
    (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Book.build") runtimeFunctions) (Form.nat n)) ds)

-- Tried.made(c, n, ds): what the compiler makes the functions of ds of, when it links c: the book, the book
-- without the optimizer, or no book
def madeOf (c : Term) (n : Nat) (ds : Term) : Term :=
  App Q1 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried.made") c) (Form.nat n)) ds

-- Made.own(m, rt): the compiler's own functions
def compilersOwn (m : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Made.own") m) runtimeFunctions

-- Part{Home.rt{}, Made.own(m, rt)}: their home
def compilersHome (m : Term) : Term :=
  ctor "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part" [ctor "Compiler_2f_Native_2f_impl_3a_Home.rt" [], compilersOwn m]

-- Parts.linked(Made.own(m, rt), ps): the program of the homes ps
def linkedOf (m ps : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.linked") (compilersOwn m)) ps

-- Parts.are_made(ps, m, Defs.of(ds)): each home of ps has the functions that the compiler makes of its def in ds
def areMade (ps m ds : Term) : Term :=
  App Q0 (App Q0 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Parts.are__made") ps) m)
    (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") ds)

-- Parts.are_new(ps, [own]): each home of ps is there once, and is not the compiler's own
def areNew (ps m : Term) : Term :=
  App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Parts.are__new") ps) (list [compilersHome m])

-- Slots.are_of(Linked.slots(l), Con{own, ps}): each function of the program is one of its home's
def areOf (ps m : Term) : Term :=
  App Q0 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Slots.are__of")
    (App Q1 (Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Linked.slots") (linkedOf m ps))) (ctor "Con" [compilersHome m, ps])

-- Linked.functions(l, own, ps): the functions of the program, each with its home, and its code with the numbers
-- of the functions that it names
def originsOf (ps m : Term) : Term :=
  App Q2 (App Q2 (App Q2 (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Linked.functions") (linkedOf m ps)) (compilersOwn m)) ps

section
variable {B : Book}

-- every function has the right origin: for a book ds, there is a choice c of what the compiler links, and there are
-- homes ps, each once, each with the functions that the compiler makes of its def in ds, such that the functions read
-- back from the bytes of the module, with the origins that their names say, are those of the program of ps
sound theorem every_function_has_the_right_origin (hc : Book.check B = .ok ())
    (h : originLaw.missing B = [])
    (hds : Has B ds bookOf) :
    ∃ c ps, (Value B c ∧ Has B c (Ref "Compiler_2f_Wasm_2f_Build_2f_spec_3a_Tried")) ∧
      (Value B ps ∧ Has B ps (listOf (Ref "Compiler_2f_Wasm_2f_Link_2f_numbers_3a_Part"))) ∧
      (∃ q, Has B q (areMade ps (madeOf c n ds) ds)) ∧
      Runs B (areNew ps (madeOf c n ds)) (Form.bool true) ∧
      (∃ q, Has B q (areOf ps (madeOf c n ds))) ∧
      ∀ w, Plain w → (Runs B (functionsOf n ds) w ↔ Runs B (Form.some (originsOf ps (madeOf c n ds))) w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [originLaw, m])
  have hS : Contains B existsVersion := fun d m => Law.holds h d (by simp [originLaw, m])
  have hP := Law.holds h «baseVersion.Pair» (by simp [originLaw, baseVersion])
  have p := ((Law.proved hc h).app (has_nat hT hc.2.1 (n := n))).app hds
  obtain ⟨c, vc, hc', p⟩ := p.exists hc hS
  obtain ⟨ps, vps, hps, p⟩ := p.exists hc hS
  have ⟨made, p⟩ := p.pair hc hS hP
  have ⟨new, p⟩ := p.pair hc hS hP
  have ⟨of, p⟩ := p.pair hc hS hP
  exact ⟨c, ps, ⟨vc, hc'⟩, ⟨vps, hps⟩, made.2.1, new.gives hc plain_bool, of.2.1, fun w hw => p.eq hc hw⟩

end

-- The compile server
-- ------------------
--
-- A host sends requests to a new server, one after the other, and gets a reply for each: all of
-- them are lists of bytes. n is the fuel of the server's optimizer.

-- List.append(&2, Bytes(), before, Con{Compile(), after}): the requests before, then the letter C, which
-- asks for a compile, then the requests after
def compileThen (before after : List (List UInt8)) : Term :=
  App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.append") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.texts before))
    (ctor "Con" [Ref "Session_2f_Server_2f_spec_3a_Compile", Form.texts after])

-- Server.replies(t, o, n, qs): the replies to the requests qs, of which the server takes at most t
def repliesOf (t n qs : Term) : Term :=
  App Q1 (App Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Server.replies") t) own) n) qs

-- Server.serves(t, o, n, qs): the replies to all of the requests qs, of a server that takes t more
def servesOf (t n qs : Term) : Term :=
  App Q2 (App Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Server.serves") t) own) n) qs

-- Requests.book(qs, Nil{}): the book that the requests qs make
def bookAfter (qs : List (List UInt8)) : Term :=
  App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.book") (Form.texts qs)) (list [])

-- Requests.whole(before, m): the requests before, then C, then N, which asks for the next part, m times
def wholeOf (before : List (List UInt8)) (m : Nat) : Term :=
  App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.whole") (Form.texts before)) (Form.nat m)

-- Requests.log(before, quiet, value, k): the requests before, then C, then quiet, then the one that asks for the log
-- of the def k, for its value or for its calls
def logAfter (before quiet : List (List UInt8)) (value : Bool) (k : List UInt8) : Term :=
  App Q1 (App Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.log") (Form.texts before)) (Form.texts quiet))
    (Form.bool value)) (bytes k)

-- Replies.last(rs)
def lastOf (rs : Term) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.last") rs

-- Side.of(value): the value of a def, or its calls
def sideOf (value : Bool) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Side.of") (Form.bool value)

-- Used(rt, n, ds): what a compile of the book ds knows: with the fuel n, or 0 when its program would be too large
def usedOf (n ds : Term) : Term :=
  App Q2 (App Q2 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Used") runtimeOf) n) ds

-- Trie.get(Def, k, Defs.of(ds)): the def with the name k in the book ds
def defOf (k : List UInt8) (ds : Term) : Term :=
  App Q1 (App Q2 (App Q0 (Ref "Compiler_2f_Names_2f_impl_3a_Trie.get") (Ref "Book_2f_impl_3a_Def")) (bytes k))
    (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Defs.of") ds)

-- Reply.put(Reply.log{Out.log(Known.out(kn, s, d))}): the bytes of the log of the side s of the def d
def tellOf (kn s d : Term) : Term :=
  App Q1 (Ref "Session_2f_Server_2f_impl_3a_Reply.put") (ctor "Session_2f_Server_2f_impl_3a_Reply.log"
    [App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Out.log")
      (App Q2 (App Q1 (App Q1 (Ref "Compiler_2f_Wasm_2f_Build_2f_impl_3a_Known.out") kn) s) d)])

-- Reply.put(Reply.log{lg}): the bytes of the reply carrying log lg
def tellLogOf (lg : Term) : Term :=
  App Q1 (Ref "Session_2f_Server_2f_impl_3a_Reply.put") (ctor "Session_2f_Server_2f_impl_3a_Reply.log" [lg])

-- Reply.put(Reply.unknown{}): the bytes of the reply that nothing is known
def unknownOf : Term :=
  App Q1 (Ref "Session_2f_Server_2f_impl_3a_Reply.put") (ctor "Session_2f_Server_2f_impl_3a_Reply.unknown" [])

-- Program.has(Home.def{s, k}, rt, kn, ds): whether the program of the book ds has functions of the side s of the def k
def hasOf (s : Term) (k : List UInt8) (kn ds : Term) : Term :=
  App Q2 (App Q2 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Program.has")
    (ctor "Compiler_2f_Native_2f_impl_3a_Home.def" [s, bytes k])) runtimeOf) kn) ds

section
variable {B : Book}

-- requests, with the type that Session/Server/spec.bend gives them
theorem has_requests (hT : Contains B baseTypes) (cl : Book.Closed B) (hS : Contains B serverVersion) :
    Has B (Form.texts qs) (listOf (Ref "Session_2f_Server_2f_spec_3a_Bytes")) := by
  have hb := hS «serverVersion.Session_2f_Server_2f_spec_3a_Bytes» (by simp [serverVersion])
  exact (has_texts hT cl).at ⟨_, .refl, .step (.app par_refl (.delta hb (cl _ _ hb))) .refl⟩

private theorem bytes_conv (cl : Book.Closed B) (hS : Contains B serverVersion) :
    Conv B (Ref "Session_2f_Server_2f_spec_3a_Bytes") listBytes := by
  have hb := hS «serverVersion.Session_2f_Server_2f_spec_3a_Bytes» (by simp [serverVersion])
  exact ⟨_, .step (.delta hb (cl _ _ hb)) .refl, .refl⟩

-- the sides of an equation of bytes run to the same bytes
theorem same_bytes (hc : Book.Sound B) (hT : Contains B baseTypes) (hS : Contains B serverVersion)
    (h : Proved B e (Eql x z (Ref "Session_2f_Server_2f_spec_3a_Bytes")))
    (hX : sub (Env.sub e) x = X := by rfl) (hZ : sub (Env.sub e) z = Z := by rfl)
    (hx : x.first = true := by rfl) (hz : z.first = true := by rfl) :
    Has B X (Ref "Session_2f_Server_2f_spec_3a_Bytes") ∧ ∃ w : List UInt8, Runs B X (bytes w) ∧ Runs B Z (bytes w) := by
  have ⟨wt, lv⟩ := hc
  have hX' := h.first hX hx
  obtain ⟨v, vv, hv, r, -⟩ := hX'.value hc
  obtain ⟨w, rfl⟩ := canon_bytes wt hT lv.1 vv (hv.at (bytes_conv lv.1 hS)).typed
  exact ⟨hX', w, r, (h.eq hc plain_bytes hX hZ hx hz).1 r⟩

-- the law, for any terms t and n that are Nats
theorem client_law {t n : Term} (hc : Book.Sound B) (h : clientLaw.missing B = []) (ht : Has B t (Ref "Nat")) (hn : Has B n (Ref "Nat"))
    (once : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Form.texts after)) (Form.bool false))
    (done : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (repliesOf t n (compileThen before after))) (Form.bool true))
    (small : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (repliesOf t n (compileThen before after))) (Form.bool true)) :
    let X := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Client.module") (repliesOf t n (compileThen before after))
    Has B X (Ref "Session_2f_Server_2f_spec_3a_Bytes") ∧ ∃ w : List UInt8, Runs B X (bytes w) ∧ Runs B (freshOf n (bookAfter before)) (bytes w) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [clientLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [clientLaw, m])
  have hS : Contains B serverVersion := fun d m => Law.holds h d (by simp [clientLaw, m])
  have cl := hc.2.1
  have p := ((((Law.proved hc h).app (own_has cl hI)).app hn).app ht).app (has_requests hT cl hS (qs := before)) |>.app
    (has_requests hT cl hS (qs := after))
  exact same_bytes hc hT hS (((p.app (pars_eq once .refl)).app (pars_eq done .refl)).app (pars_eq small .refl))

-- a client has the fresh module: a host that has sent the requests before, then C, and then any requests after of which
-- none is a C, puts the bytes w together from the replies, once the last one of these is the last part of a module and
-- each one has fewer than 2^32 bytes. A compile from nothing of the book that before makes gives the same w
sound theorem a_client_has_the_fresh_module {t n : Nat} (hc : Book.check B = .ok ()) (h : clientLaw.missing B = [])
    (once : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Form.texts after)) (Form.bool false))
    (done : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (Form.bool true))
    (small : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (Form.bool true)) :
    ∃ w : List UInt8, Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Client.module") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (bytes w) ∧
      Runs B (freshOf (Form.nat n) (bookAfter before)) (bytes w) :=
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [clientLaw, m])
  have cl := hc.2.1
  (client_law hc h (has_nat hT cl) (has_nat hT cl) (once.pars cl) (done.pars cl) (small.pars cl)).2

-- the law, for any terms t and n that are Nats
theorem part_law {t n : Term} (hc : Book.Sound B) (h : partLaw.missing B = []) (ht : Has B t (Ref "Nat")) (hn : Has B n (Ref "Nat"))
    (on : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Form.texts before)) (Form.bool false)) :
    ∃ m, Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (servesOf t n (wholeOf before m))) (Form.bool true) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [partLaw, m])
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [partLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [partLaw, m])
  have hS : Contains B serverVersion := fun d m => Law.holds h d (by simp [partLaw, m])
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have p := ((((Law.proved hc h).app (own_has cl hI)).app hn).app ht).app
    (has_requests hT cl hS (qs := before)) |>.app (pars_eq on .refl)
  obtain ⟨w, vw, hw, q⟩ := p.exists hc hE
  obtain ⟨m, rfl⟩ := canon_nat wt hT cl vw hw.typed
  exact ⟨m, q.gives hc plain_bool⟩

-- a module has a last part: a host that has sent the requests before, of which none is a halt, and then C, gets the last
-- part of a module as the last reply when it asks for the next part m times, for some m
sound theorem a_module_has_a_last_part {t n : Nat} (hc : Book.check B = .ok ()) (h : partLaw.missing B = [])
    (on : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Form.texts before)) (Form.bool false)) :
    ∃ m, Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (servesOf (Form.nat t) (Form.nat n) (wholeOf before m))) (Form.bool true) :=
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [partLaw, m])
  have cl := hc.2.1
  part_law hc h (has_nat hT cl) (has_nat hT cl) (on.pars cl)

-- the law, for any terms t and n that are Nats
theorem tells_law {t n : Term} {value : Bool} (hc : Book.Sound B) (h : tellsLaw.missing B = []) (ht : Has B t (Ref "Nat")) (hn : Has B n (Ref "Nat"))
    (on : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Form.texts before)) (Form.bool false))
    (only : Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.are__quiet") (Form.texts quiet)) (Form.bool true)) :
    let X := lastOf (servesOf t n (logAfter before quiet value k))
    Has B X (Ref "Session_2f_Server_2f_spec_3a_Bytes") ∧
    ((∃ (d lg : Term) (w : List UInt8), Runs B (defOf k (bookAfter before)) (Form.some d) ∧
      (Value B lg ∧ Has B lg logType) ∧
      (∃ q, Has B q (logPermOf (outLogOf (usedOf n (bookAfter before)) (sideOf value) d) lg)) ∧
      (∀ v, Plain v → (Runs B (replayLogOf (bookAfter before) (sideOf value) lg d) v ↔
        Runs B (Form.some (outObjOf (usedOf n (bookAfter before)) (sideOf value) d)) v)) ∧
      Runs B X (bytes w) ∧ Runs B (tellLogOf lg) (bytes w)) ∨
    ∃ w : List UInt8, Runs B X (bytes w) ∧ Runs B unknownOf (bytes w) ∧
      Runs B (hasOf (sideOf value) k (usedOf n (bookAfter before)) (bookAfter before)) (Form.bool false)) := by
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have hO : Contains B orVersion := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have hS : Contains B serverVersion := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have ⟨wt, lv⟩ := hc
  have cl := lv.1
  have p := ((((Law.proved hc h).app (own_has cl hI)).app hn).app ht).app
    (has_requests hT cl hS (qs := before)) |>.app (pars_eq on .refl)
  have p := (((p.app (has_requests hT cl hS (qs := quiet))).app (pars_eq only .refl)).app
    (has_bool hT cl (a := value))).app (has_bytes hT cl (p := k))
  have p := p.unfold hc (hS «serverVersion.Session_2f_Server_2f_spec_3a_Tells» (by simp [serverVersion]))
  simp [«serverVersion.Session_2f_Server_2f_spec_3a_Tells», Term.spine, Term.betas, Term.inst, Term.sub, Subst.one, Subst.up,
    Term.ren, Ren.up, betas_nat] at p
  rcases p.either hc hO with p | p
  · obtain ⟨-, d0, -, hd0, f⟩ := p.sigma_at hc hE
    -- the def that the book gives converts to the one of the proof
    have q0 := f d0 hd0 crefl
    obtain ⟨tE, e0, -, he0, -⟩ := q0.sigma hc hE
    have e1 : Proved B _ (Eql _ _ _) := ⟨q0.1, ⟨e0, he0⟩, tE⟩
    obtain ⟨v, vv, hv, r, pv⟩ := (e1.first (X := defOf k (bookAfter before))).value hc
    obtain ⟨d, rfl, -, td, c⟩ := canon_some wt hT cl (fun _ => rfl) vv hv.typed (conv_trans (csym ⟨_, pv, .refl⟩) (e1.conv hc))
    have ⟨⟨cd, ld⟩, _⟩ := tup_inv (tup_inv ⟨hv.closed, hv.live⟩).2
    have hd : Has B d (Ref "Book_2f_impl_3a_Def") := ⟨cd, ld, td⟩
    obtain ⟨-, _, -, -, q1⟩ := (f d hd (csym c)).sigma hc hE
    obtain ⟨-, lg, vlg, hlg, f2⟩ := q1.sigma_at hc hE
    obtain ⟨-, qp, -, hqp, q2⟩ := (f2 lg hlg crefl).sigma hc hE
    have hts : ∀ s, sub s t = t := ht.closed
    have hns : ∀ s, sub s n = n := hn.closed
    have hds : ∀ s, sub s d = d := hd.closed
    have hlgs : ∀ s, sub s lg = lg := hlg.closed
    have hperm : Has B qp (logPermOf (outLogOf (usedOf n (bookAfter before)) (sideOf value) d) lg) := by
      simpa only [logPermOf, outLogOf, usedOf, bookAfter, sideOf, runtimeOf, own, Term.sub, Env.sub, ctor, list, List.foldr,
        plain_texts.sub, plain_bool.sub, plain_bytes.sub, hts, hns, hds, hlgs] using hqp
    have q2_env := q2.1
    obtain ⟨tR, er, -, her, q3⟩ := q2.sigma hc hE
    have eqr : Proved B _ (Eql _ _ _) := ⟨q2_env, ⟨er, her⟩, tR⟩
    have hreplay : ∀ v, Plain v → (Runs B (replayLogOf (bookAfter before) (sideOf value) lg d) v ↔
        Runs B (Form.some (outObjOf (usedOf n (bookAfter before)) (sideOf value) d)) v) := by
      intro v hv
      exact eqr.eq hc hv
        (hX := by simp only [replayLogOf, knownOf, bookAfter, sideOf, Term.sub, Env.sub, ctor, list, List.foldr,
          Form.nat, plain_texts.sub, plain_bool.sub, plain_bytes.sub, hts, hns, hds, hlgs])
        (hZ := by simp only [Form.some, outObjOf, usedOf, bookAfter, sideOf, runtimeOf, own, Term.sub, Env.sub, ctor,
          list, List.foldr, plain_texts.sub, plain_bool.sub, plain_bytes.sub, hts, hns, hds, hlgs])
    obtain ⟨hX, w, r1, r2⟩ := same_bytes hc hT hS q3 (X := lastOf (servesOf t n (logAfter before quiet value k)))
      (Z := tellLogOf lg)
    exact ⟨hX, .inl ⟨d, lg, w, r, ⟨vlg, hlg⟩, ⟨qp, hperm⟩, hreplay, r1, r2⟩⟩
  · have p1 := p.1
    obtain ⟨tE, e0, -, he0, q⟩ := p.sigma hc hE
    have e1 : Proved B _ (Eql _ _ _) := ⟨p1, ⟨e0, he0⟩, tE⟩
    obtain ⟨hX, w, r1, r2⟩ := same_bytes hc hT hS e1 (X := lastOf (servesOf t n (logAfter before quiet value k))) (Z := unknownOf)
    exact ⟨hX, .inr ⟨w, r1, r2, q.gives hc plain_bool⟩⟩

-- the server tells the log: a host that has sent the requests before, of which none is a halt, then C, then requests quiet
-- that only ask for parts and logs, and then asks for the log of a side of the def k, gets bytes w as the last reply. Either
-- the book that before makes has a def d with the name k, and w is a permutation of the log of that side of d in a compile
-- of this book that replays with no fuel on the source of d to the object that the compile made; or w says that nothing is
-- known, and the program of the book has no functions of that side of k
sound theorem the_server_tells_the_log {t n : Nat} {value : Bool} (hc : Book.check B = .ok ()) (h : tellsLaw.missing B = [])
    (on : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Form.texts before)) (Form.bool false))
    (only : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.are__quiet") (Form.texts quiet)) (Form.bool true)) :
    (∃ (d lg : Term) (w : List UInt8), Runs B (defOf k (bookAfter before)) (Form.some d) ∧
      (Value B lg ∧ Has B lg logType) ∧
      (∃ q, Has B q (logPermOf (outLogOf (usedOf (Form.nat n) (bookAfter before)) (sideOf value) d) lg)) ∧
      (∀ v, Plain v → (Runs B (replayLogOf (bookAfter before) (sideOf value) lg d) v ↔
        Runs B (Form.some (outObjOf (usedOf (Form.nat n) (bookAfter before)) (sideOf value) d)) v)) ∧
      Runs B (lastOf (servesOf (Form.nat t) (Form.nat n) (logAfter before quiet value k))) (bytes w) ∧
      Runs B (tellLogOf lg) (bytes w)) ∨
    ∃ w : List UInt8, Runs B (lastOf (servesOf (Form.nat t) (Form.nat n) (logAfter before quiet value k))) (bytes w) ∧ Runs B unknownOf (bytes w) ∧
      Runs B (hasOf (sideOf value) k (usedOf (Form.nat n) (bookAfter before)) (bookAfter before)) (Form.bool false) :=
  have hT : Contains B baseTypes := fun d m => Law.holds h d (by simp [tellsLaw, m])
  have cl := hc.2.1
  (tells_law hc h (has_nat hT cl) (has_nat hT cl) (on.pars cl) (only.pars cl)).2

-- Behavioral incremental and server laws
-- --------------------------------------

-- Book.read(p) and Bytes.are_few(p, 0)
def readBookOf (p : List UInt8) : Term := App Q1 (Ref "Book_2f_impl_3a_Book.read") (bytes p)
def fewBytesOf (p : List UInt8) : Term := App Q1 (App Q1 (Ref "Compiler_2f_Build_2f_impl_3a_Bytes.are__few") (bytes p)) (Ref "U32.lit0")
def sameBookOf (ds es : Term) : Term := App Q2 (App Q2 (Ref "Incremental_2f_Engine_2f_spec_3a_Books.same") ds) es

private theorem book_conv (cl : Book.Closed B) (hS : Contains B serverVersion) :
    Conv B (Ref "Session_2f_Server_2f_spec_3a_Book") bookOf := by
  have hb := hS «serverVersion.Session_2f_Server_2f_spec_3a_Book» (by simp [serverVersion])
  exact ⟨_, .step (.delta hb (cl _ _ hb)) .refl, .refl⟩

-- incremental is right: the module produced by the incremental engine satisfies all four session laws (README 2.5)
-- for any small book bytes p whose book ds has the same defs as the final one, in whatever order
sound theorem incremental_is_right (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : incrementalRightLaw.missing B = [])
    (hx : Has B xs (listOf (Ref "Incremental_2f_Engine_2f_spec_3a_Step"))) (hd : Has B ds bookOf)
    (hread : Runs B (readBookOf p) (Form.some ds))
    (hfew : Runs B (fewBytesOf p) (Form.bool true))
    (hs : Has B s (sameOf xs ds))
    (hw : Runs B (incrementalOf n xs) (bytes w)) : ModuleRight B w p := by
  have hT := hB.types
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [incrementalRightLaw, m])
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [incrementalRightLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [incrementalRightLaw, m])
  have hP := Law.holds h «baseVersion.Pair» (by simp [incrementalRightLaw, baseVersion])
  have cl := hc.2.1
  have hxs : ∀ s, sub s xs = xs := hx.closed
  have p0 := (((((Law.proved hc h).app (own_has cl hI)).app (has_nat hT cl (n := n))).app hx).app
    (has_bytes hT cl (p := p))).app hd
  have p1 := ((p0.app (pars_eq (hread.pars cl) .refl)).app (pars_eq (hfew.pars cl) .refl)).app hs
  exact module_right_of_proved hc hB hS hE hP
    (proved_ground p1 (by simp only [incrementalOf, runtimeOf, own, ctor, list, List.foldr, Term.sub, Env.sub, plain_nat.sub, plain_bytes.sub, hxs])) hw

-- a client has a right module: the module assembled by a compile-server client satisfies all four session laws
-- (README 2.5) for any small book bytes p whose book ds has the same defs as the book at C, in whatever order
sound theorem a_client_has_a_right_module {t n : Nat} (hc : Book.check B = .ok ()) (hB : Trusted B)
    (h : clientRightLaw.missing B = [])
    (hd : Has B ds bookOf)
    (once : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Form.texts after)) (Form.bool false))
    (done : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (Form.bool true))
    (small : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (Form.bool true))
    (hread : Runs B (readBookOf p) (Form.some ds))
    (hfew : Runs B (fewBytesOf p) (Form.bool true))
    (hs : Has B s (sameBookOf ds (bookAfter before)))
    (hw : Runs B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Client.module") (repliesOf (Form.nat t) (Form.nat n) (compileThen before after))) (bytes w)) :
    ModuleRight B w p := by
  have hT := hB.types
  have hE : Contains B existsVersion := fun d m => Law.holds h d (by simp [clientRightLaw, m])
  have hS : Contains B sessionVersion := fun d m => Law.holds h d (by simp [clientRightLaw, m])
  have hI : Contains B incrementalVersion := fun d m => Law.holds h d (by simp [clientRightLaw, m])
  have hV : Contains B serverVersion := fun d m => Law.holds h d (by simp [clientRightLaw, m])
  have hP := Law.holds h «baseVersion.Pair» (by simp [clientRightLaw, baseVersion])
  have cl := hc.2.1
  have p0 := ((((((Law.proved hc h).app (own_has cl hI)).app (has_nat hT cl (n := n))).app
    (has_nat hT cl (n := t))).app (has_requests hT cl hV (qs := before))).app
    (has_requests hT cl hV (qs := after))).app ((has_bytes hT cl (p := p)).at (csym (bytes_conv cl hV))) |>.app
    (hd.at (csym (book_conv cl hV)))
  have p1 := (((((p0.app (pars_eq (once.pars cl) .refl)).app (pars_eq (done.pars cl) .refl)).app
    (pars_eq (small.pars cl) .refl)).app (pars_eq (hread.pars cl) .refl)).app (pars_eq (hfew.pars cl) .refl)).app hs
  exact module_right_of_proved hc hB hS hE hP
    (proved_ground p1 (by simp only [repliesOf, compileThen, own, ctor, List.foldr, Term.sub, Env.sub, plain_nat.sub, plain_texts.sub, plain_bytes.sub])) hw

end
