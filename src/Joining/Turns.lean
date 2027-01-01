import Joining.Promises

-- Turns
-- =====
--
-- Session.gives (src/Session/impl.bend), which the laws of sessions are about, is a Bend function
-- of the bytes of a book. On the bytes that the Lean writer writes for a book bk, it gives a trace
-- only when bk's own run, turn by turn, gives this trace (trace_in): each turn runs, by the steps
-- of the kernel's Eval, to its output or to Do{r, k}, the request r, and the next one is k on the
-- answer. The names are those of our code's own books (Impl.lean) up to code_of, which gives such
-- a book for main.bend's.

open Quan Term

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 20000

-- The names
-- ---------

-- the names of our code's other files that Session/impl.bend uses, and what they are without their
-- prefixes (Impl.lean)
theorem impl_names :
    impl "Program_2f_impl_3a_Program.start" = "Program.start" ∧ impl "Program_2f_impl_3a_Program.bytes" = "Program.bytes" ∧
    impl "Program_2f_impl_3a_Program.unbytes" = "Program.unbytes" ∧
    impl "Program_2f_impl_3a_Program.name.unit" = "Program.name.unit" ∧
    impl "Eval_2f_impl_3a_Eval.steps" = "Eval.steps" ∧ impl "Eval_2f_impl_3a_Eval.vals" = "Eval.vals" ∧
    impl "Book_2f_impl_3a_Book.read" = "Book.read" ∧ impl "Shared_2f_shared_3a_Name.is__eq" = "Name.is__eq" ∧
    impl "Shared_2f_shared_3a_Byte.from__u32" = "Byte.from__u32" ∧ impl "Book_2f_impl_3a_Term.Tup" = "Term.Tup" ∧
    impl "Book_2f_impl_3a_Term.Lab" = "Term.Lab" ∧ impl "Book_2f_impl_3a_Term.App" = "Term.App" ∧
    impl "Book_2f_impl_3a_Quan.Q1" = "Quan.Q1" ∧ impl "Bool.and" = "Bool.and" ∧ impl "U32.lit68" = "U32.lit68" ∧ impl "U32.lit111" = "U32.lit111" := by
  decide +kernel

-- and those that Session.need uses besides
theorem impl_need :
    impl "Program_2f_impl_3a_Program.size" = "Program.size" ∧ impl "Program_2f_impl_3a_Program.largest.go" = "Program.largest.go" ∧
    impl "Program_2f_impl_3a_Program.memory" = "Program.memory" ∧ impl "Nat.max" = "Nat.max" ∧ impl "Nat.add" = "Nat.add" ∧
    impl "Nat.mul" = "Nat.mul" ∧ impl "Nat.is__le" = "Nat.is__le" ∧ impl "Zero" = "Zero" := by
  decide +kernel

-- the defs of Session/impl.bend, which name the defs of our code's other files so
def sessionCode : List Def := sessionVersion.map (Rename.defn impl)

namespace Turns

-- what is true of Session/impl.bend's defs in a book that has them under these names
structure Code (B : Book) : Prop where
  holds : Holds B
  code : Contains B sessionCode
  lit68 : Book.get B "U32.lit68" = some «baseVersion.U32.lit68»
  lit111 : Book.get B "U32.lit111" = some «baseVersion.U32.lit111»
  closed : Book.Closed B

theorem Code.get (h : Code B) (hd : d ∈ sessionVersion := by simp [sessionVersion]) : Book.get B (impl d.k) = some (Rename.defn impl d) :=
  h.code _ (List.mem_map_of_mem hd)

-- how a turn ends: with the output, or with a request and what goes on with its answer
inductive Stop where
  | halt (out : List UInt8)
  | ask (req : List UInt8) (k : Term)

-- the request of the term Do{r, k}, and k
def askOf : Term → Option (List UInt8 × Term)
  | Tup Q1 (Lab j) (Tup Q1 r (Tup Q1 k (Lab u))) => if j = "Do" ∧ u = "()" then (unbytes r).map (·, k) else none
  | _ => none

def payload (x : List UInt8 × Term) : Term := ctor (impl "Session_2f_impl_3a_Session.DoPayload.mk") [bytes x.1, Form.term x.2]

-- the forms of a turn's end, and of a trace
def stopForm : Stop → Term
  | .halt o => ctor (impl "Session_2f_impl_3a_Session.Step.halt") [bytes o]
  | .ask r k => ctor (impl "Session_2f_impl_3a_Session.Step.do") [bytes r, Form.term k]

-- the trace with the request r before the others
def cons (r : List UInt8) : Trace → Trace
  | .halt rs o => .halt (r :: rs) o
  | .yield rs => .yield (r :: rs)

def traceForm : Trace → Term
  | .halt rs o => ctor (impl "Session_2f_impl_3a_Session.Trace.halt") [Form.texts rs, bytes o]
  | .yield rs => ctor (impl "Session_2f_impl_3a_Session.Trace.yield") [Form.texts rs]

theorem texts_nil : Form.texts [] = Tup Q1 (Lab "Nil") (Lab "()") := rfl
theorem texts_cons : Form.texts (r :: rs) = Tup Q1 (Lab "Con") (Tup Q1 (bytes r) (Tup Q1 (Form.texts rs) (Lab "()"))) := rfl
theorem nats_nil : Form.nats [] = Tup Q1 (Lab "Nil") (Lab "()") := rfl
theorem nats_cons : Form.nats (n :: ns) = Tup Q1 (Lab "Con") (Tup Q1 (Form.nat n) (Tup Q1 (Form.nats ns) (Lab "()"))) := rfl
theorem ask_halt : (impl "Session_2f_impl_3a_Session.Step.do" = impl "Session_2f_impl_3a_Session.Step.halt") = False :=
  eq_false (by rw [impl_ok.inj]; decide)
theorem yield_halt : (impl "Session_2f_impl_3a_Session.Trace.yield" = impl "Session_2f_impl_3a_Session.Trace.halt") = False :=
  eq_false (by rw [impl_ok.inj]; decide)
theorem dtexts : data (Form.texts rs) = true := data_iff.2 plain_texts.data
theorem dnats : data (Form.nats ns) = true := data_iff.2 plain_nats.data

-- the def d, with the names of this book
macro "code" h:term "," d:term "as" x:ident : tactic =>
  `(tactic| (have $x := Code.get $h (d := $d); simp only [$d:term, Rename.defn, Rename.term, impl_names, impl_nat, impl_unit, impl_Nil, impl_Con,
    impl_None, impl_Some, impl_True, impl_False, List.map] at $x:ident))

macro "walked" : tactic =>
  `(tactic| simp [walk, ctor, bindsAt, Quan.live, Quan.fld, takes,
    Term.sub, Env.sub, Term.spine, unspine, Term.node, Form.term, Form.quan, Form.bool, Form.some, Form.maybe, data,
    Gives.dbits, Gives.dnat, Gives.dbytes, Gives.dname, Gives.dterm, Gives.ddefs, payload, stopForm, cons, traceForm, dtexts, dnats,
    ask_halt, yield_halt, texts_nil, texts_cons, nats_nil, nats_cons])

variable {B : Book}

theorem name_do (h : Code B) : Runs B (Ref (impl "Session_2f_impl_3a_Session.name.do")) (Form.name "Do") := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.name.do» as hk
  rw [show Form.name "Do" = bytes [68, 111] from Gives.name_bytes (cs := ['D', 'o']) rfl (by decide)]
  refine Gives.body_run' hk (Kit.runs_eq (Gives.lits_run [("U32.lit68", 68), ("U32.lit111", 111)] ?_) rfl) rfl (by simp)
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Gives.lit_run (d := «baseVersion.U32.lit68») h.holds h.lit68 rfl
  · exact Gives.lit_run (d := «baseVersion.U32.lit111») h.holds h.lit111 rfl

theorem unstep_do (h : Code B) {a : Bool} {o : Option (List UInt8)} {k : Term} :
    Pars B (spine (Ref (impl "Session_2f_impl_3a_Session.unstep.do")) [(Q1, Form.bool a), (Q1, Form.maybe bytes o), (Q1, Form.term k)])
      (Form.maybe payload (if a then o.map (·, k) else none)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.unstep.do» as hk
  cases a
  · exact pars_call h.closed hk (by walked)
  · cases o
    · exact pars_call h.closed hk (by walked)
    · exact pars_call h.closed hk (by walked)

-- Session.unstep.as_do(v)
theorem as_do (h : Code B) {v : Term} :
    Pars B (spine (Ref (impl "Session_2f_impl_3a_Session.unstep.as__do")) [(Q1, Form.term v)]) (Form.maybe payload (askOf v)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.unstep.as__do» as hk
  cases v with
  | Tup q a b =>
    cases q with
    | Q1 =>
      cases a with
      | Lab j =>
        cases b with
        | Tup q r c =>
          cases q with
          | Q1 =>
            cases c with
            | Tup q k u =>
              cases q with
              | Q1 =>
                cases u with
                | Lab u =>
                  refine pars_trans (pars_call h.closed hk (by walked; rfl)) ?_
                  have r1 := (Gives.and_run h.holds (Gives.is_eq_run (a := j) h.holds (name_do h)) (Gives.is_eq_run (a := u) h.holds (Gives.names_run h.holds).1)).pars h.closed
                  have r2 := (Gives.unbytes_run (v := r) h.holds).pars h.closed
                  refine pars_trans (pars_app (pars_app (pars_app .refl r1) r2) .refl) (pars_trans (unstep_do h) ?_)
                  simp only [askOf, Bool.and_eq_true, beq_iff_eq]
                  exact .refl
                | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
              | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
            | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
          | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
        | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
      | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
    | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)
  | _ => exact pars_call h.closed hk (u := Form.maybe payload none) (by walked)

-- how a turn with the value v ends
def stopOf (v : Term) : Option Stop :=
  match unbytes v with
  | some o => some (.halt o)
  | none => (askOf v).map fun (r, k) => .ask r k

theorem unstep (h : Code B) {v : Term} :
    Pars B (spine (Ref (impl "Session_2f_impl_3a_Session.unstep")) [(Q2, Form.term v)]) (Form.maybe stopForm (stopOf v)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.unstep» as hk
  code h, «sessionVersion.Session_2f_impl_3a_Session.unstep.or__do» as ho
  code h, «sessionVersion.Session_2f_impl_3a_Session.unstep.from__do» as hf
  refine pars_trans (pars_call h.closed hk (by walked; rfl)) ?_
  refine pars_trans (pars_app (pars_app .refl ((Gives.unbytes_run (v := v) h.holds).pars h.closed)) .refl) ?_
  unfold stopOf
  cases unbytes v with
  | some o => exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed ho (by walked)
  | none =>
    refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) h.closed ho (u := App Q1 (Ref (impl "Session_2f_impl_3a_Session.unstep.from__do"))
      (App Q1 (Ref (impl "Session_2f_impl_3a_Session.unstep.as__do")) (Form.term v))) (by walked)) (pars_trans (pars_app .refl (as_do h)) ?_)
    cases askOf v with
    | none => exact pars_call (xs := [(Q1, _)]) h.closed hf (u := Form.maybe stopForm none) (by walked)
    | some x => exact pars_call (xs := [(Q1, _)]) h.closed hf (u := Form.some (stopForm (.ask x.1 x.2))) (by walked)

-- how a turn ends that starts with the term t and takes n steps
def turnOf (bk : Book) (n : Nat) (t : Term) : Option Stop :=
  (EvalVersion.iterate bk n t).bind fun v => if value bk v then stopOf v else none

-- Session.step_of(ds, Eval.steps(n, ds, t))
theorem step_of (h : Code B) {bk : Book} {n : Nat} {t : Term} (rt : Pars B T (Form.term t)) :
    Pars B (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.step__of")) (Form.defs bk.defs))
        (App Q1 (App Q1 (App Q1 (Ref "Eval.steps") (Form.nat n)) (Form.defs bk.defs)) T))
      (Form.maybe stopForm (turnOf bk n t)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.step__of» as hk
  code h, «sessionVersion.Session_2f_impl_3a_Session.step__of.if» as hi
  refine pars_trans (pars_app .refl (pars_trans (pars_app .refl rt) ((EvalVersion.steps_version h.holds.eval).pars h.closed))) ?_
  unfold turnOf
  cases EvalVersion.iterate bk n t with
  | none => exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (by walked)
  | some v =>
    refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (by walked; rfl)) ?_
    have rv := (EvalVersion.vals_version (bk := bk) (t := v) (a := false) h.holds.eval).pars h.closed
    simp only [Bool.false_eq_true, ↓reduceIte, Term.spine] at rv
    refine pars_trans (pars_app (pars_app .refl rv) .refl) ?_
    simp only [Option.bind]
    cases value bk v
    · exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hi (by walked)
    · exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hi (by walked)) (unstep h)

-- Session.resume(k, a)
theorem resume (h : Code B) {k : Term} {a : List UInt8} :
    Pars B (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.resume")) (Form.term k)) (bytes a)) (Form.term (App Q1 k (bytes a))) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.resume» as hk
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (by walked; rfl)) ?_
  exact pars_tup .refl (pars_tup .refl (pars_tup .refl (pars_tup ((Gives.bytes_run h.holds).pars h.closed) .refl)))

theorem trace_cons (h : Code B) {r : List UInt8} {o : Option Trace} :
    Pars B (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.trace.cons")) (bytes r)) (Form.maybe traceForm o)) (Form.maybe traceForm (o.map (cons r))) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.trace.cons» as hk
  rcases o with _ | _ | _
  · exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (u := Form.maybe traceForm none) (by walked)
  · exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (u := Form.some (traceForm (cons r (.halt _ _)))) (by walked)
  · exact pars_call (xs := [(Q1, _), (Q1, _)]) h.closed hk (u := Form.some (traceForm (cons r (.yield _)))) (by walked)

-- the trace of a run of which a turn ended so, with the answers bs to come, when the turns after it take the steps ns
def runOf (bk : Book) : Option Stop → List (List UInt8) → List Nat → Option Trace
  | none, _, _ => none
  | some (.halt o), _, _ => some (.halt [] o)
  | some (.ask r _), [], _ => some (.yield [r])
  | some (.ask _ _), _ :: _, [] => none
  | some (.ask r k), a :: bs, n :: ns => (runOf bk (turnOf bk n (App Q1 k (bytes a))) bs ns).map (cons r)

-- Session.gives.turn(ds, bs, o, ns)
theorem gives_turn (h : Code B) {bk : Book} {o : Option Stop} {bs : List (List UInt8)} {ns : List Nat} :
    Pars B (App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Session_2f_impl_3a_Session.gives.turn")) (Form.defs bk.defs)) (Form.texts bs))
        (Form.maybe stopForm o)) (Form.nats ns))
      (Form.maybe traceForm (runOf bk o bs ns)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.gives.turn» as hk
  induction bs generalizing o ns with
  | nil =>
    rcases o with _ | _ | _
    · exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.maybe traceForm none) (by walked)
    · exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.some (traceForm (.halt [] _))) (by walked)
    · exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.some (traceForm (.yield [_]))) (by walked)
  | cons a bs ih =>
    rcases o with _ | _ | ⟨r, k⟩
    · exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.maybe traceForm none) (by walked)
    · exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.some (traceForm (.halt [] _))) (by walked)
    · cases ns with
      | nil => exact pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk (u := Form.maybe traceForm none) (by walked)
      | cons n ns =>
        refine pars_trans (pars_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed hk
          (u := App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.trace.cons")) (bytes r))
            (App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Session_2f_impl_3a_Session.gives.turn")) (Form.defs bk.defs)) (Form.texts bs))
              (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.step__of")) (Form.defs bk.defs))
                (App Q1 (App Q1 (App Q1 (Ref "Eval.steps") (Form.nat n)) (Form.defs bk.defs))
                  (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.resume")) (Form.term k)) (bytes a))))) (Form.nats ns)))
          (by walked)) ?_
        exact pars_trans (pars_app .refl (pars_trans (pars_app (pars_app .refl (step_of h (resume h))) .refl) ih)) (trace_cons h)

-- the trace of the book bk for the first input i and the answers bs, when its turns take the steps ns
def traceIn (bk : Book) (i : List UInt8) (bs : List (List UInt8)) : List Nat → Option Trace
  | [] => none
  | n :: ns => runOf bk (turnOf bk n (start i)) bs ns

-- Session.gives(p, i, bs, ns), for the bytes p of bk
theorem gives (h : Code B) {bk : Book} {i : List UInt8} {bs : List (List UInt8)} {ns : List Nat} :
    Pars B (spine (Ref (impl "Session_2f_impl_3a_Session.gives")) [(Q1, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts bs), (Q1, Form.nats ns)])
      (Form.maybe traceForm (traceIn bk i bs ns)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.gives» as hk
  code h, «sessionVersion.Session_2f_impl_3a_Session.gives.of» as ho
  refine pars_trans (pars_call h.closed hk (u := App Q1 (App Q1 (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.gives.of"))
    (App Q1 (Ref "Book.read") (bytes (write bk)))) (Form.nats ns)) (bytes i)) (Form.texts bs)) (by walked)) ?_
  refine pars_trans (pars_app (pars_app (pars_app (pars_app .refl ((read_write h.holds.reader).pars h.closed)) .refl) .refl) .refl) ?_
  cases ns with
  | nil => exact pars_call (xs := [(Q1, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed ho (u := Form.maybe traceForm none) (by walked)
  | cons n ns =>
    refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _), (Q1, _)]) h.closed ho
      (u := App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Session_2f_impl_3a_Session.gives.turn")) (Form.defs bk.defs)) (Form.texts bs))
        (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.step__of")) (Form.defs bk.defs))
          (App Q1 (App Q1 (App Q1 (Ref "Eval.steps") (Form.nat n)) (Form.defs bk.defs)) (App Q1 (Ref "Program.start") (bytes i)))))
        (Form.nats ns)) (by walked)) ?_
    exact pars_trans (pars_app (pars_app .refl (step_of h ((Gives.start_run h.holds).pars h.closed))) .refl) (gives_turn h)

-- Session.need(p, i, Nil{}, [n]), for the bytes p of bk: a session with no answers needs what its first turn does (README 3.1)
theorem need_one (h : Code B) (hn : NeedHolds B) {bk : Book} {i : List UInt8} {n : Nat} :
    Pars B (spine (Ref (impl "Session_2f_impl_3a_Session.need")) [(Q2, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts []), (Q1, Form.nats [n])])
      (Form.nat (need bk i n)) := by
  code h, «sessionVersion.Session_2f_impl_3a_Session.need» as hk
  code h, «sessionVersion.Session_2f_impl_3a_Session.largest» as hl
  code h, «sessionVersion.Session_2f_impl_3a_Session.largest.of» as ho
  code h, «sessionVersion.Session_2f_impl_3a_Session.largest.turn» as ht
  simp only [impl_need] at hk hl ho ht
  have cl := h.closed
  have l : Pars B (App Q1 (App Q1 (App Q1 (App Q1 (Ref (impl "Session_2f_impl_3a_Session.largest")) (bytes (write bk))) (bytes i))
      (Form.texts [])) (Form.nats [n])) (Form.nat (largest bk n (start i))) := by
    have q := pars_leaf (xs := [(Q1, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts []), (Q1, Form.nats [n])]) cl hl
    simp only [leaf, Term.spine, Term.sub, Env.sub] at q
    refine pars_trans q (pars_trans (pars_app (pars_app (pars_app (pars_app .refl ((read_write h.holds.reader).pars cl)) .refl) .refl) .refl) ?_)
    have q := pars_leaf (xs := [(Q1, Form.some (Form.defs bk.defs)), (Q1, Form.nats [n]), (Q1, bytes i), (Q1, Form.texts [])]) cl ho
    simp only [nats_cons, Form.some, ctor, List.foldr, leaf, Quan.fld, Term.spine, Term.sub, Env.sub, reduceIte] at q
    refine pars_trans q ?_
    have st := (Gives.start_run h.holds (i := i)).pars cl
    have t0 (X : Term) : Pars B (App Q1 (App Q1 (App Q1 (App Q2 (Ref (impl "Session_2f_impl_3a_Session.largest.turn")) (Form.defs bk.defs)) (Form.texts []))
        X) (Form.nats [])) (Form.nat 0) := by
      have q := pars_leaf (xs := [(Q2, Form.defs bk.defs), (Q1, Form.texts []), (Q1, X), (Q1, Form.nats [])]) cl ht
      simpa [texts_nil, leaf, Quan.fld, Term.spine, Term.sub, Env.sub, Form.nat, ctor] using q
    refine pars_trans (pars_app (pars_app .refl (pars_trans (pars_app .refl st) ((Gives.go_run hn).pars cl))) (t0 _)) ?_
    simpa using (Gives.max_run' hn (Gives.nat_run (n := largest bk n (start i))) (Gives.nat_run (n := 0))).pars cl
  have q := pars_leaf (xs := [(Q2, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts []), (Q1, Form.nats [n])]) cl hk
  simp only [leaf, Term.spine, Term.sub, Env.sub, plain_nat.sub] at q
  refine pars_trans q (pars_trans (pars_app (pars_app .refl (pars_app .refl (pars_app .refl l))) .refl) ?_)
  have r := Gives.add_run' h.holds (Gives.mul_run' hn (Gives.nat_run (n := 64)) (Gives.add_run' h.holds (Gives.program_size_run (bk := bk) hn)
    (Gives.nat_run (n := largest bk n (start i)))))
    (Gives.add_run' h.holds (Gives.mul_run' hn (Gives.nat_run (n := 4096)) (Gives.nat_run (n := 4096))) (Gives.nat_run (n := 0)))
  exact (Kit.runs_eq r (congrArg Form.nat (by unfold need; rfl))).pars cl

theorem stop_halt : stopOf v = some (.halt o) ↔ unbytes v = some o := by
  unfold stopOf
  cases unbytes v with
  | some x => simp
  | none => simp

-- a session with no answers halts with o exactly when the book gives o
theorem trace_halt : traceIn bk i [] ns = some (.halt [] o) ↔ ∃ n ms, ns = n :: ms ∧ Gives bk i o n := by
  have turn {n} : turnOf bk n (start i) = some (.halt o) ↔ Gives bk i o n := by
    simp only [turnOf, Option.bind_eq_some_iff, Gives]
    constructor
    · rintro ⟨v, hv, hu⟩
      split at hu
      · exact ⟨v, iterate_iff.1 hv, value_iff.1 ‹_›, stop_halt.1 hu⟩
      · cases hu
    · rintro ⟨v, hs, hv, hu⟩
      exact ⟨v, iterate_iff.2 hs, by simp [value_iff.2 hv, stop_halt.2 hu]⟩
  cases ns with
  | nil => simp [traceIn]
  | cons n ms =>
    have e : (∃ n' ms', n :: ms = n' :: ms' ∧ Gives bk i o n') ↔ turnOf bk n (start i) = some (.halt o) := by
      rw [turn]
      exact ⟨fun ⟨_, _, h, g⟩ => by cases h; exact g, fun g => ⟨n, ms, rfl, g⟩⟩
    rw [e, traceIn]
    generalize turnOf bk n (start i) = s
    rcases s with _ | _ | _ <;> simp [runOf]

end Turns

-- a book of closed terms has closed terms under other names
theorem closed_book (cl : Book.Closed B) : Book.Closed (Rename.book impl B) := by
  intro k d hk s
  rw [Rename.get_book impl_ok] at hk
  obtain ⟨d', hd, rfl⟩ := Option.map_eq_some_iff.1 hk
  have e : s = Rename.term impl ∘ (Rename.term impl ∘ s) := by funext i; simp [Rename.term_term impl_ok]
  show sub s (Rename.term impl d'.v) = Rename.term impl d'.v
  rw [e, ← Rename.term_sub, cl _ _ hd]

-- the book B has Session/impl.bend's defs under the names of Turns.Code, when it is renamed
theorem code_of (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B sessionVersion) :
    Turns.Code (Rename.book impl B) := by
  have lit {d : Def} (hd : d ∈ baseVersion) (e : Rename.defn impl d = d) : Book.get (Rename.book impl B) d.k = some d := by
    rw [Rename.get_book impl_ok, show impl d.k = d.k from congrArg Def.k e, hb _ hd, Option.map_some, e]
  have u : impl "U32" = "U32" := impl_kept (by decide)
  refine ⟨hB.holds, Rename.contains_book impl_ok ?_, ?_, ?_, closed_book cl⟩
  · simpa [sessionCode, Function.comp_def, Rename.defn_defn impl_ok] using hS
  · exact lit (d := «baseVersion.U32.lit68») (by simp [baseVersion]) (by simp [Rename.defn, Rename.term, «baseVersion.U32.lit68», impl_names, u])
  · exact lit (d := «baseVersion.U32.lit111») (by simp [baseVersion]) (by simp [Rename.defn, Rename.term, «baseVersion.U32.lit111», impl_names, u])

theorem bytes_inj (h : bytes a = bytes b) : a = b := by
  have := congrArg unbytes h
  simpa [unbytes_bytes] using this

theorem texts_inj {a b : List (List UInt8)} (h : Form.texts a = Form.texts b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [Turns.texts_nil, Turns.texts_cons] at h ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp [Turns.texts_nil, Turns.texts_cons] at h
    | cons y ys =>
      simp only [Turns.texts_cons, Tup.injEq, true_and, and_true] at h
      rw [bytes_inj h.1, ih h.2]

@[simp] theorem impl_texts : Rename.term impl (Form.texts rs) = Form.texts rs := by
  induction rs with
  | nil => simp [Turns.texts_nil, Rename.term]
  | cons r rs ih => simp [Turns.texts_cons, Rename.term, ih]

theorem impl_trace {tr : Trace} : Rename.term impl (traceOf tr) = Turns.traceForm tr := by
  cases tr <;> simp [traceOf, Turns.traceForm, ctor, Rename.term]

theorem trace_inj {a b : Trace} (h : Turns.traceForm a = Turns.traceForm b) : a = b := by
  have n := Turns.yield_halt
  cases a <;> cases b <;> simp only [Turns.traceForm, ctor, List.foldr, Tup.injEq, Lab.injEq, true_and, and_true] at h
  · rw [texts_inj h.1, bytes_inj h.2]
  · exact absurd h.1.symm (by simp [n])
  · exact absurd h.1 (by simp [n])
  · rw [texts_inj h]

theorem plain_traceForm {tr : Trace} : Plain (Turns.traceForm tr) := by
  cases tr <;> exact plain_ctor (by simp [plain_texts, plain_bytes])

-- what Session.gives gives in B, for the bytes of the book bk, is a trace of bk
theorem trace_in (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B sessionVersion)
    (h : Runs B (tracesOf (write bk) i bs ns) (Form.some (traceOf tr))) : Turns.traceIn bk i bs ns = some tr := by
  have c := code_of hB cl hb hS
  have r := (Rename.runs_term impl_ok h).pars c.closed
  have e : Rename.term impl (tracesOf (write bk) i bs ns) = spine (Ref (impl "Session_2f_impl_3a_Session.gives"))
      [(Q1, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts bs), (Q1, Form.nats ns)] := by
    simp [tracesOf, Rename.term_spine, Rename.arg, Rename.term]
  rw [e, impl_some, impl_trace] at r
  obtain ⟨u, p1, p2⟩ := confluent _ _ _ _ r (Turns.gives c)
  have q2 : Plain (Form.maybe Turns.traceForm (Turns.traceIn bk i bs ns)) := by
    cases Turns.traceIn bk i bs ns
    · exact plain_ctor nofun
    · exact plain_some plain_traceForm
  rw [(plain_some plain_traceForm).fix p1] at p2
  have e2 := q2.fix p2
  cases ho : Turns.traceIn bk i bs ns with
  | none => rw [ho] at e2; simp [Form.maybe, Form.some, ctor] at e2
  | some tr' =>
    rw [ho] at e2
    simp only [Form.maybe, Form.some, ctor, List.foldr, Tup.injEq, true_and, and_true] at e2
    rw [trace_inj e2]

-- and each trace of bk is one that Session.gives gives
theorem in_trace (hc : Book.Sound B) (hB : Trusted B) (h : Turns.traceIn bk i bs ns = some tr) :
    Runs B (tracesOf (write bk) i bs ns) (Form.some (traceOf tr)) := by
  have cl := hc.2.1
  have p := Rename.pars_term impl_ok (Turns.gives (code_of hB cl hB.base hB.sessions) (bk := bk) (i := i) (bs := bs) (ns := ns))
  rw [Rename.book_book impl_ok, h] at p
  have e : Rename.term impl (Form.maybe Turns.traceForm (some tr)) = Form.some (traceOf tr) := by
    rw [← Rename.term_term impl_ok (t := Form.some (traceOf tr)), impl_some, impl_trace]; rfl
  rw [e] at p
  have e : Rename.term impl (spine (Ref (impl "Session_2f_impl_3a_Session.gives"))
      [(Q1, bytes (write bk)), (Q1, bytes i), (Q1, Form.texts bs), (Q1, Form.nats ns)]) = tracesOf (write bk) i bs ns := by
    simp [tracesOf, Rename.term_spine, Rename.arg, Rename.term, impl_ok.inv]
  rw [e] at p
  have f := Has.ref (hB.sessions «sessionVersion.Session_2f_impl_3a_Session.gives» (by simp [sessionVersion]))
  have t := (((f.app (has_bytes hB.types cl (p := write bk))).app (has_bytes hB.types cl (p := i))).app (has_texts hB.types cl (rs := bs))).app
    (has_nats hB.types cl (ns := ns))
  exact t.runs hc (plain_some plain_trace) ⟨_, p, .refl⟩

-- the memory of m pages holds what a session with no answers needs when it holds F of README 3.1
theorem fits_one (hc : Book.Sound B) (hB : Trusted B) (hm : need bk i n ≤ memory m) :
    Runs B (sessionFits (write bk) i [] [n] m) (Form.bool true) := by
  have cl := hc.2.1
  have c := code_of hB cl hB.base hB.sessions
  have hn := hB.needHolds
  have p := pars_trans (pars_app (pars_app .refl (Turns.need_one c hn (bk := bk) (i := i) (n := n))) ((Gives.memory_run hn (m := m)).pars c.closed))
    ((Gives.is_le_run hn Gives.nat_run Gives.nat_run).pars c.closed)
  rw [decide_eq_true hm] at p
  have p := Rename.pars_term impl_ok p
  rw [Rename.book_book impl_ok] at p
  have e1 : impl "Program.memory" = "Program_2f_impl_3a_Program.memory" := by decide +kernel
  have k := hB.get (d := «needVersion.Program.memory») (by simp [needVersion])
  have w : impl "Word" = "Word" := impl_kept (by decide)
  have nt : impl "Nat" = "Nat" := impl_kept (by decide)
  have fm : Has B (Ref "Program_2f_impl_3a_Program.memory") (All Q1 (App Q1 (Ref "Word") (Form.nat 64)) (Ref "Nat")) := by
    simpa [Rename.defn, Rename.term, «needVersion.Program.memory», e1, w, nt] using Has.ref k
  have fn := Has.ref (hB.sessions «sessionVersion.Session_2f_impl_3a_Session.need» (by simp [sessionVersion]))
  have fl := Has.ref (hB.base «baseVersion.Nat.is__le» (by simp [baseVersion]))
  have hT := hB.types
  have tn := (((fn.app (has_bytes hT cl (p := write bk))).app (has_bytes hT cl (p := i))).app (has_texts hT cl (rs := []))).app
    (has_nats hT cl (ns := [n]))
  have tm : Has B (App Q1 (Ref "Program_2f_impl_3a_Program.memory") (bits 64 m.toNat)) (Ref "Nat") :=
    Has.app (C := Ref "Nat") fm (has_bits hT cl (v := m.toNat))
  have t : Has B (sessionFits (write bk) i [] [n] m) (Ref "Bool") :=
    Has.app (C := Ref "Bool") (Has.app (C := All Q1 (Ref "Nat") (Ref "Bool")) fl tn) tm
  refine t.runs hc plain_bool ⟨_, ?_, .refl⟩
  simpa [sessionFits, Rename.term_spine, Rename.arg, Rename.term, impl_ok.inv, e1, impl_need, Form.bool, impl_ctor, Term.spine] using p
