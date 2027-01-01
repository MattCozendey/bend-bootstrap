# modules: shared outcome/end/status proofs for target models
# ===========================================================
#
# Target-independent proofs shared by Targets/Wasm/proofs/modules.bend and
# Targets/Spirv/proofs/modules.bend.

import Base
import ../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../Compiler/shared.bend as Cfg
import ../../../Compiler/Runtime/impl.bend as Rt
import ../target.bend as T
import ../outcome.bend as Oc
import ../../../Session/impl.bend as Sn
import ../../../Compiler/Naive/turns.bend as Nu
import ../../../Compiler/Naive/proofs/sessions.bend as Se
import ../../../Compiler/Naive/proofs/kit.bend as K
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Flow/spec.bend as Fs
import ../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../Compiler/Runtime/program.bend as Rup
import ../../../Compiler/proofs/answers.bend as An
import ../../../Compiler/proofs/core.bend as Co

# Ends
# ----

# the end that an outcome is of
def Outcome.end(o: Oc.Outcome) -> Nt.End:
  match o:
    case Oc.Outcome.halt{r, b}:
      Nt.End.halt{r, b}
    case Oc.Outcome.yield{r}:
      Nt.End.yield{r}
    case Oc.Outcome.out_of_memory{}:
      Nt.End.memory{}
    case Oc.Outcome.no_result{}:
      Nt.End.none{}
    case _:
      Nt.End.more{}

def outcome.end(tr: Sn.Session.Trace) -> {Outcome.end(T.Outcome.of(tr)) == Nu.Trace.end(tr) : Nt.End}:
  match tr:
    case Sn.Session.Trace.halt{_, _}:
      {==}
    case Sn.Session.Trace.yield{_}:
      {==}

# an outcome that says tr is of the end that says it
def said.end(+o: Oc.Outcome, +tr: Sn.Session.Trace, h: {o == T.Outcome.of(tr) : Oc.Outcome}) -> {Outcome.end(o) == Nu.Trace.end(tr) : Nt.End}:
  Equal.trans(Nt.End, Outcome.end(o), Outcome.end(T.Outcome.of(tr)), Nu.Trace.end(tr),
    Equal.cong(Oc.Outcome, Nt.End, u => Outcome.end(u), o, T.Outcome.of(tr), h), outcome.end(tr))

def no.more(-X: Type, +tr: Sn.Session.Trace, h: {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}) -> X:
  An.end.no(X, tr, Nt.End.more{}, {==}, h)

def other(-X: Type, -o: Oc.Outcome, +u: Oc.Outcome, +tr: Sn.Session.Trace, +e0: Nt.End,
  m: {Outcome.end(u) == e0 : Nt.End}, no: {Se.tr.of(e0) == None{} : Maybe<&2, Sn.Session.Trace>},
  h: {o == T.Outcome.of(tr) : Oc.Outcome}, g: {o == u : Oc.Outcome}) -> X:
  An.end.no(X, tr, e0, no,
    Equal.trans(Nt.End, e0, Outcome.end(u), Nu.Trace.end(tr), Equal.sym(Nt.End, Outcome.end(u), e0, m),
      said.end(u, tr, (%g : {_ == T.Outcome.of(tr) : Oc.Outcome}; h : {u == T.Outcome.of(tr) : Oc.Outcome}))))

# Validity
# --------

def Valued(~memory: Rt.Layout, +c: Rup.Source) -> Type:
  &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(~memory, c), ds) == True{} : Bool}

def valued(~memory: Rt.Layout, -c: Rup.Source, h: &ds: List<&2, Nat> -> {Nt.Program.is_valid(Rup.Source.program(~memory, c), ds) == True{} : Bool}) -> Valued(~memory, c):
  h

def valid(~memory: Unit -> Lm.Memory, ~limits: Cfg.Limits, +p: Fs.Prog, +ok: {Fs.Prog.is_ok(p) == True{} : Bool}) -> Valued(~Lm.Memory.layout(memory(Unit{})), Ss.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)):
  valued(~Lm.Memory.layout(memory(Unit{})), Ss.Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p), Ss.a_program_is_valid(~memory, ~limits, p, ok))

# Programs that end at once
# -------------------------

def Quits(-e: Nt.End, +none: Bool) -> Type:
  {e == Ss.Status.end(none) : Nt.End} | {e == Nt.End.memory{} : Nt.End} | {e == Nt.End.more{} : Nt.End}

def status.is(none: Bool, +tr: Sn.Session.Trace, -X: Type, h: {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}) -> X:
  match none:
    case True{}:
      An.end.no(X, tr, Nt.End.none{}, {==}, h)
    case False{}:
      An.end.no(X, tr, Nt.End.memory{}, {==}, h)

# it never says a trace
def status.never(-e: Nt.End, +none: Bool, +tr: Sn.Session.Trace, -X: Type, d: Quits(e, none), h: {e == Nu.Trace.end(tr) : Nt.End}) -> X:
  match d:
    case Inl{a}:
      status.is(none, tr, X, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Ss.Status.end(none) == Nu.Trace.end(tr) : Nt.End}))
    case Inr{Inl{a}}:
      An.end.no(X, tr, Nt.End.memory{}, {==}, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Nt.End.memory{} == Nu.Trace.end(tr) : Nt.End}))
    case Inr{Inr{a}}:
      An.end.no(X, tr, Nt.End.more{}, {==}, (%a : {_ == Nu.Trace.end(tr) : Nt.End}; h : {Nt.End.more{} == Nu.Trace.end(tr) : Nt.End}))

def End.is_wrong(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      True{}
    case _:
      False{}

def wrong.no(+e: Nt.End, n: {End.is_wrong(e) == False{} : Bool}, h: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, End.is_wrong(e), True{},
    Equal.sym(Bool, End.is_wrong(e), False{}, n), Equal.cong(Nt.End, Bool, x => End.is_wrong(x), e, Nt.End.wrong{}, h)))

def not.wrong(-e: Nt.End, none: Bool, d: Quits(e, none), h: {e == Nt.End.wrong{} : Nt.End}) -> Empty:
  match none d:
    case True{} Inl{a}:
      wrong.no(Nt.End.none{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.none{} == Nt.End.wrong{} : Nt.End}))
    case False{} Inl{a}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inl{a}}:
      wrong.no(Nt.End.memory{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.memory{} == Nt.End.wrong{} : Nt.End}))
    case _ Inr{Inr{a}}:
      wrong.no(Nt.End.more{}, {==}, (%a : {_ == Nt.End.wrong{} : Nt.End}; h : {Nt.End.more{} == Nt.End.wrong{} : Nt.End}))

def status.says(-e: Nt.End, +tr: Sn.Session.Trace, d: {e == Ss.Status.end(False{}) : Nt.End} | {e == Nt.End.memory{} : Nt.End}) -> Co.Says(e, tr):
  match d:
    case Inl{a}:
      Inr{a}
    case Inr{a}:
      Inr{a}
