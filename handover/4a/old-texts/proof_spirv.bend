import Base
import ../../../src/Session/impl.bend as Sn
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/shared/target.bend as T
import ../../../src/Targets/Spirv/Model/impl.bend as Sv
import ../../../src/Targets/Spirv/Build/impl.bend as C
import ../../../src/Targets/Spirv/spec.bend as S
import ../../../src/Compiler/Naive/proofs/kit.bend as K
import ../../../src/Targets/Spirv/proofs/laws.bend as _Filled
import ./old_spirv.bend as L

# each old statement about SPIR-V, from S.right and nothing else

def Bytes() -> Data:
  List<&2, Word(8n)>

def Run(f: Nat, w: Bytes(), i: Bytes(), rs: List<&2, Bytes()>, d: Sv.Spirv.Driver) -> Oc.Outcome:
  Sv.Spirv.run(f, w, i, rs, d)

def shows(tr: Sn.Session.Trace) -> {T.Outcome.of(tr) == L.Outcome.of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def size(d: Sv.Spirv.Driver, +m: Word(64n), +k: Word(16n), e: {Sv.Spirv.Driver.pages(d) == m : Word(64n)}, g: {Sv.Spirv.Driver.groups(d) == k : Word(16n)}) -> {S.Size.of(d) == S.Size{m, k} : S.Size}:
  match d:
    case Sv.Spirv.Driver{+a, _, _, _, +b, _}:
      Equal.trans(S.Size, S.Size{a, b}, S.Size{m, b}, S.Size{m, k}, Equal.cong(Word(64n), S.Size, u => S.Size{u, b}, a, m, e), Equal.cong(Word(16n), S.Size, u => S.Size{m, u}, b, k, g))

def part_trace.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.NoWrongTrace(Sv.Spirv.Driver, f => i => rs => d => Run(f, w, i, rs, d), p):
  (a, _) = t
  a

def part_fine.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.NoOtherFailure(Sv.Spirv.Driver, S.Size, d => S.Size.of(d), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, w, i, rs, d), p):
  (_, u) = t
  (a, _) = u
  a

def part_enough.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.EnoughMemory(Sv.Spirv.Driver, S.Size, d => S.Size.of(d), d => Sv.Spirv.Driver.is_open(d), q => i => rs => ns => m => S.Size.is_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, w, i, rs, d), p):
  (_, u) = t
  (_, v) = u
  (a, _) = v
  a

def part_inside.of(+w: Bytes(), +p: Bytes(), t: S.Right(w, p)) -> T.InSubset(Sv.Spirv.Driver, f => i => rs => d => Run(f, w, i, rs, d)):
  (_, u) = t
  (_, v) = u
  (_, a) = v
  a

def L.no_wrong_trace(n, f, p, i, rs, d, tr, e):
  part_trace.of(C.Bytes.build(n, p), p, S.right(n, p))(f)(i)(rs)(d)(tr)(Equal.trans(Oc.Outcome, Run(f, C.Bytes.build(n, p), i, rs, d), L.Outcome.of(tr), T.Outcome.of(tr), e, Equal.sym(Oc.Outcome, T.Outcome.of(tr), L.Outcome.of(tr), shows(tr))))

def Stops(x: Oc.Outcome, tr: Sn.Session.Trace) -> Type:
  {x == L.Outcome.of(tr) : Oc.Outcome} | {x == Oc.Outcome.out_of_memory{} : Oc.Outcome} | {x == Oc.Outcome.refused{} : Oc.Outcome}

def limit(x: Oc.Outcome, +tr: Sn.Session.Trace, e: {S.Outcome.is_limit(x) == True{} : Bool}) -> Stops(x, tr):
  match x:
    case Oc.Outcome.halt{+q, +c}: K.ff(Stops(Oc.Outcome.halt{q, c}, tr), e)
    case Oc.Outcome.yield{+q}: K.ff(Stops(Oc.Outcome.yield{q}, tr), e)
    case Oc.Outcome.out_of_memory{}: Inr{Inl{{==}}}
    case Oc.Outcome.out_of_stack{}: K.ff(Stops(Oc.Outcome.out_of_stack{}, tr), e)
    case Oc.Outcome.refused{}: Inr{Inr{{==}}}
    case Oc.Outcome.no_result{}: K.ff(Stops(Oc.Outcome.no_result{}, tr), e)
    case Oc.Outcome.unsupported{}: K.ff(Stops(Oc.Outcome.unsupported{}, tr), e)
    case Oc.Outcome.trap{}: K.ff(Stops(Oc.Outcome.trap{}, tr), e)
    case Oc.Outcome.not_done{}: K.ff(Stops(Oc.Outcome.not_done{}, tr), e)

def stops(+x: Oc.Outcome, +tr: Sn.Session.Trace, h: Either<{x == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(x) == True{} : Bool}>) -> Stops(x, tr):
  match h:
    case Inl{e}: Inl{Equal.trans(Oc.Outcome, x, T.Outcome.of(tr), L.Outcome.of(tr), e, shows(tr))}
    case Inr{e}: limit(x, tr, e)

def fine.of(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == S.Size{m, k} : S.Size} -> Either<{Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(Run(f, w, i, rs, d)) == True{} : Bool}>>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Stops(Run(f, w, i, rs, d), tr)>:
  (+f, g) = h
  (f, +d => e => u => stops(Run(f, w, i, rs, d), tr, g(d)(size(d, m, k, e, u))))

def L.no_other_failure(n, p, i, rs, ns, tr, m, k, e):
  fine.of(C.Bytes.build(n, p), i, rs, tr, m, k, part_fine.of(C.Bytes.build(n, p), p, S.right(n, p))(i)(rs)(ns)(tr)(S.Size{m, k})(e))

def enough.of(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == S.Size{m, k} : S.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> @of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> @ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> @open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +d => e => u => o => Equal.trans(Oc.Outcome, Run(f, w, i, rs, d), T.Outcome.of(tr), L.Outcome.of(tr), g(d)(size(d, m, k, e, u))(o), shows(tr)))

def L.enough_memory(n, p, i, rs, ns, tr, m, k, e, big):
  enough.of(C.Bytes.build(n, p), i, rs, tr, m, k, part_enough.of(C.Bytes.build(n, p), p, S.right(n, p))(i)(rs)(ns)(tr)(S.Size{m, k})(e)(big))

def L.in_subset(n, f, p, i, rs, d):
  part_inside.of(C.Bytes.build(n, p), p, S.right(n, p))(f)(i)(rs)(d)
