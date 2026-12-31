import Base
import ../../../src/Session/impl.bend as Sn
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/shared/target.bend as T
import ../../../src/Targets/Wasm/Build/impl.bend as Bui
import ../../../src/Targets/Wasm/spec.bend as Sw
import ../../../src/Targets/Spirv/Model/impl.bend as Sv
import ../../../src/Targets/Spirv/Build/impl.bend as C
import ../../../src/Targets/Spirv/spec.bend as S
import ./old_wasm.bend as W
import ./old_spirv.bend as L
import ./module.bend as M
import ./proof_spirv.bend as _Filled

# the way back: the four old laws of a target, taken as premises, give right. No law of the branch is used, but for spirv.all, which takes the
# four old laws by their names

# LAW: the four laws of sessions of main give right of WASM
def wasm(+n: Nat, +p: List<&2, Word(8n)>, a: W.Session.NoWrongTrace(q => Bui.Bytes.build(n, q)), b: W.Session.NoOtherFailure(q => Bui.Bytes.build(n, q)),
  c: W.Session.EnoughMemory(q => Bui.Bytes.build(n, q)), d: W.Session.InSubset(q => Bui.Bytes.build(n, q))) -> Sw.Right(Bui.Bytes.build(n, p), p):
  M.to_new(Bui.Bytes.build(n, p), p, (+f => a(f)(p), (b(p), (c(p), +f => d(f)(p)))))

def Bytes() -> Data:
  List<&2, Word(8n)>

def Run(f: Nat, w: Bytes(), i: Bytes(), rs: List<&2, Bytes()>, d: Sv.Spirv.Driver) -> Oc.Outcome:
  Sv.Spirv.run(f, w, i, rs, d)

def shows(tr: Sn.Session.Trace) -> {T.Outcome.of(tr) == L.Outcome.of(tr) : Oc.Outcome}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def SizeM(s: S.Size) -> Word(64n):
  match s:
    case S.Size{m, _}: m

def SizeK(s: S.Size) -> Word(16n):
  match s:
    case S.Size{_, k}: k

def pages.is(d: Sv.Spirv.Driver) -> {Sv.Spirv.Driver.pages(d) == SizeM(S.Size.of(d)) : Word(64n)}:
  match d:
    case Sv.Spirv.Driver{_, _, _, _, _, _}: {==}

def groups.is(d: Sv.Spirv.Driver) -> {Sv.Spirv.Driver.groups(d) == SizeK(S.Size.of(d)) : Word(16n)}:
  match d:
    case Sv.Spirv.Driver{_, _, _, _, _, _}: {==}

def pages(+d: Sv.Spirv.Driver, +m: Word(64n), +k: Word(16n), e: {S.Size.of(d) == S.Size{m, k} : S.Size}) -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)}:
  Equal.trans(Word(64n), Sv.Spirv.Driver.pages(d), SizeM(S.Size.of(d)), m, pages.is(d), Equal.cong(S.Size, Word(64n), s => SizeM(s), S.Size.of(d), S.Size{m, k}, e))

def groups(+d: Sv.Spirv.Driver, +m: Word(64n), +k: Word(16n), e: {S.Size.of(d) == S.Size{m, k} : S.Size}) -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)}:
  Equal.trans(Word(16n), Sv.Spirv.Driver.groups(d), SizeK(S.Size.of(d)), k, groups.is(d), Equal.cong(S.Size, Word(16n), s => SizeK(s), S.Size.of(d), S.Size{m, k}, e))

def Old(x: Oc.Outcome, tr: Sn.Session.Trace) -> Type:
  {x == L.Outcome.of(tr) : Oc.Outcome} | {x == Oc.Outcome.out_of_memory{} : Oc.Outcome} | {x == Oc.Outcome.refused{} : Oc.Outcome}

def New(x: Oc.Outcome, tr: Sn.Session.Trace) -> Type:
  Either<{x == T.Outcome.of(tr) : Oc.Outcome}, {S.Outcome.is_limit(x) == True{} : Bool}>

def same(+x: Oc.Outcome, +tr: Sn.Session.Trace, e: {x == L.Outcome.of(tr) : Oc.Outcome}) -> {x == T.Outcome.of(tr) : Oc.Outcome}:
  Equal.trans(Oc.Outcome, x, L.Outcome.of(tr), T.Outcome.of(tr), e, Equal.sym(Oc.Outcome, T.Outcome.of(tr), L.Outcome.of(tr), shows(tr)))

def either(+x: Oc.Outcome, +tr: Sn.Session.Trace, h: Old(x, tr)) -> New(x, tr):
  match h:
    case Inl{e}: Inl{same(x, tr, e)}
    case Inr{Inl{e}}: Inr{(%Equal.sym(Oc.Outcome, x, Oc.Outcome.out_of_memory{}, e) : {S.Outcome.is_limit(_) == True{} : Bool}; {==})}
    case Inr{Inr{e}}: Inr{(%Equal.sym(Oc.Outcome, x, Oc.Outcome.refused{}, e) : {S.Outcome.is_limit(_) == True{} : Bool}; {==})}

def fine(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Old(Run(f, w, i, rs, d), tr)>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == S.Size{m, k} : S.Size} -> New(Run(f, w, i, rs, d), tr)>:
  (+f, g) = h
  (f, +d => +e => either(Run(f, w, i, rs, d), tr, g(d)(pages(d, m, k, e))(groups(d, m, k, e))))

def enough(+w: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +tr: Sn.Session.Trace, +m: Word(64n), +k: Word(16n),
  h: Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome}>) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == S.Size{m, k} : S.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  (+f, g) = h
  (f, +d => +e => o => same(Run(f, w, i, rs, d), tr, g(d)(pages(d, m, k, e))(groups(d, m, k, e))(o)))

def fine.size(+w: Bytes(), +p: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, s: S.Size, b: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Old(Run(f, w, i, rs, d), tr)>,
  e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}) -> Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == s : S.Size} -> New(Run(f, w, i, rs, d), tr)>:
  match s:
    case S.Size{+m, +k}: fine(w, i, rs, tr, m, k, b(i)(rs)(ns)(tr)(m)(k)(e))

def enough.size(+w: Bytes(), +p: Bytes(), +i: Bytes(), +rs: List<&2, Bytes()>, +ns: List<&2, Nat>, +tr: Sn.Session.Trace, s: S.Size, c: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    {Nat.is_le(L.Spirv.need(p, i, rs, ns), Sv.Spirv.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome}>,
  e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}, big: {S.Size.is_enough(p, i, rs, ns, s) == True{} : Bool}) ->
  Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {S.Size.of(d) == s : S.Size} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == T.Outcome.of(tr) : Oc.Outcome}>:
  match s big:
    case S.Size{+m, +k} big: enough(w, i, rs, tr, m, k, c(i)(rs)(ns)(tr)(m)(k)(e)(big))

def new.fine(+w: Bytes(), +p: Bytes(), b: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Old(Run(f, w, i, rs, d), tr)>) ->
  T.NoOtherFailure(Sv.Spirv.Driver, S.Size, d => S.Size.of(d), o => S.Outcome.is_limit(o), f => i => rs => d => Run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +s => e => fine.size(w, p, i, rs, ns, tr, s, b, e)

def new.enough(+w: Bytes(), +p: Bytes(), c: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    {Nat.is_le(L.Spirv.need(p, i, rs, ns), Sv.Spirv.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome}>) ->
  T.EnoughMemory(Sv.Spirv.Driver, S.Size, d => S.Size.of(d), d => Sv.Spirv.Driver.is_open(d), q => i => rs => ns => m => S.Size.is_enough(q, i, rs, ns, m), f => i => rs => d => Run(f, w, i, rs, d), p):
  +i => +rs => +ns => +tr => +s => e => big => enough.size(w, p, i, rs, ns, tr, s, c, e, big)

# LAW: the four laws of main, for a program w, give right of SPIR-V for it
def spirv(+w: Bytes(), +p: Bytes(),
  a: @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Sv.Spirv.Driver -> @+tr: Sn.Session.Trace -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome} ->
    Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>,
  b: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> Old(Run(f, w, i, rs, d), tr)>,
  c: @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+ns: List<&2, Nat> -> @+tr: Sn.Session.Trace -> @+m: Word(64n) -> @+k: Word(16n) -> {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
    {Nat.is_le(L.Spirv.need(p, i, rs, ns), Sv.Spirv.memory(m)) == True{} : Bool} ->
    Sigma<Nat, f => @+d: Sv.Spirv.Driver -> {Sv.Spirv.Driver.pages(d) == m : Word(64n)} -> {Sv.Spirv.Driver.groups(d) == k : Word(16n)} -> {Sv.Spirv.Driver.is_open(d) == True{} : Bool} -> {Run(f, w, i, rs, d) == L.Outcome.of(tr) : Oc.Outcome}>,
  z: @+f: Nat -> @+i: Bytes() -> @+rs: List<&2, Bytes()> -> @+d: Sv.Spirv.Driver -> {Run(f, w, i, rs, d) != Oc.Outcome.unsupported{} : Oc.Outcome}) -> S.Right(w, p):
  (+f => +i => +rs => +d => +tr => e => a(f)(i)(rs)(d)(tr)(Equal.trans(Oc.Outcome, Run(f, w, i, rs, d), T.Outcome.of(tr), L.Outcome.of(tr), e, shows(tr))),
    (new.fine(w, p, b), (new.enough(w, p, c), z)))

# LAW: so the four laws, as they stand in main, give right of what the compiler makes, for every n and p
def spirv.all(+n: Nat, +p: Bytes()) -> S.Right(C.Bytes.build(n, p), p):
  spirv(C.Bytes.build(n, p), p, +f => +i => +rs => +d => +tr => e => L.no_wrong_trace(n, f, p, i, rs, d, tr, e),
    +i => +rs => +ns => +tr => +m => +k => e => L.no_other_failure(n, p, i, rs, ns, tr, m, k, e),
    +i => +rs => +ns => +tr => +m => +k => e => big => L.enough_memory(n, p, i, rs, ns, tr, m, k, e, big),
    +f => +i => +rs => +d => L.in_subset(n, f, p, i, rs, d))
