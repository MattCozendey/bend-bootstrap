# The module of the coordinator says what the steps say
# =====================================================
#
# ship_right.bend asks for Same: the module says what the steps say to the inputs that it answers. LEMMA same: this holds for the module that our builder makes
# of a book p, when Eval of p says it (Speaks). LEMMA quiet: with enough fuel the module does not stop for want of it, when Eval of p gives a trace (Answers).
# So all that is left is about Eval of the book of src/coordinator.bend, and nothing about WASM.
#
# Turns: the coordinator of src/coordinator.bend answers so many inputs and then gives no result, but the steps go on. So for longer runs Speaks would be false.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Session/impl.bend as Sn
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../Wasm/spec.bend as Ws
import ../../Wasm/Model/impl.bend as W
import ../../Spirv/Model/impl.bend as Ss0
import ../Model/host.bend as Hs
import ../steps.bend as St
import ../low.bend as Lo
import ../top.bend as Tp
import ../Model/raw.bend as Raw
import ../Model/follows.bend as F
import ../Model/module.bend as Mo
import ../Model/shipped.bend as Sh
import ../Model/target.bend as Tg
import ../instances.bend as I
import ../right.bend as R
import ./right_facts.bend as Rf
import ./right_top.bend as To
import ./ship_right.bend as S

def Bs() -> Data:
  List<&2, T.Bytes()>

def Turns() -> Nat:
  U32.to_nat(4294967295)

def Few(+as: Bs()) -> Data:
  {Nat.is_le(Rf.Len(as), Turns()) == True{} : Bool}

# What is asked of the book of the coordinator
# --------------------------------------------

# a trace of Eval says what the steps say
def Speaks(+p: T.Bytes()) -> Type:
  @+a: T.Bytes() -> @+as: Bs() -> @+tr: Sn.Session.Trace -> Few(Con{a, as}) -> Rf.Gives(p, a, as, tr) -> {Sh.steps(Con{a, as}) == Sh.words(T.Outcome.of(tr)) : List<&2, F.Said>}

# and Eval gives one
def Answers(+p: T.Bytes()) -> Type:
  @+a: T.Bytes() -> @+as: Bs() -> Few(Con{a, as}) -> Sigma<Sn.Session.Trace, tr => Rf.Gives(p, a, as, tr)>

# The turns of the steps, for the proof of the two (handover/trusted-pair.txt)
# ----------------------------------------------------------------------------

# a request with operations, and the steps go on. Or an empty request, and the next turn is the result bs
def Turn(+p: Hs.Pulse<St.State>) -> Type:
  Either<Sigma<Lo.Low<Tp.Top>, t => Sigma<Word(8n), x => Sigma<T.Bytes(), xs => {p == Hs.Pulse.reply{St.State.runs{t}, Con{x, xs}} : Hs.Pulse<St.State>}>>>,
    Sigma<T.Bytes(), bs => {p == Hs.Pulse.reply{St.State.ends{bs}, Nil{}} : Hs.Pulse<St.State>}>>

def ends(+bs: T.Bytes()) -> Turn(Hs.Pulse.reply{St.State.ends{bs}, Nil{}}):
  Inr{(bs, {==})}

def is_some(q: T.Bytes()) -> Bool:
  match q:
    case Nil{}: False{}
    case Con{_, _}: True{}

def goes(+t: Lo.Low<Tp.Top>, q: T.Bytes(), h: {is_some(q) == True{} : Bool}) -> Turn(Hs.Pulse.reply{St.State.runs{t}, q}):
  match q:
    case Nil{}: K.ff(Turn(Hs.Pulse.reply{St.State.runs{t}, Nil{}}), h)
    case Con{+x, +xs}: Inl{(t, (x, (xs, {==})))}

def turn.of(p: Hs.Pulse<Lo.Low<Tp.Top>>) -> Turn(St.told(p)):
  match p:
    case Hs.Pulse.reply{+t, Con{+x, +xs}}: Inl{(t, (x, (xs, {==})))}
    case Hs.Pulse.reply{+t, Nil{}}: goes(t, Lo.Numbers.write([0n, 0n, 0n, 2n], Nil{}), {==})
    case Hs.Pulse.end{_, Oc.Outcome.halt{_, +bs}}: ends(bs)
    case Hs.Pulse.end{_, Oc.Outcome.yield{_}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.out_of_memory{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.out_of_stack{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.refused{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.no_result{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.unsupported{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.trap{}}: ends(Nil{})
    case Hs.Pulse.end{_, Oc.Outcome.not_done{}}: ends(Nil{})

# LEMMA: the steps start in runs, and only an empty request leads to ends. So the first turn is no end, and an end comes only after an empty request
def turn(+t: Lo.Low<Tp.Top>, +a: T.Bytes()) -> Turn(St.step(St.State.runs{t}, a)):
  turn.of(Lo.Low.step(~Tp.Top, ~Tp.Top.next, t, a))

# Same
# ----

def said.of(+p: T.Bytes(), +a: T.Bytes(), +as: Bs(), +tr: Sn.Session.Trace, few: Few(Con{a, as}), h: Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, a, as, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>, speaks: Speaks(p)) ->
  {Sh.steps(Con{a, as}) == Sh.words(T.Outcome.of(tr)) : List<&2, F.Said>}:
  (+ns, +g) = h
  speaks(a)(as)(tr)(few)((ns, g))

def Ran(+p: T.Bytes(), +a: T.Bytes(), +as: Bs(), +o: Oc.Outcome) -> Type:
  @+tr: Sn.Session.Trace -> {o == T.Outcome.of(tr) : Oc.Outcome} -> Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, a, as, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def said(o: Oc.Outcome, +p: T.Bytes(), +a: T.Bytes(), +as: Bs(), few: Few(Con{a, as}), tr1: {Sh.is_trace(o) == True{} : Bool}, wrong: Ran(p, a, as, o), speaks: Speaks(p)) -> {Sh.steps(Con{a, as}) == Sh.words(o) : List<&2, F.Said>}:
  match o:
    case Oc.Outcome.halt{+qs, +bs}: said.of(p, a, as, Sn.Session.Trace.halt{qs, bs}, few, wrong(Sn.Session.Trace.halt{qs, bs})({==}), speaks)
    case Oc.Outcome.yield{+qs}: said.of(p, a, as, Sn.Session.Trace.yield{qs}, few, wrong(Sn.Session.Trace.yield{qs})({==}), speaks)
    case Oc.Outcome.out_of_memory{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.out_of_memory{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.out_of_stack{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.out_of_stack{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.refused{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.refused{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.no_result{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.no_result{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.unsupported{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.unsupported{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.trap{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.trap{}) : List<&2, F.Said>}, tr1)
    case Oc.Outcome.not_done{}: K.ff({Sh.steps(Con{a, as}) == Sh.words(Oc.Outcome.not_done{}) : List<&2, F.Said>}, tr1)

# LEMMA
def same(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +g: Nat, +m: Nat, +p: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>,
  +few: Few(Tg.answered(f, Mo.Module.new{g, To.Module(m, p), e}, w, i, rs, S.Drive(~H, ~machine, f, a, b, d))), speaks: Speaks(p)) -> S.Same(~H, ~machine, f, g, To.Module(m, p), e, w, a, b, i, rs, d):
  +x => +xs => +hears =>
    +D = {S.Drive(~H, ~machine, f, a, b, d) : Tg.Driver}
    said(W.Wasm.run_session(g, To.Module(m, p), x, xs, e), p, x, xs, (%hears : Few(_); few), Sh.answers_are_a_trace(Tg.rounds(f), g, To.Module(m, p), e, Tg.plan(f, w, i, rs, D), Tg.Driver.seen(D), x, xs, hears), To.wrong(m, p)(g)(x)(xs)(e), speaks)

# Enough fuel
# -----------

def trace.done(tr: Sn.Session.Trace) -> {Sh.is_done(T.Outcome.of(tr)) == True{} : Bool}:
  match tr:
    case Sn.Session.Trace.halt{_, _}: {==}
    case Sn.Session.Trace.yield{_}: {==}

def limit.done(o: Oc.Outcome, h: {Ws.Outcome.is_limit(o) == True{} : Bool}) -> {Sh.is_done(o) == True{} : Bool}:
  match o:
    case Oc.Outcome.halt{_, _}: {==}
    case Oc.Outcome.yield{_}: {==}
    case Oc.Outcome.out_of_memory{}: {==}
    case Oc.Outcome.out_of_stack{}: {==}
    case Oc.Outcome.refused{}: {==}
    case Oc.Outcome.no_result{}: {==}
    case Oc.Outcome.unsupported{}: {==}
    case Oc.Outcome.trap{}: {==}
    case Oc.Outcome.not_done{}: h

def done.of(+tr: Sn.Session.Trace, +o: Oc.Outcome, h: Either<{o == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(o) == True{} : Bool}>) -> {Sh.is_done(o) == True{} : Bool}:
  match h:
    case Inl{e}: %Equal.sym(Oc.Outcome, o, T.Outcome.of(tr), e) : {Sh.is_done(_) == True{} : Bool}; trace.done(tr)
    case Inr{e}: limit.done(o, e)

def Loud(+f: Nat, +g: Nat, +v: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver) -> Data:
  {Sh.is_done(Tg.stop(f, Mo.Module.new{g, v, e}, w, i, rs, d)) == True{} : Bool}

def Quiet(+f: Nat, +v: T.Bytes(), +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver, +z: Word(64n)) -> Type:
  Sigma<Nat, g => @+e: W.Wasm.Engine -> {Ws.Engine.pages(e) == z : Word(64n)} -> Loud(f, g, v, e, w, i, rs, d)>

def quiet.fuel(+f: Nat, +v: T.Bytes(), +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver, +z: Word(64n), +x: T.Bytes(), +xs: Bs(), +tr: Sn.Session.Trace, +hears: {Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d)) == Con{x, xs} : Bs()},
  h: Sigma<Nat, g => @+e: W.Wasm.Engine -> {Ws.Engine.pages(e) == z : Word(64n)} -> Either<{W.Wasm.run_session(g, v, x, xs, e) == T.Outcome.of(tr) : Oc.Outcome}, {Ws.Outcome.is_limit(W.Wasm.run_session(g, v, x, xs, e)) == True{} : Bool}>>) -> Quiet(f, v, w, i, rs, d, z):
  (+g, r) = h
  (g, +e => ez => Sh.enough_fuel_does_not_stop(Tg.rounds(f), g, v, e, Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d), x, xs, hears, done.of(tr, W.Wasm.run_session(g, v, x, xs, e), r(e)(ez))))

def quiet.trace(+m: Nat, +p: T.Bytes(), +f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver, +z: Word(64n), +x: T.Bytes(), +xs: Bs(), +hears: {Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d)) == Con{x, xs} : Bs()},
  h: Sigma<Sn.Session.Trace, tr => Rf.Gives(p, x, xs, tr)>) -> Quiet(f, To.Module(m, p), w, i, rs, d, z):
  (+tr, h1) = h
  (+ns, +g) = h1
  quiet.fuel(f, To.Module(m, p), w, i, rs, d, z, x, xs, tr, hears, To.failure(m, p)(x)(xs)(ns)(tr)(z)(g))

def quiet.at(as: Bs(), +m: Nat, +p: T.Bytes(), +f: Nat, +w: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: Tg.Driver, +z: Word(64n), +few: Few(as), +hears: {Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d)) == as : Bs()}, answers: Answers(p)) ->
  Quiet(f, To.Module(m, p), w, i, rs, d, z):
  match as:
    case Nil{}: (0n, +e => ez => (%Equal.sym(Bs(), Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, d), Tg.Driver.seen(d)), Nil{}, hears) : {Sh.is_done(F.Cut.last(Sh.says(_, Mo.Module.new{0n, To.Module(m, p), e}))) == True{} : Bool}; {==}))
    case Con{+x, +xs}: quiet.trace(m, p, f, w, i, rs, d, z, x, xs, hears, answers(x)(xs)(few))

# LEMMA: for each run there is a fuel of the module, for all its engines of a size, with which it does not stop for want of fuel
def quiet(~H: Data, ~machine: Nat -> T.Bytes() -> H -> I.X, +f: Nat, +m: Nat, +p: T.Bytes(), +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<H>, +z: Word(64n),
  +few: Few(Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, S.Drive(~H, ~machine, f, a, b, d)), Tg.Driver.seen(S.Drive(~H, ~machine, f, a, b, d)))), answers: Answers(p)) -> Quiet(f, To.Module(m, p), w, i, rs, S.Drive(~H, ~machine, f, a, b, d), z):
  quiet.at(Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, S.Drive(~H, ~machine, f, a, b, d)), Tg.Driver.seen(S.Drive(~H, ~machine, f, a, b, d))), m, p, f, w, i, rs, S.Drive(~H, ~machine, f, a, b, d), z, few, {==}, answers)

# For both pairs, since a template that nothing uses is not checked
# -----------------------------------------------------------------

def wasm.same(+f: Nat, +g: Nat, +m: Nat, +p: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<W.Wasm.Engine>,
  +few: Few(Tg.answered(f, Mo.Module.new{g, To.Module(m, p), e}, w, i, rs, S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d))), speaks: Speaks(p)) -> S.Same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, To.Module(m, p), e, w, a, b, i, rs, d):
  same(~W.Wasm.Engine, ~R.Wasm.machine, f, g, m, p, e, w, a, b, i, rs, d, few, speaks)

def wasm.quiet(+f: Nat, +m: Nat, +p: T.Bytes(), +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<W.Wasm.Engine>, +z: Word(64n),
  +few: Few(Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d)), Tg.Driver.seen(S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d)))), answers: Answers(p)) -> Quiet(f, To.Module(m, p), w, i, rs, S.Drive(~W.Wasm.Engine, ~R.Wasm.machine, f, a, b, d), z):
  quiet(~W.Wasm.Engine, ~R.Wasm.machine, f, m, p, w, a, b, i, rs, d, z, few, answers)

def spirv.same(+f: Nat, +g: Nat, +m: Nat, +p: T.Bytes(), +e: W.Wasm.Engine, +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<Ss0.Spirv.Driver>,
  +few: Few(Tg.answered(f, Mo.Module.new{g, To.Module(m, p), e}, w, i, rs, S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d))), speaks: Speaks(p)) -> S.Same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, To.Module(m, p), e, w, a, b, i, rs, d):
  same(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, g, m, p, e, w, a, b, i, rs, d, few, speaks)

def spirv.quiet(+f: Nat, +m: Nat, +p: T.Bytes(), +w: T.Bytes(), +a: T.Bytes(), +b: T.Bytes(), +i: T.Bytes(), +rs: Bs(), +d: R.Driver<Ss0.Spirv.Driver>, +z: Word(64n),
  +few: Few(Sh.heard(Tg.rounds(f), Tg.plan(f, w, i, rs, S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d)), Tg.Driver.seen(S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d)))), answers: Answers(p)) -> Quiet(f, To.Module(m, p), w, i, rs, S.Drive(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, a, b, d), z):
  quiet(~Ss0.Spirv.Driver, ~R.Spirv.machine, f, m, p, w, a, b, i, rs, d, z, few, answers)
