# The turn in which the first lane begins to look: what its kind says
# ===================================================================
#
# FACT kind: when L.Deed.of(n, x) is learns, and the first lane has to look (Late.var is 2), then the instruction is one of the three jumps, there is no guard (Sp is 1), it is a jump with a frame and none of a collection, and
# a turn is left. So all premises of lanes_learn_turn.bend that speak of the instruction are there, but one: the frame may be the bottom one (Bottom).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/num.bend as N
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/passes_code.bend as P
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_joins.bend as Jo
import ./lanes_lane.bend as L
import ./lanes_turn_last.bend as Tl
import ./lanes_learn_before.bend as Bf
import ./lanes_learn_turn.bend as Lt
import ./lanes_last_jump.bend as Lj
import ./lanes_learn_begins.bend as Lb
import ../../Machine/proofs/group_turn.bend as Gt

def Vals() -> Data:
  List<&2, U32>

# Kinds that are not this one
# ---------------------------

def Not(q: L.Deed) -> Data:
  match q:
    case L.Deed.learns{}:
      Empty
    case _:
      Unit

def pick(b: Bool, a: L.Deed, c: L.Deed, h: Not(a), g: Not(c)) -> Not(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      h
    case False{}:
      g

def Learns(q: L.Deed) -> Data:
  {q == L.Deed.learns{} : L.Deed}

def is.not(-A: Data, +q: L.Deed, h: Not(q), +e: Learns(q)) -> A:
  Empty.absurd(A, (%e : Not(_); h))

# a question whose yes is another kind
def no(b: Bool, +a: L.Deed, +c: L.Deed, h: Not(a), e: Learns(L.Deed.pick(b, a, c))) -> Learns(c):
  match b:
    case True{}:
      is.not(Learns(c), a, h, e)
    case False{}:
      e

# a question whose no is another kind
def yes(b: Bool, +a: L.Deed, +c: L.Deed, h: Not(c), e: Learns(L.Deed.pick(b, a, c))) -> Gc.And({b == True{} : Bool}, Learns(a)):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      is.not(Gc.And({False{} == True{} : Bool}, Learns(a)), c, h, e)

# The questions of a jump
# -----------------------

def frame(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.frame(n, x, y)):
  +b1 = L.Is(G.V(G.Join()), n, x)
  +c1 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})
  +c2 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, c1)
  +c3 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), c2, L.Deed.calls{})
  +d1 = L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})
  +d2 = L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, d1)
  +d3 = L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, d2)
  pick(L.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x), L.Deed.pick(b1, L.Deed.skips{}, c3), L.Deed.pick(b1, d3, L.Deed.notes{}),
    pick(b1, L.Deed.skips{}, c3, Unit{}, pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), c2, L.Deed.calls{}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, c1, Unit{},
      pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}, pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, Unit{}, Unit{}), Unit{})), Unit{})),
    pick(b1, d3, L.Deed.notes{}, pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, d2, Unit{}, pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, d1, Unit{}, pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, Unit{}, Unit{}))), Unit{}))

def jump(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.jump(n, x, y)):
  +c1 = L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})
  +c2 = L.Deed.pick(L.Is(Tl.Bottoms(), n, x) && L.Is(Tl.Returns(), n, x), L.Deed.last{}, c1)
  pick(L.Is(Tl.Collects(), n, x), L.Deed.collected{}, c2, Unit{}, pick(L.Is(Tl.Bottoms(), n, x) && L.Is(Tl.Returns(), n, x), L.Deed.last{}, c1, Unit{}, pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, frame(n, x, y), Unit{})))

def Looks(+n: U32, +y: Me.St) -> Data:
  {L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y) == True{} : Bool}

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  match h:
    case Tuple{a, _}:
      a

def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, e: Learns(L.Deed.after(n, x, y, z))) -> Looks(n, y):
  +b1 = L.Is(Tl.On(), n, z) && L.Is(G.Due(), n, z)
  +b2 = L.Is(Tl.On(), n, z) && L.Is(G.Soon(), n, z)
  +b3 = L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y)
  +b4 = L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y))
  +w = L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{})
  +c3 = L.Deed.pick(b4, L.Deed.lates{}, L.Deed.jump(n, x, y))
  +c2 = L.Deed.pick(b3, L.Deed.learns{}, c3)
  fst(Looks(n, y), Learns(L.Deed.learns{}), yes(b3, L.Deed.learns{}, c3, pick(b4, L.Deed.lates{}, L.Deed.jump(n, x, y), Unit{}, jump(n, x, y)), no(b2, w, c2, pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, Unit{}, Unit{}), no(b1, L.Deed.halts{}, L.Deed.pick(b2, w, c2), Unit{}, e))))

# x: after the operation
def Marked.says(+n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(G.Safe(), n, x) == True{} : Bool}, Looks(n, Tl.Begun(n, x)))

def safe(+n: U32, +x: Me.St, h: Gc.And({L.Is(G.Safe(), n, x) == True{} : Bool}, Learns(L.Deed.keyed(n, Tl.Keyed(n, x), Tl.Begun(n, x))))) -> Marked.says(n, x):
  match h:
    case Tuple{a, b}:
      (a, after(n, Tl.Keyed(n, x), Tl.Begun(n, x), Tl.Done(n, Tl.Begun(n, x)), b))

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  match h:
    case Tuple{_, b}:
      b

def marked(+n: U32, +x: Me.St, e: Learns(L.Deed.marked(n, x))) -> Marked.says(n, x):
  safe(n, x, yes(L.Is(G.Safe(), n, x), L.Deed.keyed(n, Tl.Keyed(n, x), Tl.Begun(n, x)), L.Deed.inner{}, Unit{}, snd({L.Is(G.V(G.Goes()), n, x) == True{} : Bool}, Learns(L.Deed.jumps(n, x)), yes(L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, Unit{}, e))))

# The operation
# -------------

def Says(+w: Lt.Way, +n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(L.Op.exp(Lt.Op(w)), n, x) == True{} : Bool}, Marked.says(n, Tl.Opened(Lt.Op(w), n, x)))

def others(+n: U32, +x: Me.St) -> Not(Tl.Others(n, x)):
  +d1 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})
  +a1 = L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{})
  +d2 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), a1, d1)
  +d3 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, d2)
  +d4 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, d3)
  pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, d4, Unit{}, pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, d3, Unit{}, pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, d2, Unit{},
    pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), a1, d1, pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, Unit{}, Unit{}), pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}, Unit{}, Unit{})))))

def By(+w: Lt.Way, +n: U32, +x: Me.St, +c: L.Deed) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Lt.Op(w)), n, x), L.Deed.marked(n, Tl.Opened(Lt.Op(w), n, x)), c)

def One(+n: U32, +x: Me.St) -> Data:
  Hp.Ex(Lt.Way, w => Says(w, n, x))

def by(b: Bool, +w: Lt.Way, +n: U32, +x: Me.St, +c: L.Deed, +eb: {L.Is(L.Op.exp(Lt.Op(w)), n, x) == b : Bool}, e: Learns(L.Deed.pick(b, L.Deed.marked(n, Tl.Opened(Lt.Op(w), n, x)), c)), k: Learns(c) -> One(n, x)) -> One(n, x):
  match b:
    case True{}:
      (w, (eb, marked(n, Tl.Opened(Lt.Op(w), n, x), e)))
    case False{}:
      k(e)

def op(+n: U32, +x: Me.St, e: Learns(L.Deed.op(n, x))) -> One(n, x):
  by(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), Lt.Way.one{}, n, x, By(Lt.Way.two{}, n, x, By(Lt.Way.goto{}, n, x, Tl.Others(n, x))), {==}, e, e1 =>
    by(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), Lt.Way.two{}, n, x, By(Lt.Way.goto{}, n, x, Tl.Others(n, x)), {==}, e1, e2 =>
      by(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), Lt.Way.goto{}, n, x, Tl.Others(n, x), {==}, e2, +e3 => is.not(One(n, x), Tl.Others(n, x), others(n, x), e3))))

def came(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, e: Learns(L.Deed.ran(n, m))) -> Learns(L.Deed.op(n, L.From(m, x))):
  match m:
    case None{}:
      is.not(Learns(L.Deed.op(n, x)), L.Deed.plain{}, Unit{}, e)
    case Some{+y}:
      e

def seen(+n: U32, +x: Me.St, e: Learns(L.Deed.of(n, x))) -> One(n, Tl.Fetched(n, x)):
  op(n, Tl.Fetched(n, x), came(n, x, L.Does(L.Fetch.code(), n, x), no(L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), Unit{}, e)))

# The run of the operation
# ------------------------
# It has to do with forks, as the lane has to look: so it only sets Goes.

def Opens(+w: Lt.Way, +xs: Vals(), +y: Mm.Buffers) -> Data:
  Hp.Ex(U32, g => Gc.And(Gt.Runs(G.Group.op(Lt.Op(w)), 0, 0, xs, y, Me.With(U32, xs, G.Goes(), 0, g), y), {U32.is_eq(g, 0) == False{} : Bool}))

def opens(w: Lt.Way, +xs: Vals(), +y: Mm.Buffers, +r: Le.Room(xs), +n: U32, +hn: S.Vars.has(xs, G.Vars(), n), +hq: S.Vars.has(xs, G.Late.var(), 2), +t: Le.There(xs, G.Goes())) -> Opens(w, xs, y):
  match w:
    case Lt.Way.one{}:
      Lt.marked.of(Ma.X(), Ma.XHi(), G.K(0), Ma.Op.jump_one{}, 0, xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.XHi()))), t, +g => Lt.frame.of(Ma.XHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.XHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.XHi(), T.D(xs, Ma.XHi()), r, {==}, Lt.goes(xs, g), T.held(xs, Ma.XHi(), r, {==}))), Lt.marks(G.K(0), xs, y, r, n, hn, hq, {==}))
    case Lt.Way.two{}:
      Lt.marked.of(Ma.Y(), Ma.YHi(), G.K(0), Ma.Op.jump_two{}, 0, xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.YHi()))), t, +g => Lt.frame.of(Ma.YHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.YHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.YHi(), T.D(xs, Ma.YHi()), r, {==}, Lt.goes(xs, g), T.held(xs, Ma.YHi(), r, {==}))), Lt.marks(G.K(0), xs, y, r, n, hn, hq, {==}))
    case Lt.Way.goto{}:
      Lt.marked.of(Ma.Y(), Ma.YHi(), Lt.Goto.also(), Ma.Op.goto_one{}, 0, xs, y, Me.Bit(J.Jump.is_frame(T.D(xs, Ma.YHi()))), t, +g => Lt.frame.of(Ma.YHi(), Me.With(U32, xs, G.Goes(), 0, g), y, T.D(xs, Ma.YHi()), T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.YHi(), T.D(xs, Ma.YHi()), r, {==}, Lt.goes(xs, g), T.held(xs, Ma.YHi(), r, {==}))), Lt.marks(Lt.Goto.also(), xs, y, r, n, hn, hq, {==}))

def op.local(w: Lt.Way) -> Sc.Yes(Sc.Code.is_local(G.Group.op(Lt.Op(w)))):
  match w:
    case Lt.Way.one{}:
      {==}
    case Lt.Way.two{}:
      {==}
    case Lt.Way.goto{}:
      {==}

# Before
# ------

def has(+x: Me.St, +i: U32, +l: Tl.Long(x), +ok: Le.Yes(Le.Ok(i))) -> L.Var(x, i, Tl.D(x, i)):
  Tl.has(x, i, l, ok)

# a question that compares a variable with a number
def value.is(+i: U32, +k: U32, +n: U32, +x: Me.St, +a: U32, +l: Tl.Long(x), +h: L.Var(x, i, a), q: {L.Is(Ma.Eq(G.V(i), G.K(k)), n, x) == True{} : Bool}) -> L.Var(x, i, k):
  %Q.eq.of(a, k, Tl.is.true(Ma.Eq(G.V(i), G.K(k)), n, x, U32.is_eq(a, k), l, Tl.eq.val(G.V(i), k, n, x, a, h), q)) : L.Var(x, i, _)
  h

def none(-Q: Data, +y: Me.St, h0: L.Var(y, G.Stage(), 0), h: L.Var(y, G.Stage(), 12)) -> Q:
  K.ft(Q, Equal.cong(Maybe<&2, U32>, Bool, z => U32.is_eq(Maybe.default(&2, U32, z, 0), 0), Some{0}, Some{12}, Equal.trans(Maybe<&2, U32>, Some{0}, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{12}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(y), G.Stage(), 0), Some{0}, h0), h)))

# the lane is at the stage 12 after Before, so Before had an end
def ran(e: Maybe<&2, Me.St>, +y: Me.St, h0: L.Var(y, G.Stage(), 0), h: L.Var(L.From(e, y), G.Stage(), 12)) -> Hp.Ex(Me.St, s => Gc.And({e == Some{s} : Maybe<&2, Me.St>}, Bf.At12(C.St.vs(s)))):
  match e:
    case None{}:
      none(Hp.Ex(Me.St, s => Gc.And({None{} == Some{s} : Maybe<&2, Me.St>}, Bf.At12(C.St.vs(s)))), y, h0, h)
    case Some{+s}:
      (s, ({==}, h))

# ys: the variables after the operation
def before(+n: U32, +ys: Vals(), +m: Mm.Buffers, +s: Me.St, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +q: U32, +k: U32, +long: {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +sp: S.Vars.has(ys, Ma.Sp(), 1), h: Bf.Ready(ys, c, xl, xh, yl, yh, d, q, k),
  run: {L.Does(L.Before.code(), n, Me.St{ys, m}) == Some{s} : Maybe<&2, Me.St>}, t: Bf.At12(C.St.vs(s))) -> Bf.Three(Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)), J.Jump.word(c, xh, yh), q, k):
  ((+h1, (+h2, (+h3, (+h4, +h5)))), (+h6, (+h7, (+h8, +h9)))) = h
  +r = {T.room(ys, long) : Le.Room(ys)}
  +zs = {Lj.Start(ys) : Vals()}
  +js = {[G.Taken(), G.Goes()] : Vals()}
  +st = {Lb.start(ys) : J.Sets(ys, zs, js)}
  Bf.inv(n, zs, m, s, c, xl, xh, yl, yh, d, q, k, T.room(zs, Jo.long.sets(ys, zs, js, long, st)),
    ((T.sets.stay(ys, zs, js, Ma.Code(), c, r, {==}, st, h1), (T.sets.stay(ys, zs, js, Ma.XL(), xl, r, {==}, st, h2), (T.sets.stay(ys, zs, js, Ma.XHi(), xh, r, {==}, st, h3), (T.sets.stay(ys, zs, js, Ma.YL(), yl, r, {==}, st, h4), T.sets.stay(ys, zs, js, Ma.YHi(), yh, r, {==}, st, h5))))),
      (T.sets.stay(ys, zs, js, Ma.PD(), d, r, {==}, st, h6), (T.sets.stay(ys, zs, js, G.Late.var(), q, r, {==}, st, h7), (T.sets.stay(ys, zs, js, Ma.Left(), k, r, {==}, st, h8), T.sets.stay(ys, zs, js, G.Stage(), 0, r, {==}, st, h9))))),
    Bf.take(G.Safe(), G.Group.slice(G.Before()), Ma.End(), n, zs, m, s, 1, Bf.ev(Sh.Bin.eq{}, G.V(Ma.Sp()), G.K(1), n, zs, m, 1, 1, 1, T.sets.stay(ys, zs, js, Ma.Sp(), 1, r, {==}, st, sp), {==}, {==}), {==}, run), t)

# FACT
# ----

# xs: the variables behind the head of the turn; p: where the instruction is
def Looked(+xs: Vals()) -> Data:
  Hp.Ex(Lt.Way, w => Gc.And({U32.and(T.D(xs, Ma.Code()), 127) == Lt.Num(w) : U32}, Gc.And(S.Vars.has(xs, Ma.Sp(), 1),
    Bf.Three(Bool.and(J.Jump.is_goto(T.D(xs, Ma.Code())), U32.is_eq(T.D(xs, Ma.XHi()), 1920)), J.Jump.word(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi())), 2, T.D(xs, Ma.Left())))))

# y: the lane after the operation
def Goal(+c: U32, +xh: U32, +yh: U32, +k: U32) -> Data:
  Bf.Three(Bool.and(J.Jump.is_goto(c), U32.is_eq(xh, 1920)), J.Jump.word(c, xh, yh), 2, k)

def Ready.of(+xs: Vals()) -> Data:
  Bf.Ready(xs, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left()))

def ready.of(+xs: Vals(), +r: Le.Room(xs), +hq: S.Vars.has(xs, G.Late.var(), 2), +h0: S.Vars.has(xs, G.Stage(), 0)) -> Ready.of(xs):
  ((T.held(xs, Ma.Code(), r, {==}), (T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.XHi(), r, {==}), (T.held(xs, Ma.YL(), r, {==}), T.held(xs, Ma.YHi(), r, {==}))))), (T.held(xs, Ma.PD(), r, {==}), (hq, (T.held(xs, Ma.Left(), r, {==}), h0))))

def ready.goes(+xs: Vals(), +g: U32, +r: Le.Room(xs), h: Ready.of(xs)) -> Bf.Ready(Me.With(U32, xs, G.Goes(), 0, g), T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left())):
  ((h1, (h2, (h3, (h4, h5)))), (h6, (h7, (h8, h9)))) = h
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : Vals()}
  +js = {[G.Goes()] : Vals()}
  +s = {Lt.goes(xs, g) : J.Sets(xs, ys, js)}
  ((T.sets.stay(xs, ys, js, Ma.Code(), T.D(xs, Ma.Code()), r, {==}, s, h1), (T.sets.stay(xs, ys, js, Ma.XL(), T.D(xs, Ma.XL()), r, {==}, s, h2), (T.sets.stay(xs, ys, js, Ma.XHi(), T.D(xs, Ma.XHi()), r, {==}, s, h3), (T.sets.stay(xs, ys, js, Ma.YL(), T.D(xs, Ma.YL()), r, {==}, s, h4), T.sets.stay(xs, ys, js, Ma.YHi(), T.D(xs, Ma.YHi()), r, {==}, s, h5))))),
    (T.sets.stay(xs, ys, js, Ma.PD(), T.D(xs, Ma.PD()), r, {==}, s, h6), (T.sets.stay(xs, ys, js, G.Late.var(), 2, r, {==}, s, h7), (T.sets.stay(xs, ys, js, Ma.Left(), T.D(xs, Ma.Left()), r, {==}, s, h8), T.sets.stay(xs, ys, js, G.Stage(), 0, r, {==}, s, h9)))))

def ended(+n: U32, +ys: Vals(), +m: Mm.Buffers, +xs: Vals(), +long: {List.length(&2, U32, ys) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +sp: S.Vars.has(ys, Ma.Sp(), 1), +rd: Bf.Ready(ys, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left())),
  e: Hp.Ex(Me.St, s => Gc.And({L.Does(L.Before.code(), n, Me.St{ys, m}) == Some{s} : Maybe<&2, Me.St>}, Bf.At12(C.St.vs(s))))) -> Goal(T.D(xs, Ma.Code()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YHi()), T.D(xs, Ma.Left())):
  (+s, (run, t)) = e
  before(n, ys, m, s, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left()), long, sp, rd, run, t)

def stage(+vs: Vals(), +a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +q: U32, +k: U32, h: Bf.Ready(vs, a, b, c, d, e, f, q, k)) -> S.Vars.has(vs, G.Stage(), 0):
  (_, (_, (_, (_, x)))) = h
  x

def kind.of(+w: Lt.Way, +n: U32, +xs: Vals(), +ys: Vals(), +m0: Mm.Buffers, +m: Mm.Buffers, +g: U32, +r: Le.Room(xs), +ey: {Me.With(U32, xs, G.Goes(), 0, g) == ys : Vals()}, +lx: Tl.Long(Me.St{xs, m0}), +long: Tl.Long(Me.St{ys, m}), +rd: Ready.of(xs), +o: {L.Is(L.Op.exp(Lt.Op(w)), n, Me.St{xs, m0}) == True{} : Bool}, h: Marked.says(n, Me.St{ys, m})) -> Looked(xs):
  match h:
    case Tuple{+a, +b}:
      +y = {Me.St{ys, m} : Me.St}
      +ry = {(%ey : Bf.Ready(_, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left())); ready.goes(xs, g, r, rd)) : Bf.Ready(ys, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left()))}
      +sa = T.D(xs, Ma.Sp())
      +sy = {(%ey : S.Vars.has(_, Ma.Sp(), sa); T.sets.stay(xs, Me.With(U32, xs, G.Goes(), 0, g), [G.Goes()], Ma.Sp(), sa, r, {==}, Lt.goes(xs, g), T.held(xs, Ma.Sp(), r, {==}))) : S.Vars.has(ys, Ma.Sp(), sa)}
      +e1 = {Q.eq.of(sa, 1, Tl.is.true(G.Safe(), n, y, U32.is_eq(sa, 1), long, Tl.eq.val(G.V(Ma.Sp()), 1, n, y, sa, sy), a)) : {sa == 1 : U32}}
      +hz = {value.is(G.Stage(), 12, n, Tl.Begun(n, y), Tl.D(Tl.Begun(n, y), G.Stage()), Tl.len(L.Before.code(), n, y, long), has(Tl.Begun(n, y), G.Stage(), Tl.len(L.Before.code(), n, y, long), {==}), b) : L.Var(Tl.Begun(n, y), G.Stage(), 12)}
      (w, (Q.eq.of(U32.and(T.D(xs, Ma.Code()), 127), Lt.Num(w), Tl.op.is(Lt.Op(w), n, Me.St{xs, m0}, lx, o)), ((%e1 : S.Vars.has(xs, Ma.Sp(), _); T.held(xs, Ma.Sp(), r, {==})),
        ended(n, ys, m, xs, long, (%e1 : S.Vars.has(ys, Ma.Sp(), _); sy), ry, ran(L.Does(L.Before.code(), n, y), y, stage(ys, T.D(xs, Ma.Code()), T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), 2, T.D(xs, Ma.Left()), ry), hz)))))

# the operation, on the slice
def opened(+w: Lt.Way, +n: U32, +xs: Vals(), +cs: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +g: U32, +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +rd: Ready.of(xs), +o: {L.Is(L.Op.exp(Lt.Op(w)), n, Me.St{xs, cs}) == True{} : Bool}, h: Marked.says(n, Tl.Opened(Lt.Op(w), n, Me.St{xs, cs})),
  e: Sc.Ends(L.Does(G.Group.op(Lt.Op(w)), n, Me.St{xs, cs}), start, size, cs, Me.With(U32, xs, G.Goes(), 0, g), v, q)) -> Looked(xs):
  (+m, (+run, _)) = e
  +ys = {Me.With(U32, xs, G.Goes(), 0, g) : Vals()}
  kind.of(w, n, xs, ys, cs, m, g, T.room(xs, long), {==}, long, Jo.long.sets(xs, ys, [G.Goes()], long, Lt.goes(xs, g)), rd, o, (%run : Marked.says(n, L.From(_, Me.St{xs, cs})); h))

def operated(+w: Lt.Way, +n: U32, +xs: Vals(), +cs: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(xs, start), +vw: Sc.View(v, cs, start, size), +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +rd: Ready.of(xs), +o: {L.Is(L.Op.exp(Lt.Op(w)), n, Me.St{xs, cs}) == True{} : Bool}, h: Marked.says(n, Tl.Opened(Lt.Op(w), n, Me.St{xs, cs})),
  e: Opens(w, xs, v)) -> Looked(xs):
  (+g, (r, _)) = e
  opened(w, n, xs, cs, v, start, size, q, g, long, rd, o, h, Sc.slice(G.Group.op(Lt.Op(w)), n, 0, 0, 0, xs, v, cs, start, size, Me.With(U32, xs, G.Goes(), 0, g), v, q, fs, op.local(w), hb, vw, r))

def fetched(+n: U32, +xs: Vals(), +cs: Mm.Buffers, +v: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +ln: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(xs, start), +vw: Sc.View(v, cs, start, size), +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hn: S.Vars.has(xs, G.Vars(), ln), +hq: S.Vars.has(xs, G.Late.var(), 2), +h0: S.Vars.has(xs, G.Stage(), 0),
  e: One(n, Me.St{xs, cs})) -> Looked(xs):
  (+w, (o, h)) = e
  +r = {T.room(xs, long) : Le.Room(xs)}
  operated(w, n, xs, cs, v, start, size, q, fs, hb, vw, long, ready.of(xs, r, hq, h0), o, h, opens(w, xs, v, r, ln, hn, hq, Le.there(xs, G.Goes(), r, {==})))

def headed(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +v: Mm.Buffers, +start: U32, +size: Nat, +q: U32, +ln: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hn: S.Vars.has(xs, G.Vars(), ln), +hq: S.Vars.has(xs, G.Late.var(), 2), +h0: S.Vars.has(xs, G.Stage(), 0),
  h: One(n, Tl.Fetched(n, Me.St{vs, bs})), e: Sc.Ends(L.Does(L.Fetch.code(), n, Me.St{vs, bs}), start, size, bs, xs, v, q)) -> Looked(xs):
  (+cs, (+run, (vw, (hb, _)))) = e
  fetched(n, xs, cs, v, start, size, q, ln, fs, hb, vw, long, hn, hq, h0, (%run : One(n, L.From(_, Me.St{vs, bs})); h))

# FACT. vs, bs: the lane before the turn, v: the view of its slice, xs: its variables behind the head of the turn; ln: how many lanes take part
def kind(+n: U32, +vs: Vals(), +bs: Mm.Buffers, +xs: Vals(), +v: Mm.Buffers, +start: U32, +size: Nat, +ln: U32, +fs: Sc.Yes(N.fits(Nu.n32(), size)), +hb: Sc.Based(vs, start), +vw: Sc.View(v, bs, start, size), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v),
  +long: {List.length(&2, U32, xs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +hn: S.Vars.has(xs, G.Vars(), ln), +hq: S.Vars.has(xs, G.Late.var(), 2), +h0: S.Vars.has(xs, G.Stage(), 0), e: Learns(L.Deed.of(n, Me.St{vs, bs}))) -> Looked(xs):
  headed(n, vs, bs, xs, v, start, size, 0, ln, fs, long, hn, hq, h0, seen(n, Me.St{vs, bs}, e), Sc.slice(L.Fetch.code(), n, 0, 0, 0, vs, v, bs, start, size, xs, v, 0, fs, {==}, hb, vw, head))
