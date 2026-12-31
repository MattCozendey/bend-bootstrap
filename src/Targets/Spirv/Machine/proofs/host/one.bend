import Base
import ../../../../shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/shared/syntax.bend as Sx
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/lane.bend as Ln
import ../../../Model/shared/dispatch.bend as Ds
import ../../../Model/shared/proofs/alone.bend as Al
import ../../../Model/shared/proofs/order.bend as Od
import ../../../Model/shared/proofs/host.bend as Ho
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/env.bend as E
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../start.bend as St
import ../turn.bend as T
import ../dispatch.bend as D
import ./law.bend as Lw
import ./model.bend as M
import ./cost.bend as Co
import ./settle.bend as Se
import ../../../../../Shared/proofs/nums.bend as Nu

# One dispatch of the host
# ========================

# The steps that a lane may take
# ------------------------------

def mul.le(n: Nat, +a: Nat, +b: Nat, +h: L.Le(a, b)) -> L.Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b)), Co.add.le(a, b, Nat.mul(p, a), h), K.le.mono(b, Nat.mul(p, a), Nat.mul(p, b), mul.le(p, a, b, h)))

def fold(+a: Nat, +c: Nat, +w: Nat, +n: Nat, +x: Nat, +h: L.Le(x, Nat.mul(1n+n, c)), +g: L.Le(Nat.add(a, c), w), +l: L.Le(c, w)) -> L.Le(Nat.add(a, x), Nat.mul(1n+n, w)):
  +y = Nat.mul(n, c)
  K.le.trans(Nat.add(a, x), Nat.add(a, Nat.add(c, y)), Nat.add(w, Nat.mul(n, w)), K.le.mono(a, x, Nat.add(c, y), h),
    (%K.add.assoc(a, c, y) : L.Le(_, Nat.add(w, Nat.mul(n, w)));
      K.le.trans(Nat.add(Nat.add(a, c), y), Nat.add(w, y), Nat.add(w, Nat.mul(n, w)), Co.add.le(Nat.add(a, c), w, y, g), K.le.mono(w, y, Nat.mul(n, w), mul.le(n, c, w, l)))))

def cost.of(+n: Nat, +x: Nat, +y: Nat, +cx: Nat, +cy: Nat,
  ex: {x == cx : Nat}, ey: {y == cy : Nat}, h: L.Le(cx, Nat.mul(1n+n, cy))) -> L.Le(x, Nat.mul(1n+n, y)):
  %Equal.sym(Nat, x, cx, ex) : L.Le(_, Nat.mul(1n+n, y))
  %Equal.sym(Nat, y, cy, ey) : L.Le(cx, Nat.mul(1n+n, _))
  h

def cost(+n: Nat, +j: Nat, +h: L.Le(j, 1n+n)) -> L.Le(T.Cost(j), Nat.mul(1n+n, T.Cost(1n))):
  cost.of(n, T.Cost(j), T.Cost(1n),
    S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), j),
    S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n),
    T.cost.eq(j), T.cost.eq(1n),
    Co.turns(n, j, Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), h))

def single.def(-u: Unit) -> {Lw.Single() == 28n+Nat.add(Nu.n28(), T.Cost(1n)) : Nat}:
  {==}

def add.fifty_six(+c: Nat) -> {28n+Nat.add(Nu.n28(), c) == Nat.add(Nu.n56(), c) : Nat}:
  {==}

def room.of(+words: Nat, +n: Nat, +j: Nat, +c: Nat, +x: Nat, +few: L.Le(Nat.add(Nu.n56(), c), words), +hc: L.Le(x, Nat.mul(1n+n, c))) -> L.Le(Nat.add(Nu.n56(), x), Nat.mul(1n+n, words)):
  fold(Nu.n56(), c, words, n, x, hc, few, K.le.trans(c, Nat.add(Nu.n56(), c), words, K.le.right(Nu.n56(), c), few))

def room(+words: Nat, +n: Nat, +j: Nat, +few: L.Le(Lw.Single(), words), +h: L.Le(j, 1n+n)) -> L.Le(Nat.add(Nu.n56(), T.Cost(j)), Nat.mul(1n+n, words)):
  +e = Equal.trans(Nat, Lw.Single(), 28n+Nat.add(Nu.n28(), T.Cost(1n)), Nat.add(Nu.n56(), T.Cost(1n)), single.def(Unit{}), add.fifty_six(T.Cost(1n)))
  room.of(words, n, j, T.Cost(1n), T.Cost(j), (%e : L.Le(_, words); few), cost(n, j, h))

def code.zero(+c: Sh.Code, +r: Nat) -> L.Le(C.Code.cost(c, 0n), C.Code.cost(c, r)):
  %K.add.zero(C.Code.cost(c, r)) : L.Le(C.Code.cost(c, 0n), _)
  Co.code.by(c, 0n, r, 0n, K.le.of_zero(Nat.add(r, 0n)))

def shader.low(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +z: Sh.Code, +k: Nat) -> L.Le(C.Code.cost(a, 0n), S.Shader.cost(a, t, b, z, k)):
  code.zero(a, 1n+Lo.Loop.cost(k, t, b, C.Code.cost(z, 1n)))

def a.low() -> L.Le(15n, C.Code.cost(Ck.A(Ma.Machine.shader()), 0n)):
  {==}

def single.of(+s: Nat, +c: Nat, +sc: Nat, +ac: Nat,
  es: {s == 28n+Nat.add(Nu.n28(), c) : Nat},
  ec: {c == sc : Nat},
  h1: L.Le(15n, ac),
  h2: L.Le(ac, sc)) -> L.Le(Nu.n71(), s):
  %Equal.sym(Nat, s, 28n+Nat.add(Nu.n28(), c), es) : L.Le(Nu.n71(), _)
  %Equal.sym(Nat, 28n+Nat.add(Nu.n28(), c), Nat.add(Nu.n56(), c), add.fifty_six(c)) : L.Le(Nu.n71(), _)
  %Equal.sym(Nat, c, sc, ec) : L.Le(Nu.n71(), Nat.add(Nu.n56(), _))
  K.le.mono(Nu.n56(), 15n, sc, K.le.trans(15n, ac, sc, h1, h2))

def single() -> L.Le(Nu.n71(), Lw.Single()):
  single.of(Lw.Single(), T.Cost(1n),
    S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n),
    C.Code.cost(Ck.A(Ma.Machine.shader()), 0n),
    single.def(Unit{}), T.cost.eq(1n), a.low(),
    shader.low(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n))

def quiet(+words: Nat, +n: Nat, +few: L.Le(Lw.Single(), words)) -> L.Le(Nu.n71(), Nat.mul(1n+n, words)):
  K.le.trans(Nu.n71(), words, Nat.mul(1n+n, words), K.le.trans(Nu.n71(), Lw.Single(), words, single(), few), K.le.add(words, Nat.mul(n, words)))

# The lane 0
# ----------

def number(+g: U32, +some: D.Yes(U32.is_lt(0, g))) -> {Ds.Which.input(Ds.Which.of(0, D.Groups(g), D.One()), 28) == Some{St.Number(0, D.Zeros())} : Maybe<&2, Sx.Val>}:
  %D.nought() : {Ds.Which.input(Ds.Which.of(_, D.Groups(g), D.One()), 28) == Some{St.Number(_, D.Zeros())} : Maybe<&2, Sx.Val>}
  D.number(0n, g, D.less.nat(0, g, some))

def parts(+turns: Nat, +x: Nat, +le: L.Le(Nat.add(Nu.n56(), x), turns)) -> {Nat.add(Nu.n28(), Nat.add(Nu.n28(), Nat.sub(turns, Nu.n56()))) == turns : Nat}:
  K.le.sub(Nu.n56(), turns, K.le.trans(Nu.n56(), Nat.add(Nu.n56(), x), turns, K.le.add(Nu.n56(), x), le))

def rest(+turns: Nat, +x: Nat, +le: L.Le(Nat.add(Nu.n56(), x), turns)) -> L.Le(x, Nat.sub(turns, Nu.n56())):
  %Equal.sym(Nat, Nat.add(Nu.n28(), Nat.add(Nu.n28(), Nat.sub(turns, Nu.n56()))), turns, parts(turns, x, le)) : L.Le(Nat.add(Nu.n56(), x), _)
  le

def goes(+j: Nat, +m: Mm.Buffers, +s: Me.St, +turns: Nat, +bs: Mm.Buffers, +h: {S.Shader.run(Ma.Machine.shader(), j, 0, m) == Some{s} : Maybe<&2, Me.St>}, +mem: E.Mem(0, bs, m), +le: L.Le(Nat.add(Nu.n56(), T.Cost(j)), turns)) ->
  L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), bs):
  +left = Nat.sub(turns, Nu.n56())
  +e = parts(turns, T.Cost(j), le)
  %e : L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), _), bs)
  T.lone(0, 0, D.Zeros(), j, m, s, left, bs, h, mem, rest(turns, T.Cost(j), le))

def started(+words: Nat, +g: U32, +turns: Nat, +t: Mm.Buffers, +some: D.Yes(U32.is_lt(0, g))) ->
  {Ds.Lane.start(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), 0, Ds.Which.of(0, D.Groups(g), D.One()), turns) == Some{T.Start(0, 0, D.Zeros(), t, turns)} : Maybe<&2, Ln.Lane>}:
  %Equal.sym(Ln.Code, Ds.Code.of(Ck.Tree(words)), Ck.Code(), D.code(words)) :
    {Ds.Lane.start(Ck.Tree(words), _, 0, Ds.Which.of(0, D.Groups(g), D.One()), turns) == Some{T.Start(0, 0, D.Zeros(), t, turns)} : Maybe<&2, Ln.Lane>}
  T.start(words, 0, 0, D.Zeros(), t, Ds.Which.of(0, D.Groups(g), D.One()), turns, number(g, some))

# All lanes
# ---------

def done(+words: Nat, +g: U32, +n: Nat, +bs: Mm.Buffers, +order: List<&2, Nat>, +j: Nat, +s: Me.St, +few: L.Le(Lw.Single(), words), +some: D.Yes(U32.is_lt(0, g)), +h: L.Le(j, 1n+n),
  +run: {S.Shader.run(Ma.Machine.shader(), j, 0, Mm.Buffers.settle(bs)) == Some{s} : Maybe<&2, Me.St>}) ->
  Od.Done(Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), Nu.n71())), Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), D.Groups(g), Nat.mul(1n+n, words), bs), order):
  +turns = Nat.mul(1n+n, words)
  +m = Mm.Buffers.settle(bs)
  D.dispatch(words, g, turns, bs, order, Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), some, quiet(words, n, few), started(words, g, turns, C.St.bs(s), some),
    (%Equal.sym(Ln.Code, Ds.Code.of(Ck.Tree(words)), Ck.Code(), D.code(words)) : L.Goes(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), _, C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), m);
      goes(j, m, s, turns, m, run, (Al.settled(bs, 0), Se.twice(bs)), room(words, n, j, few, h))))

# Under the host
# --------------

# from x on, the host comes to the end of the dispatch within k steps, and the buffers are t but for the marks
def Served(+k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes()) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, K.P2(L.Le(u, k), L.End(ds, t)), _ =>
    @+f: Nat -> {Sv.Spirv.go(Nat.add(u, f), x, h) == Sv.Spirv.go(f, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Nil{}, ds}, c, List.drop(&2, Nat, order, u), ts, gs, xs, qs}}, h) : Oc.Outcome}>>>

def served(+k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), d: Od.Done(k, c, t, r, order)) ->
  Served(k, h, c, t, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, order, ts, gs, xs, qs):
  match d:
    case (+u, (+ds, (p, g))):
      (u, (ds, (p, +f => Equal.trans(Oc.Outcome, Sv.Spirv.go(Nat.add(u, f), Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, h), Ho.On(Ds.Run.go(Nat.add(u, f), r, c, order), c, ts, gs, xs, qs, h),
        Ho.On(Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, c, ts, gs, xs, qs, h), Ho.on(Nat.add(u, f), r, c, order, ts, gs, xs, qs, h),
        Equal.cong(Ds.Ran, Oc.Outcome, x => Ho.On(x, c, ts, gs, xs, qs, h), Ds.Run.go(Nat.add(u, f), r, c, order), Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, g(f))))))

# the buffers of the next dispatch
def Fresh(+ds: Mm.Buffers, +n: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(ds, 0, 0), 2, U32.from_nat(n))

def ready(+ds: Mm.Buffers, +n: Nat) -> {M.Ready(Mm.Buffers.settle(ds), n) == Mm.Buffers.settle(Fresh(ds, n)) : Mm.Buffers}:
  +a = Sv.Spirv.with_control(ds, 0, 0)
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(ds), 0, 0), Mm.Buffers.settle(a), Se.with_control(ds, 0, 0)) :
    {Sv.Spirv.with_control(_, 2, U32.from_nat(n)) == Mm.Buffers.settle(Fresh(ds, n)) : Mm.Buffers}
  Se.with_control(a, 2, U32.from_nat(n))

# control names the only module, of w words
def opens(+m: Sx.Module, +c: Ln.Code, +w: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32},
  +size: {Sx.Module.words(m) == w : Nat}) ->
  {Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs)
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), w), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}:
  %size : {Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs)
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), _), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}
  %Equal.sym(U32, Sv.Spirv.control(ds, 1), 0, one) : {Bool.pick(Sv.Spirv.Next, U32.is_lt(_, 65536), Sv.Spirv.or_bad(Maybe.map(&2, Sv.Spirv.Part, Sv.Spirv.Next,
    p => Sv.Spirv.Part.start(p, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), Sv.Spirv.with_control(ds, 0, 0), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs), List.get(&2, Sv.Spirv.Part, [Sv.Spirv.Part{m, c}], U32.to_nat(_)))), Sv.Spirv.bad())
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(m)), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}} : Sv.Spirv.Next}
  {==}

def size(+words: Nat) -> {Sx.Module.words(Ck.Tree(words)) == words : Nat}:
  {==}

# for any module
def dispatch.of(+m: Sx.Module, +c: Ln.Code, +w: Nat, +k: Nat, +t: Mm.Buffers, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(),
  +one: {Sv.Spirv.control(ds, 1) == 0 : U32}, +size: {Sx.Module.words(m) == w : Nat}, d: Od.Done(k, c, t, Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), w), Fresh(ds, Sv.Spirv.turn(ts))), order)) ->
  Served(k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs):
  +r = Ds.Run.new(m, c, D.Groups(Sv.Spirv.groups(ts, g)), Nat.mul(1n+Sv.Spirv.turn(ts), w), Fresh(ds, Sv.Spirv.turn(ts)))
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}},
    opens(m, c, w, g, most, ds, order, ts, gs, xs, qs, one, size)) :
    Served(k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, _, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)
  served(k, Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, c, t, r, order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs, d)

def host(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most} == Lw.Host(words, g, most) : Sv.Spirv.Host}:
  {==}

# LAW: when the machine ends in j turns, which the driver allows, the host comes to the end of the dispatch with the same buffers
def dispatch(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), +j: Nat, +s: Me.St, +few: L.Le(Lw.Single(), words),
  +some: D.Yes(U32.is_lt(0, Sv.Spirv.groups(ts, g))), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}, +le: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>}) ->
  Served(Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(Sv.Spirv.groups(ts, g))), Nu.n71())), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs):
  %host(words, g, most) : Served(Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(Sv.Spirv.groups(ts, g))), Nu.n71())), _, Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs)
  dispatch.of(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), words, Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(Sv.Spirv.groups(ts, g))), Nu.n71())), C.St.bs(s), g, most, ds, order, ts, gs, xs, qs, one, size(words),
    done(words, Sv.Spirv.groups(ts, g), Sv.Spirv.turn(ts), Fresh(ds, Sv.Spirv.turn(ts)), order, j, s, few, some, le,
      (%ready(ds, Sv.Spirv.turn(ts)) : {S.Shader.run(Ma.Machine.shader(), j, 0, _) == Some{s} : Maybe<&2, Me.St>}; run)))
