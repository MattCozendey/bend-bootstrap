import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../../../Spirv/shared/lane.bend as Ln
import ../../../../../Spirv/shared/dispatch.bend as Ds
import ../../../../../Spirv/shared/proofs/alone.bend as Al
import ../../../../../Spirv/shared/proofs/order.bend as Od
import ../../../../../Spirv/shared/proofs/host.bend as Ho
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

def cost(+n: Nat, +j: Nat, +h: L.Le(j, 1n+n)) -> L.Le(T.Cost(j), Nat.mul(1n+n, T.Cost(1n))):
  %Equal.sym(Nat, T.Cost(j), S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), j), T.cost.eq(j)) : L.Le(_, Nat.mul(1n+n, T.Cost(1n)))
  %Equal.sym(Nat, T.Cost(1n), S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n), T.cost.eq(1n)) : L.Le(S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), j), Nat.mul(1n+n, _))
  Co.turns(n, j, Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), h)

def single.def(-u: Unit) -> {Lw.Single() == 28n+Nat.add(28n, T.Cost(1n)) : Nat}:
  {==}

def add.fifty_six(+c: Nat) -> {28n+Nat.add(28n, c) == Nat.add(56n, c) : Nat}:
  {==}

def shader.low(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +z: Sh.Code, +k: Nat) -> L.Le(C.Code.cost(a, 0n), S.Shader.cost(a, t, b, z, k)):
  %K.add.zero(C.Code.cost(a, 1n+Lo.Loop.cost(k, t, b, C.Code.cost(z, 1n)))) : L.Le(C.Code.cost(a, 0n), _)
  Co.code.by(a, 0n, 1n+Lo.Loop.cost(k, t, b, C.Code.cost(z, 1n)), 0n, K.le.of_zero(Nat.add(1n+Lo.Loop.cost(k, t, b, C.Code.cost(z, 1n)), 0n)))

def single.of(+s: Nat, +c: Nat, +sc: Nat, +ac: Nat,
  es: {s == 28n+Nat.add(28n, c) : Nat},
  ec: {c == sc : Nat},
  h1: L.Le(15n, ac),
  h2: L.Le(ac, sc)) -> L.Le(71n, s):
  %Equal.sym(Nat, s, 28n+Nat.add(28n, c), es) : L.Le(71n, _)
  %Equal.sym(Nat, 28n+Nat.add(28n, c), Nat.add(56n, c), add.fifty_six(c)) : L.Le(71n, _)
  %Equal.sym(Nat, c, sc, ec) : L.Le(71n, Nat.add(56n, _))
  K.le.mono(56n, 15n, sc, K.le.trans(15n, ac, sc, h1, h2))

def parts(+turns: Nat, +x: Nat, +le: L.Le(Nat.add(56n, x), turns)) -> {Nat.add(28n, Nat.add(28n, Nat.sub(turns, 56n))) == turns : Nat}:
  K.le.sub(56n, turns, K.le.trans(56n, Nat.add(56n, x), turns, K.le.add(56n, x), le))

def goes(+j: Nat, +m: Mm.Buffers, +s: Me.St, +turns: Nat, +bs: Mm.Buffers, +h: {S.Shader.run(Ma.Machine.shader(), j, 0, m) == Some{s} : Maybe<&2, Me.St>}, +mem: E.Mem(0, bs, m), +le: L.Le(Nat.add(56n, T.Cost(j)), turns)) ->
  L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), bs):
  +left = Nat.sub(turns, 56n)
  +e = parts(turns, T.Cost(j), le)
  %e : L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), _), bs)
  T.lone(0, 0, D.Zeros(), j, m, s, left, bs, h, mem, (%Equal.sym(Nat, Nat.add(28n, Nat.add(28n, Nat.sub(turns, 56n))), turns, parts(turns, T.Cost(j), le)) : L.Le(Nat.add(56n, T.Cost(j)), _); le))

# Under the host
# --------------

# from x on, the host comes to the end of the dispatch within k steps, and the buffers are t but for the marks
def Served(+k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes()) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Mm.Buffers, ds => Sigma<&2, &1, K.P2(L.Le(u, k), L.End(ds, t)), _ =>
    @+f: Nat -> {Sv.Spirv.go(Nat.add(u, f), x, h) == Sv.Spirv.go(f, Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.on{Nil{}, ds}, c, List.drop(&2, Nat, order, u), ts, gs, xs, qs}}, h) : Sv.Spirv.Outcome}>>>

def served(+k: Nat, +h: Sv.Spirv.Host, +c: Ln.Code, +t: Mm.Buffers, +r: Ds.Run, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), d: Od.Done(k, c, t, r, order)) ->
  Served(k, h, c, t, Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, order, ts, gs, xs, qs):
  match d:
    case (+u, (+ds, (p, g))):
      (u, (ds, (p, +f => Equal.trans(Sv.Spirv.Outcome, Sv.Spirv.go(Nat.add(u, f), Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, h), Ho.On(Ds.Run.go(Nat.add(u, f), r, c, order), c, ts, gs, xs, qs, h),
        Ho.On(Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, c, ts, gs, xs, qs, h), Ho.on(Nat.add(u, f), r, c, order, ts, gs, xs, qs, h),
        Equal.cong(Ds.Ran, Sv.Spirv.Outcome, x => Ho.On(x, c, ts, gs, xs, qs, h), Ds.Run.go(Nat.add(u, f), r, c, order), Ds.Ran{Ds.Run.on{Nil{}, ds}, f, List.drop(&2, Nat, order, u)}, g(f))))))

# the buffers of the next dispatch
def Fresh(+ds: Mm.Buffers, +n: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(ds, 0, 0), 2, U32.from_nat(n))

def ready(+ds: Mm.Buffers, +n: Nat) -> {M.Ready(Mm.Buffers.settle(ds), n) == Mm.Buffers.settle(Fresh(ds, n)) : Mm.Buffers}:
  +a = Sv.Spirv.with_control(ds, 0, 0)
  %Equal.sym(Mm.Buffers, Sv.Spirv.with_control(Mm.Buffers.settle(ds), 0, 0), Mm.Buffers.settle(a), Se.with_control(ds, 0, 0)) :
    {Sv.Spirv.with_control(_, 2, U32.from_nat(n)) == Mm.Buffers.settle(Fresh(ds, n)) : Mm.Buffers}
  Se.with_control(a, 2, U32.from_nat(n))

def size(+words: Nat) -> {Sx.Module.words(Ck.Tree(words)) == words : Nat}:
  {==}

# control names the only module, of w words
def opens(+m: Sx.Module, +c: Ln.Code, +w: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), +one: {Sv.Spirv.control(ds, 1) == 0 : U32},
  +size: {Sx.Module.words(m) == w : Nat}) ->
  {Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs)
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), w), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}} : Sv.Spirv.Next}:
  %size : {Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs)
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), _), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}} : Sv.Spirv.Next}
  %Equal.sym(U32, Sv.Spirv.control(ds, 1), 0, one) : {Bool.pick(Sv.Spirv.Next, U32.is_lt(_, 65536), Sv.Spirv.or_bad(Maybe.map(&2, Sv.Spirv.Part, Sv.Spirv.Next,
    p => Sv.Spirv.Part.start(p, g, Sv.Spirv.turn(ts), Sv.Spirv.with_control(ds, 0, 0), order, Sv.Spirv.rest(Nat, ts), gs, xs, qs), List.get(&2, Sv.Spirv.Part, [Sv.Spirv.Part{m, c}], U32.to_nat(_)))), Sv.Spirv.bad())
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(m)), Fresh(ds, Sv.Spirv.turn(ts))), c, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}} : Sv.Spirv.Next}
  {==}

def host(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most} == Lw.Host(words, g, most) : Sv.Spirv.Host}:
  {==}

# LAW: when the machine ends in j turns, which the driver allows, the host comes to the end of the dispatch with the same buffers
def dispatch(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Ho.Grows(), +xs: Ho.Bytes(), +qs: Ho.Bytes(), +j: Nat, +s: Me.St, +few: L.Le(Lw.Single(), words),
  +some: D.Yes(U32.is_lt(0, g)), +one: {Sv.Spirv.control(ds, 1) == 0 : U32}, +le: L.Le(j, 1n+Sv.Spirv.turn(ts)),
  +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>}) ->
  Served(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Nat, ts), gs, xs, qs):
  %host(words, g, most) : Served(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), _, Ds.Code.of(Ck.Tree(words)), C.St.bs(s), Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, qs), order, Sv.Spirv.rest(Nat, ts), gs, xs, qs)
  +r = Ds.Run.new(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), words), Fresh(ds, Sv.Spirv.turn(ts)))
  %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most}, ds, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{r, Ds.Code.of(Ck.Tree(words)), order, Sv.Spirv.rest(Nat, ts), gs, xs, qs}}, opens(Ck.Tree(words), Ds.Code.of(Ck.Tree(words)), words, g, most, ds, order, ts, gs, xs, qs, one, size(words))) : Served(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most}, Ds.Code.of(Ck.Tree(words)), C.St.bs(s), _, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs)
  served(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most}, Ds.Code.of(Ck.Tree(words)), C.St.bs(s), r, order, Sv.Spirv.rest(Nat, ts), gs, xs, qs, (+turns = Nat.mul(1n+Sv.Spirv.turn(ts), words); +m = Mm.Buffers.settle(Fresh(ds, Sv.Spirv.turn(ts))); D.dispatch(words, g, turns, Fresh(ds, Sv.Spirv.turn(ts)), order, Nat.add(28n, Nat.add(28n, T.Cost(j))), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), some, K.le.trans(71n, words, Nat.mul(1n+Sv.Spirv.turn(ts), words), K.le.trans(71n, Lw.Single(), words, single.of(Lw.Single(), T.Cost(1n), S.Shader.cost(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n), C.Code.cost(Ck.A(Ma.Machine.shader()), 0n), single.def(Unit{}), T.cost.eq(1n), {==}, shader.low(Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), 1n)), few), K.le.add(words, Nat.mul(Sv.Spirv.turn(ts), words))), (%Equal.sym(Ln.Code, Ds.Code.of(Ck.Tree(words)), Ck.Code(), D.code(words)) : {Ds.Lane.start(Ck.Tree(words), _, 0, Ds.Which.of(0, D.Groups(g), D.One()), turns) == Some{T.Start(0, 0, D.Zeros(), C.St.bs(s), turns)} : Maybe<&2, Ln.Lane>}; T.start(words, 0, 0, D.Zeros(), C.St.bs(s), Ds.Which.of(0, D.Groups(g), D.One()), turns, (%D.nought() : {Ds.Which.input(Ds.Which.of(_, D.Groups(g), D.One()), 28) == Some{St.Number(_, D.Zeros())} : Maybe<&2, Sx.Val>}; D.number(0n, g, D.less.nat(0, g, some))))), (%Equal.sym(Ln.Code, Ds.Code.of(Ck.Tree(words)), Ck.Code(), D.code(words)) : L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), _, C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), m); goes(j, m, s, turns, m, (%ready(ds, Sv.Spirv.turn(ts)) : {S.Shader.run(Ma.Machine.shader(), j, 0, _) == Some{s} : Maybe<&2, Me.St>}; run), (Al.settled(Fresh(ds, Sv.Spirv.turn(ts)), 0), Se.twice(Fresh(ds, Sv.Spirv.turn(ts)))), (+e = Equal.trans(Nat, Lw.Single(), 28n+Nat.add(28n, T.Cost(1n)), Nat.add(56n, T.Cost(1n)), single.def(Unit{}), add.fifty_six(T.Cost(1n))); +y = Nat.mul(Sv.Spirv.turn(ts), T.Cost(1n)); K.le.trans(Nat.add(56n, T.Cost(j)), Nat.add(56n, Nat.add(T.Cost(1n), y)), Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words)), K.le.mono(56n, T.Cost(j), Nat.add(T.Cost(1n), y), cost(Sv.Spirv.turn(ts), j, le)), (%K.add.assoc(56n, T.Cost(1n), y) : L.Le(_, Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words))); K.le.trans(Nat.add(Nat.add(56n, T.Cost(1n)), y), Nat.add(words, y), Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words)), Co.add.le(Nat.add(56n, T.Cost(1n)), words, y, (%e : L.Le(_, words); few)), K.le.mono(words, y, Nat.mul(Sv.Spirv.turn(ts), words), mul.le(Sv.Spirv.turn(ts), T.Cost(1n), words, K.le.trans(T.Cost(1n), Nat.add(56n, T.Cost(1n)), words, Dv.le.right(56n, T.Cost(1n)), (%e : L.Le(_, words); few)))))))))))))
