import Base
import ../../../../../Shared/proofs/kit.bend as K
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
import ../../../../../Shared/proofs/lin.bend as L1
import ../../../../../Spirv/shared/shared/tree.bend as Tre
import ../../../Shader/proofs/tree.bend as Tre2
import ../../../Shader/proofs/whole.bend as Who
import ../../../Shader/proofs/facts.bend as Fac
import ../ks.bend as Ks
import ../../../Shader/proofs/steps.bend as Ste
import ../asks.bend as Ask
import ../../../../../Shared/proofs/u32.bend as U322
import ../../../../../Shared/proofs/sums.bend as Sum
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Shared/proofs/split.bend as Spl
import ../../../../../Shared/proofs/bools.bend as Boo
import ../../../Shader/proofs/exp.bend as Exp
import ../../../Link/proofs/terms.bend as Te

# One dispatch of the host
# ========================

# The steps that a lane may take
# ------------------------------

def cost(+n: Nat, +j: Nat, +h: L.Le(j, 1n+n)) -> L.Le(T.Cost(j), Nat.mul(1n+n, T.Cost(1n))):
  +t1 = Ma.Machine.shader()
  %Equal.sym(Nat, T.Cost(j), S.Shader.cost(Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1), j), T.cost.eq(j)) : L.Le(_, Nat.mul(1n+n, T.Cost(1n)))
  %Equal.sym(Nat, T.Cost(1n), S.Shader.cost(Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1), 1n), T.cost.eq(1n)) : L.Le(S.Shader.cost(Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1), j), Nat.mul(1n+n, _))
  Co.turns(n, j, Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1), h)

def single.def(-u: Unit) -> {Lw.Single() == 28n+Nat.add(28n, T.Cost(1n)) : Nat}:
  {==}

def parts(+turns: Nat, +x: Nat, +le: L.Le(Nat.add(56n, x), turns)) -> {Nat.add(28n, Nat.add(28n, Nat.sub(turns, 56n))) == turns : Nat}:
  K.le.sub(56n, turns, K.le.trans(56n, Nat.add(56n, x), turns, K.le.add(56n, x), le))

def goes(+j: Nat, +m: Mm.Buffers, +s: Me.St, +turns: Nat, +bs: Mm.Buffers, +h: {S.Shader.run(Ma.Machine.shader(), j, 0, m) == Some{s} : Maybe<&2, Me.St>}, +mem: E.Mem(0, bs, m), +le: L.Le(Nat.add(56n, T.Cost(j)), turns)) ->
  L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), turns), bs):
  +t12 = St.Input(0, D.Zeros())
  -t9 = S.Made.nx(28n, Ck.First())
  +t6 = Who.Vals(28n, St.Var0(), Ck.First())
  +t4 = Ma.Machine.shader()
  +t3 = S.Made.vt(28n, Ck.First(), t12)
  +t2 = S.Made.ss(28n, Ck.First())
  +left = Nat.sub(turns, 56n)
  +e = parts(turns, T.Cost(j), le)
  %e : L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), Ck.Code(), C.St.bs(s), T.Start(0, 0, D.Zeros(), C.St.bs(s), _), bs)
  +t = C.St.bs(s)
  -t8: Fac.Fix = Fac.Fix{Ck.Code(), 0, 0n, Mm.Clock.new(), Ck.Ids(), Ck.Label(), t2, t9, 0, D.Zeros(), t}
  +t1 = Ck.Fix(0, 0, D.Zeros(), t)
  +f = t1
  +sa = Ck.A(t4)
  +t11 = S.Shader.first(sa, Fac.Fix.ids(f), Ck.Label())
  +st = Ck.T(t4)
  +sb = Ck.B(t4)
  +sc = Ck.Z(t4)
  -t5 = Nat.add(28n, Nat.add(28n, S.Shader.cost(sa, st, sb, sc, j)))
  +turns2 = Nat.add(28n, Nat.add(28n, left))
  -t7 = T.Start(0, 0, D.Zeros(), t, turns2)
  %Equal.sym(Nat, T.Cost(j), S.Shader.cost(sa, st, sb, sc, j), T.cost.eq(j)) : L.Goes(Nat.add(28n, Nat.add(28n, _)), Ck.Code(), t, t7, bs)
  %St.fix.c(0, 0, D.Zeros(), t) : L.Goes(t5, _, t, t7, bs)
  %T.fix.t(0, 0, D.Zeros(), t) : L.Goes(t5, Fac.Fix.c(f), _, t7, bs)
  %Equal.sym(Ln.Lane, t7, Who.Start(f, 28n, t11, Ck.Label(), St.Var0(), T.Zero(), Ck.First(), t12, turns2), T.start.eq(0, 0, D.Zeros(), t, turns2)) : L.Goes(t5, Fac.Fix.c(f), Fac.Fix.t(f), _, bs)
  +first = t11
  +code = Tre2.Tail.code(first)
  +t10 = Tre2.Vars.clear(28n, St.Var0(), T.Zero(), code)
  +end = Tre2.Tail.end(first)
  +vals = t6
  +vt1 = t3
  +r = S.Shader.cost(sa, st, sb, sc, j)
  S.make(28n, Fac.Fix.me(f), Fac.Fix.c(f), Fac.Fix.t(f), St.Var0(), Ck.First(), Tre.Tree.none{}, t12, Ck.Label(), t10, end, Nat.add(28n, r), Nat.add(28n, left), bs, (%Equal.sym(U32, t9, Fac.Fix.nx(f), (%Equal.sym(Fac.Fix, t1, t8, St.fix.open(0, 0, D.Zeros(), t)) : {t9 == Fac.Fix.nx(_) : U32}; {==})) : L.Goes(Nat.add(28n, r), Fac.Fix.c(f), Fac.Fix.t(f), Ln.Lane{Fac.Fix.me(f), vals, Ln.Vars{vt1, _}, Nil{}, Ck.Label(), t10, end, None{}, Nat.add(28n, left)}, bs); (%Who.count(28n, Ck.First()) : L.Goes(Nat.add(_, r), Fac.Fix.c(f), Fac.Fix.t(f), Fac.Lane.at(f, vals, vt1, Ck.Label(), Tre2.Vars.clear(_, St.Var0(), T.Zero(), code), end, Nat.add(_, left)), bs); S.clear(t2, f, St.Var0(), T.Zero(), vals, vt1, Ck.Label(), code, end, r, left, bs, (%Equal.sym(Fac.Vals(), t6, St.Vals(), T.vals.eq(Unit{})) : Fac.Has(t1, _, T.Zero(), Ste.Lit(0)); %Equal.sym(U32, T.Zero(), Sh.Ids.const(Ck.Ids(), 0), T.zero.eq(Unit{})) : Fac.Has(t1, St.Vals(), _, Ste.Lit(0)); St.zero(0, 0, D.Zeros(), t)), (%Equal.sym(Fac.Vals(), t6, St.Vals(), T.vals.eq(Unit{})) : S.Ready(t2, St.Var0(), t1, _, t3); %Equal.sym(Fac.Vals(), t3, St.Made(0, D.Zeros()), {==}) : S.Ready(t2, St.Var0(), t1, St.Vals(), _); St.ready(0, 0, D.Zeros(), t)), S.body(f, sa, st, sb, sc, Ck.Label(), j, S.Zeros(U32.to_nat(Ma.Vars.count())), m, s, Ck.ok.of(Ck.A(t4), Ck.T(t4), Ck.B(t4), Ck.Z(t4), t1, Ck.F0(), Ck.Label(), 120, (%Ck.label.is() : {Ck.Clean(t1) == Ck.Fix0(Ks.Ids0(), _, t2) : Fac.Fix}; %Ck.ids.is() : {Ck.Clean(t1) == Ck.Fix0(_, Ck.Label(), t2) : Fac.Fix}; {==}), Ck.label.is(), {==}), T.placed(0, 0, D.Zeros(), t), (%T.parts() : {S.Shader.run(_, j, Fac.Fix.lane(f), m) == Some{s} : Maybe<&2, Me.St>}; (%Equal.sym(U32, Fac.Fix.lane(f), 0, {==}) : {S.Shader.run(t4, j, _, m) == Some{s} : Maybe<&2, Me.St>}; h)), Equal.sym(Mm.Buffers, Fac.Fix.t(f), t, T.fix.t(0, 0, D.Zeros(), t)))(S.Cleared(t2, t3))(Ck.Label())(vals)(bs)(left)((((((%Equal.sym(Fac.Vals(), t6, St.Vals(), T.vals.eq(Unit{})) : Fac.Globals(t1, _); (((%Equal.sym(Sh.Ids, Fac.Fix.ids(t1), Ck.Ids(), T.fix.ids(0, 0, D.Zeros(), t)) : Fac.Consts(Fac.Ids.ks(_), Sh.Id.consts(), t1, St.Vals()); St.consts(0, 0, D.Zeros(), t)), (%{(%Equal.sym(Fac.Fix, t1, t8, St.fix.open(0, 0, D.Zeros(), t)) : {t2 == Fac.Fix.ss(_) : List<&2, U32>}; {==}) : {t2 == Fac.Fix.ss(t1) : List<&2, U32>}} : Fac.Vars(_, 0, t1, St.Vals()); St.vars(0, 0, D.Zeros(), t))), (St.bufs.join(4n, 0, t1, St.Vals(), St.Vals0(), St.fix.base(0, 0, D.Zeros(), t), St.fix.n0(0, 0, D.Zeros(), t), St.vals.is(), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))), St.input(0, 0, D.Zeros(), t)))), Unit{}), (St.slots(0, D.Zeros()), St.number(0, D.Zeros()))), (%Equal.sym(U32, Fac.Fix.a(f), 0, {==}) : E.Mem(_, bs, m); mem))))((%T.cost.eq(j) : L.Le(_, left); (%Equal.sym(Nat, Nat.add(28n, Nat.add(28n, Nat.sub(turns, 56n))), turns, parts(turns, T.Cost(j), le)) : L.Le(Nat.add(56n, T.Cost(j)), _); le)))))))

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
      (u, (ds, (p, +f => (%g(f) : {Sv.Spirv.go(Nat.add(u, f), Sv.Spirv.Next.go{Sv.Spirv.State{r, c, order, ts, gs, xs, qs}}, h) == Ho.On(_, c, ts, gs, xs, qs, h) : Sv.Spirv.Outcome}; Ho.on(Nat.add(u, f), r, c, order, ts, gs, xs, qs, h)))))

# the buffers of the next dispatch
def Fresh(+ds: Mm.Buffers, +n: Nat) -> Mm.Buffers:
  Sv.Spirv.with_control(Te.with_control.of2(ds), 2, U32.from_nat(n))

def ready(+ds: Mm.Buffers, +n: Nat) -> {M.Ready(Mm.Buffers.settle(ds), n) == Mm.Buffers.settle(Fresh(ds, n)) : Mm.Buffers}:
  +a = Te.with_control.of2(ds)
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
  -t1 = Sv.Spirv.rest(Nat, ts)
  %size : {Sv.Spirv.dispatch(Sv.Spirv.Host{[Sv.Spirv.Part{m, c}], g, most}, ds, order, ts, gs, xs, qs)
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), _), Fresh(ds, Sv.Spirv.turn(ts))), c, order, t1, gs, xs, qs}} : Sv.Spirv.Next}
  %Equal.sym(U32, Sv.Spirv.control(ds, 1), 0, one) : {Bool.pick(Sv.Spirv.Next, U32.is_lt(_, 65536), Sv.Spirv.or_bad(Maybe.map(&2, Sv.Spirv.Part, Sv.Spirv.Next,
    p => Sv.Spirv.Part.start(p, g, Sv.Spirv.turn(ts), Te.with_control.of2(ds), order, t1, gs, xs, qs), List.get(&2, Sv.Spirv.Part, [Sv.Spirv.Part{m, c}], U32.to_nat(_)))), Sv.Spirv.bad())
    == Sv.Spirv.Next.go{Sv.Spirv.State{Ds.Run.new(m, c, D.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), Sx.Module.words(m)), Fresh(ds, Sv.Spirv.turn(ts))), c, order, t1, gs, xs, qs}} : Sv.Spirv.Next}
  {==}

def host(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host{[Sv.Spirv.Part{Ck.Tree(words), Ds.Code.of(Ck.Tree(words))}], g, most} == Lw.Host(words, g, most) : Sv.Spirv.Host}:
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
  %Equal.sym(Nat, 28n+Nat.add(28n, c), Nat.add(56n, c), Equal.sym(Nat, 56n+c, 56n+c, {==})) : L.Le(71n, _)
  %Equal.sym(Nat, c, sc, ec) : L.Le(71n, Nat.add(56n, _))
  K.le.mono(56n, 15n, sc, K.le.trans(15n, ac, sc, h1, h2))
def mul.le(n: Nat, +a: Nat, +b: Nat, +h: L.Le(a, b)) -> L.Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b)), Co.add.le(a, b, Nat.mul(p, a), h), K.le.mono(b, Nat.mul(p, a), Nat.mul(p, b), mul.le(p, a, b, h)))
