import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Spirv/impl.bend as Sv
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../../../Spirv/shared/lane.bend as Ln
import ../../../../../Spirv/shared/dispatch.bend as Ds
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../turn.bend as T
import ./law.bend as Lw
import ./model.bend as M
import ./fuel.bend as Fu
import ./settle.bend as Se
import ./serve.bend as Sr
import ./turns.bend as Tu
import ./one.bend as On
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/numop.bend as Q
import ../dispatch.bend as Dis
import ../start.bend as Sta
import ../../../../../Spirv/shared/shared/syntax.bend as Syn
import ../../../../../Spirv/shared/proofs/alone.bend as Alo
import ../../../../../Spirv/shared/shared/tree.bend as Tre
import ../../../Shader/proofs/tree.bend as Tre2
import ../../../Shader/proofs/whole.bend as Who
import ../../../Shader/proofs/facts.bend as Fac
import ../ks.bend as Ks
import ../asks.bend as Ask
import ../../../../../Shared/proofs/u32.bend as U322
import ../../../../../Shared/proofs/sums.bend as Sum
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Spirv/shared/proofs/order.bend as Ord
import ./cost.bend as Cos
import ../../../Shader/proofs/steps.bend as Ste
import ../../../Shader/proofs/env.bend as Env
import ../../../Link/proofs/terms.bend as Ter

# A dispatch of the host is that of the model
# ===========================================


# the dispatch ends after j turns, with k steps left of n
def Whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Sigma<&2, &2, Nat, +j => Sigma<&2, &2, Me.St, +s => Sigma<&2, &2, Nat, +k => K.P2(K.P2(L.Le(j, 1n+t), {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)) == Some{s} : Maybe<&2, Me.St>}),
    K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, r, most), most) == c : M.Cfg}))>>>

def Goes(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, Either<&2, &2, Whole(n, t, m, r, most, c), K.P2(L.Le(n, 1n+t), K.Yes(Tu.is_on(c)))>)

def whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +vs: List<&2, U32>, +m1: Mm.Buffers, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +g: {M.Load(M.Ready(m, t)) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>},
  h: Tu.Split(n, 1n+t, vs, m1, r, most, c)) -> Goes(n, t, m, r, most, c):
  match h:
    case Inl{(+j, (+s, (+k, ((a, e), d))))}:
      -t1 = Ma.Machine.shader()
      (one, Inl{(j, (s, (k, ((a, (%e : {S.Shader.run(t1, j, 0, M.Ready(m, t)) == _ : Maybe<&2, Me.St>}; (%Equal.sym(Sh.Shader, t1, Sh.Shader{Ma.Vars.count(), Ck.A(t1), Ck.T(t1), Ck.B(t1), Ck.Z(t1)}, T.parts()) : {S.Shader.run(_, j, 0, M.Ready(m, t)) == Tu.Tail(j, vs, m1) : Maybe<&2, Me.St>}; (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ck.A(t1), 0, 0, 0, S.Zeros(U32.to_nat(Ma.Vars.count())), M.Ready(m, t)), Some{Me.St{vs, m1}}, (%{{==} : {28n == U32.to_nat(Ma.Vars.count()) : Nat}} : {Me.Code.run(Ck.A(t1), 0, 0, 0, S.Zeros(_), M.Ready(m, t)) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>}; g)) : {Me.St.then(Me.St.then(_, vs2 => bs => Ck.run.T(j, vs2, bs)), vs2 => bs => Me.Code.run(Ck.Z(t1), 0, 0, 0, vs2, bs)) == Me.St.then(Ck.run.T(j, vs, m1), ws => ds => Me.Code.run(Ck.Z(t1), 0, 0, 0, ws, ds)) : Maybe<&2, Me.St>}; {==})))), d))))})
    case Inr{_}:
      (one, h)

# what is left for the dispatches after the next one
def Later(+ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> M.Rest:
  M.Rest{Sv.Spirv.rest(Nat, ts), gs, xs, qs}

def model(+n: Nat, +m: Mm.Buffers, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, +ok: K.No(Tu.is_bad(c)), +e: {M.Steps(n, M.Next(m, M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}) ->
  Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c):
  +t3 = M.Load(M.Ready(m, Sv.Spirv.turn(ts)))
  +t2 = Later(ts, gs, xs, qs)
  -t1 = Goes(n, Sv.Spirv.turn(ts), m, t2, most, c)
  By.bool.of(U32.is_eq(Sv.Spirv.control(m, 1), 0), z => @+e2: {M.Steps(n, Bool.pick(M.Cfg, z, M.On(t3, 1n+Sv.Spirv.turn(ts), t2), M.Cfg.bad{}), most) == c : M.Cfg} -> t1, +g => +e2 => {\{None: g2 => e3 => Tu.not_bad(t1, n, most, c, e3, ok); \{Some: \{Me.St: +vs => +m1 => g2 => e3 => whole(n, Sv.Spirv.turn(ts), m, t2, most, c, vs, m1, Q.eq.of(Sv.Spirv.control(m, 1), 0, g), g2, Tu.split(n, 1n+Sv.Spirv.turn(ts), vs, m1, t2, most, c, e3, ok)); \{}}; \{}}} : @y2: Maybe<&2, Me.St> -> @+g2: {t3 == y2 : Maybe<&2, Me.St>} -> @+e3: {M.Steps(n, M.On(y2, 1n+Sv.Spirv.turn(ts), t2), most) == c : M.Cfg} -> t1}(t3, {==}, e2), g => e2 => Tu.not_bad(t1, n, most, c, e2, ok))(e)

# A dispatch of both
# ------------------

# x comes to y in one step more than the lanes take, b at most, and y goes on as the model does with k steps left
def Joined(+b: Nat, +h: Sv.Spirv.Host, +ts: List<&2, Nat>, +x: Sv.Spirv.Next, +k: Nat, +c: M.Cfg) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Sv.Spirv.Next, y => Sigma<&2, &1, M.Cfg, d => Sigma<&2, &1, List<&2, Nat>, os => Sigma<&2, &1, K.P2(L.Le(u, b), K.P2(Sr.Rel(h, os, ts, y, d), {M.Steps(k, d, Sv.Spirv.Host.most(h)) == c : M.Cfg})), _ =>
    @+f: Nat -> {Sv.Spirv.go(Nat.add(u, 1n+f), x, h) == Sv.Spirv.go(f, y, h) : Sv.Spirv.Outcome}>>>>>

def joined(+b: Nat, +h: Sv.Spirv.Host, +lc: Ln.Code, +s: Me.St, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +k: Nat, +c: M.Cfg, +e: {M.Steps(k, M.Over(Some{s}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)), Sv.Spirv.Host.most(h)) == c : M.Cfg},
  v: On.Served(b, h, lc, C.St.bs(s), x, order, ts, gs, xs, qs)) -> Joined(b, h, ts, x, k, c):
  match v:
    case (+u, (+ds, ((+a, +t), g))):
      +t8 = Sv.Spirv.control(ds, 4)
      +t6 = Sv.Spirv.control(ds, 3)
      +t5 = Sv.Spirv.control(ds, 0)
      +t4: M.Rest = M.Rest{ts, gs, xs, qs}
      +t3 = Sv.Spirv.Host.most(h)
      -t2 = Mm.Buffers.settle(ds)
      -t7 = Sv.Spirv.control(t2, 4)
      +os = List.drop(&2, Nat, order, u)
      +t1 = Sv.Spirv.serve(t5, h, ds, t6, t8, os, ts, gs, xs, qs)
      (u, (t1, (M.Over(Some{s}, t4, t3), (os,
        ((a, ({\{Me.St: _ => _ => e2 => (+y = t1; %e2 : Sr.Rel(h, os, ts, y, M.Serve(Sv.Spirv.control(_, 0), _, Sv.Spirv.control(_, 3), Sv.Spirv.control(_, 4), t4, t3)); %Equal.sym(U32, Sv.Spirv.control(t2, 0), t5, Se.control(ds, 0)) : Sr.Rel(h, os, ts, y, M.Serve(_, t2, Sv.Spirv.control(t2, 3), t7, t4, t3)); %Equal.sym(U32, Sv.Spirv.control(t2, 3), t6, Se.control(ds, 3)) : Sr.Rel(h, os, ts, y, M.Serve(t5, t2, _, t7, t4, t3)); %Equal.sym(U32, t7, t8, Se.control(ds, 4)) : Sr.Rel(h, os, ts, y, M.Serve(t5, t2, t6, _, t4, t3)); Sr.serve(t5, h, ds, t6, t8, os, ts, gs, xs, qs)); \{}} : @+s2: Me.St -> @e2: {t2 == C.St.bs(s2) : Mm.Buffers} -> Sr.Rel(h, os, ts, t1, M.Over(Some{s2}, t4, t3))}(s, t), e)), f => g(1n+f))))))

def most.is(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host.most(Lw.Host(words, g, most)) == most : U32}:
  {==}

def only(+ds: Mm.Buffers, one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}) -> {Sv.Spirv.control(ds, 1) == 0 : U32}:
  %Se.control(ds, 1) : {_ == 0 : U32}
  one

def both(+words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: K.Yes(U32.is_lt(0, g)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +j: Nat, +s: Me.St, +k: Nat, +c: M.Cfg,
  +one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, +a: L.Le(j, 1n+Sv.Spirv.turn(ts)), +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>},
  +e: {M.Steps(k, M.Over(Some{s}, Later(ts, gs, xs, qs), most), most) == c : M.Cfg}) ->
  Joined(T.add.pred(j, g), Lw.Host(words, g, most), Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), k, c):
  +t9 = Ds.Which.of(0, Dis.Groups(g), Dis.One())
  +t8 = Lw.Host(words, g, most)
  +t7 = Ck.Tree(words)
  +t4 = Sv.Spirv.rest(Nat, ts)
  +t3 = On.Fresh(ds, Sv.Spirv.turn(ts))
  +t2 = Ma.Machine.shader()
  +t1 = Ds.Code.of(t7)
  +t5: Sv.Spirv.Host = Sv.Spirv.Host{[Sv.Spirv.Part{t7, t1}], g, most}
  joined(T.add.pred(j, g), t8, t1, s, Sv.Spirv.dispatch(t8, ds, order, ts, gs, xs, qs),
    order, t4, gs, xs, qs, k, c,
    (%Equal.sym(U32, Sv.Spirv.Host.most(t8), most, most.is(words, g, most)) : {M.Steps(k, M.Over(Some{s}, M.Rest{t4, gs, xs, qs}, _), _) == c : M.Cfg}; e), (%On.host(words, g, most) : On.Served(T.add.pred(j, g), _, t1, C.St.bs(s), Sv.Spirv.dispatch(_, ds, order, ts, gs, xs, qs), order, t4, gs, xs, qs); +r = Ds.Run.new(t7, t1, Dis.Groups(g), Nat.mul(1n+Sv.Spirv.turn(ts), words), t3); %Equal.sym(Sv.Spirv.Next, Sv.Spirv.dispatch(t5, ds, order, ts, gs, xs, qs), Sv.Spirv.Next.go{Sv.Spirv.State{r, t1, order, t4, gs, xs, qs}}, On.opens(t7, t1, words, g, most, ds, order, ts, gs, xs, qs, only(ds, one), On.size(words))) : On.Served(T.add.pred(j, g), t5, t1, C.St.bs(s), _, order, t4, gs, xs, qs); On.served(T.add.pred(j, g), t5, t1, C.St.bs(s), r, order, t4, gs, xs, qs, (+turns = Nat.mul(1n+Sv.Spirv.turn(ts), words); +t6 = T.Start(0, 0, Dis.Zeros(), C.St.bs(s), turns); +m = Mm.Buffers.settle(t3); Dis.dispatch(words, g, turns, t3, order, Nat.add(28n, Nat.add(28n, T.Cost(j))), C.St.bs(s), t6, some, K.le.trans(71n, words, Nat.mul(1n+Sv.Spirv.turn(ts), words), K.le.trans(71n, Lw.Single(), words, On.single.of(Lw.Single(), T.Cost(1n), S.Shader.cost(Ck.A(t2), Ck.T(t2), Ck.B(t2), Ck.Z(t2), 1n), C.Code.cost(Ck.A(t2), 0n), On.single.def(Unit{}), T.cost.eq(1n), {==}, On.shader.low(Ck.A(t2), Ck.T(t2), Ck.B(t2), Ck.Z(t2), 1n)), few), K.le.add(words, Nat.mul(Sv.Spirv.turn(ts), words))), (%Equal.sym(Ln.Code, t1, Ck.Code(), Dis.code(words)) : {Ds.Lane.start(t7, _, 0, t9, turns) == Some{t6} : Maybe<&2, Ln.Lane>}; T.start(words, 0, 0, Dis.Zeros(), C.St.bs(s), t9, turns, (%Equal.sym(U32, 0, 0, {==}) : {Ds.Which.input(Ds.Which.of(_, Dis.Groups(g), Dis.One()), 28) == Some{Sta.Number(_, Dis.Zeros())} : Maybe<&2, Syn.Val>}; Dis.number(0n, g, Dis.less.nat(0, g, some))))), (%Equal.sym(Ln.Code, t1, Ck.Code(), Dis.code(words)) : L.Goes(Nat.add(28n, Nat.add(28n, T.Cost(j))), _, C.St.bs(s), t6, m); On.goes(j, m, s, turns, m, (%On.ready(ds, Sv.Spirv.turn(ts)) : {S.Shader.run(t2, j, 0, _) == Some{s} : Maybe<&2, Me.St>}; run), (Alo.settled(t3, 0), Se.twice(t3)), (+e = Equal.trans(Nat, Lw.Single(), 28n+Nat.add(28n, T.Cost(1n)), Nat.add(56n, T.Cost(1n)), On.single.def(Unit{}), Equal.sym(Nat, 56n+T.Cost(1n), 56n+T.Cost(1n), {==})); +y = Nat.mul(Sv.Spirv.turn(ts), T.Cost(1n)); K.le.trans(Nat.add(56n, T.Cost(j)), Nat.add(56n, Nat.add(T.Cost(1n), y)), Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words)), K.le.mono(56n, T.Cost(j), Nat.add(T.Cost(1n), y), On.cost(Sv.Spirv.turn(ts), j, a)), (%K.add.assoc(56n, T.Cost(1n), y) : L.Le(_, Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words))); K.le.trans(Nat.add(Nat.add(56n, T.Cost(1n)), y), Nat.add(words, y), Nat.add(words, Nat.mul(Sv.Spirv.turn(ts), words)), Li.le.right(Nat.add(56n, T.Cost(1n)), words, y, (%e : L.Le(_, words); few)), K.le.mono(words, y, Nat.mul(Sv.Spirv.turn(ts), words), Li.le.times(Sv.Spirv.turn(ts), T.Cost(1n), words, K.le.trans(T.Cost(1n), Nat.add(56n, T.Cost(1n)), words, Li.le.up(56n, T.Cost(1n)), (%e : L.Le(_, words); few)))))))))))))))
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}
