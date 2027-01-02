import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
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

# A dispatch of the host is that of the model
# ===========================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the dispatch ends after j turns, with k steps left of n
def Whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Sigma<&2, &2, Nat, +j => Sigma<&2, &2, Me.St, +s => Sigma<&2, &2, Nat, +k => K.P2(K.P2(L.Le(j, 1n+t), {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)) == Some{s} : Maybe<&2, Me.St>}),
    K.P2({n == 1n+Nat.add(j, k) : Nat}, {M.Steps(k, M.Over(Some{s}, r, most), most) == c : M.Cfg}))>>>

def Goes(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, Either<&2, &2, Whole(n, t, m, r, most, c), K.P2(L.Le(n, 1n+t), Yes(Tu.is_on(c)))>)

def whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +vs: List<&2, U32>, +m1: Mm.Buffers, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +g: {M.Load(M.Ready(m, t)) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>},
  h: Tu.Split(n, 1n+t, vs, m1, r, most, c)) -> Goes(n, t, m, r, most, c):
  match h:
    case Inl{(+j, (+s, (+k, ((a, e), d))))}:
      (one, Inl{(j, (s, (k, ((a, Equal.trans(Maybe<&2, Me.St>, S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)), Tu.Tail(j, vs, m1), Some{s}, (%Equal.sym(Sh.Shader, Ma.Machine.shader(), Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())}, T.parts()) : {S.Shader.run(_, j, 0, M.Ready(m, t)) == Tu.Tail(j, vs, m1) : Maybe<&2, Me.St>}; (%Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(U32.to_nat(Ma.Vars.count())), M.Ready(m, t)), Some{Me.St{vs, m1}}, (%{{==} : {28n == U32.to_nat(Ma.Vars.count()) : Nat}} : {Me.Code.run(Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(_), M.Ready(m, t)) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>}; g)) : {Me.St.then(Me.St.then(_, vs2 => bs => Lo.Loop.run(j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs2, bs)), vs2 => bs => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, vs2, bs)) == Me.St.then(Lo.Loop.run(j, Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), 0, vs, m1), ws => ds => Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, ws, ds)) : Maybe<&2, Me.St>}; {==})), e)), d))))})
    case Inr{_}:
      (one, h)

# what is left for the dispatches after the next one
def Later(+ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> M.Rest:
  M.Rest{Sv.Spirv.rest(Nat, ts), gs, xs, qs}

def model(+n: Nat, +m: Mm.Buffers, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +e: {M.Steps(n, M.Next(m, M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}) ->
  Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c):
  By.bool.of(U32.is_eq(Sv.Spirv.control(m, 1), 0), z => @+e2: {M.Steps(n, Bool.pick(M.Cfg, z, M.On(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), 1n+Sv.Spirv.turn(ts), Later(ts, gs, xs, qs)), M.Cfg.bad{}), most) == c : M.Cfg} -> Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c), +g => +e2 => {\{None: +g2 => +e3 => Tu.not_bad(Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c), n, most, c, e3, ok); \{Some: \{Me.St: +vs => +m1 => +g2 => +e3 => whole(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c, vs, m1, U.u32.eq(Sv.Spirv.control(m, 1), 0, g), g2, Tu.split(n, 1n+Sv.Spirv.turn(ts), vs, m1, Later(ts, gs, xs, qs), most, c, e3, ok)); \{}}; \{}}} : @y2: Maybe<&2, Me.St> -> @+g2: {M.Load(M.Ready(m, Sv.Spirv.turn(ts))) == y2 : Maybe<&2, Me.St>} -> @+e3: {M.Steps(n, M.On(y2, 1n+Sv.Spirv.turn(ts), Later(ts, gs, xs, qs)), most) == c : M.Cfg} -> Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c)}(M.Load(M.Ready(m, Sv.Spirv.turn(ts))), {==}, e2), +g => +e2 => Tu.not_bad(Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c), n, most, c, e2, ok))(e)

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
      +os = List.drop(&2, Nat, order, u)
      (u, (Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, qs), (M.Over(Some{s}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)), (os,
        ((a, ({\{Me.St: _ => _ => e2 => (+y = Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, qs); %e2 : Sr.Rel(h, os, ts, y, M.Serve(Sv.Spirv.control(_, 0), _, Sv.Spirv.control(_, 3), Sv.Spirv.control(_, 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))); %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 0), Sv.Spirv.control(ds, 0), Se.control(ds, 0)) : Sr.Rel(h, os, ts, y, M.Serve(_, Mm.Buffers.settle(ds), Sv.Spirv.control(Mm.Buffers.settle(ds), 3), Sv.Spirv.control(Mm.Buffers.settle(ds), 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))); %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 3), Sv.Spirv.control(ds, 3), Se.control(ds, 3)) : Sr.Rel(h, os, ts, y, M.Serve(Sv.Spirv.control(ds, 0), Mm.Buffers.settle(ds), _, Sv.Spirv.control(Mm.Buffers.settle(ds), 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))); %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 4), Sv.Spirv.control(ds, 4), Se.control(ds, 4)) : Sr.Rel(h, os, ts, y, M.Serve(Sv.Spirv.control(ds, 0), Mm.Buffers.settle(ds), Sv.Spirv.control(ds, 3), _, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))); Sr.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, qs)); \{}} : @+s2: Me.St -> @e2: {Mm.Buffers.settle(ds) == C.St.bs(s2) : Mm.Buffers} -> Sr.Rel(h, os, ts, Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, qs), M.Over(Some{s2}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))}(s, t), e)), +f => g(1n+f))))))

def most.is(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host.most(Lw.Host(words, g, most)) == most : U32}:
  {==}

def only(+ds: Mm.Buffers, one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}) -> {Sv.Spirv.control(ds, 1) == 0 : U32}:
  %Se.control(ds, 1) : {_ == 0 : U32}
  one

def both(+words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: Yes(U32.is_lt(0, g)), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Nat>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +j: Nat, +s: Me.St, +k: Nat, +c: M.Cfg,
  +one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, +a: L.Le(j, 1n+Sv.Spirv.turn(ts)), +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>},
  +e: {M.Steps(k, M.Over(Some{s}, Later(ts, gs, xs, qs), most), most) == c : M.Cfg}) ->
  Joined(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Lw.Host(words, g, most), Sv.Spirv.rest(Nat, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), k, c):
  joined(Nat.add(Nat.add(28n, Nat.add(28n, T.Cost(j))), Nat.mul(K.pred(U32.to_nat(g)), 71n)), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), s, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs),
    order, Sv.Spirv.rest(Nat, ts), gs, xs, qs, k, c,
    (%Equal.sym(U32, Sv.Spirv.Host.most(Lw.Host(words, g, most)), most, most.is(words, g, most)) : {M.Steps(k, M.Over(Some{s}, M.Rest{Sv.Spirv.rest(Nat, ts), gs, xs, qs}, _), _) == c : M.Cfg}; e), On.dispatch(words, g, most, ds, order, ts, gs, xs, qs, j, s, few, some, only(ds, one), a, run))
