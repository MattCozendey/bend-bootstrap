import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/nat.bend as Na
import ../../../../shared/outcome.bend as Oc
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/u32.bend as U
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/lane.bend as Ln
import ../../../Model/shared/dispatch.bend as Ds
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
import ../../../../../Shared/proofs/nums.bend as Nu

# A dispatch of the host is that of the model
# ===========================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# A dispatch of the model
# -----------------------

# the machine, which starts with the variables vs and the buffers m1
def shader.of(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +z: Sh.Code, +j: Nat, +m: Mm.Buffers, +vs: List<&2, U32>, +m1: Mm.Buffers, g: {Me.Code.run(a, 0, 0, 0, S.Zeros(U32.to_nat(n)), m) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>}) ->
  {S.Shader.run(Sh.Shader{n, a, t, b, z}, j, 0, m) == Me.St.then(Lo.Loop.run(j, t, b, 0, vs, m1), ws => ds => Me.Code.run(z, 0, 0, 0, ws, ds)) : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(a, 0, 0, 0, S.Zeros(U32.to_nat(n)), m), Some{Me.St{vs, m1}}, g) :
    {Me.St.then(Me.St.then(_, vs => bs => Lo.Loop.run(j, t, b, 0, vs, bs)), vs => bs => Me.Code.run(z, 0, 0, 0, vs, bs))
      == Me.St.then(Lo.Loop.run(j, t, b, 0, vs, m1), ws => ds => Me.Code.run(z, 0, 0, 0, ws, ds)) : Maybe<&2, Me.St>}
  {==}

def count() -> {Nu.n28() == U32.to_nat(Ma.Vars.count()) : Nat}:
  {==}

def shader(+j: Nat, +m: Mm.Buffers, +vs: List<&2, U32>, +m1: Mm.Buffers, +g: {M.Load(m) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>}) -> {S.Shader.run(Ma.Machine.shader(), j, 0, m) == Tu.Tail(j, vs, m1) : Maybe<&2, Me.St>}:
  %Equal.sym(Sh.Shader, Ma.Machine.shader(), Sh.Shader{Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader())}, T.parts()) :
    {S.Shader.run(_, j, 0, m) == Tu.Tail(j, vs, m1) : Maybe<&2, Me.St>}
  shader.of(Ma.Vars.count(), Ck.A(Ma.Machine.shader()), Ck.T(Ma.Machine.shader()), Ck.B(Ma.Machine.shader()), Ck.Z(Ma.Machine.shader()), j, m, vs, m1,
    (%count() : {Me.Code.run(Ck.A(Ma.Machine.shader()), 0, 0, 0, S.Zeros(_), m) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>}; g))

# the dispatch ends after j turns, with k steps left of n
def Whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  Sigma<&2, &2, Nat, +j => Sigma<&2, &2, Me.St, +s => Sigma<&2, &2, Nat, +k => K.P2(K.P2(L.Le(j, 1n+t), {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)) == Some{s} : Maybe<&2, Me.St>}),
    K.P2({n == 1n+Nat.add(j, k) : Nat}, K.P2({M.Steps(1n+j, M.On(M.Load(M.Ready(m, t)), 1n+t, r), most) == M.Over(Some{s}, r, most) : M.Cfg}, {M.Steps(k, M.Over(Some{s}, r, most), most) == c : M.Cfg})))>>>

def Goes(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg) -> Data:
  K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, Either<&2, &2, Whole(n, t, m, r, most, c), K.P2(L.Le(n, 1n+t), {Tu.rest.of(c) == Some{r} : Maybe<&2, M.Rest>})>)

def whole(+n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +vs: List<&2, U32>, +m1: Mm.Buffers, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +g: {M.Load(M.Ready(m, t)) == Some{Me.St{vs, m1}} : Maybe<&2, Me.St>},
  h: Tu.Split(n, 1n+t, vs, m1, r, most, c)) -> Goes(n, t, m, r, most, c):
  match h:
    case Inl{(+j, (+s, (+k, ((a, e), (d, (w, z))))))}:
      (one, Inl{(j, (s, (k, ((a, Equal.trans(Maybe<&2, Me.St>, S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)), Tu.Tail(j, vs, m1), Some{s}, shader(j, M.Ready(m, t), vs, m1, g), e)), (d,
        ((%Equal.sym(Maybe<&2, Me.St>, M.Load(M.Ready(m, t)), Some{Me.St{vs, m1}}, g) : {M.Steps(1n+j, M.On(_, 1n+t, r), most) == M.Over(Some{s}, r, most) : M.Cfg}; w), z))))))})
    case Inr{o}:
      (one, Inr{o})

def loaded(y: Maybe<&2, Me.St>, +n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +one: {Sv.Spirv.control(m, 1) == 0 : U32}, +g: {M.Load(M.Ready(m, t)) == y : Maybe<&2, Me.St>},
  +e: {M.Steps(n, M.On(y, 1n+t, r), most) == c : M.Cfg}) -> Goes(n, t, m, r, most, c):
  match y:
    case None{}:
      Tu.not_bad(Goes(n, t, m, r, most, c), n, most, c, e, ok)
    case Some{Me.St{+vs, +m1}}:
      whole(n, t, m, r, most, c, vs, m1, one, g, Tu.split(n, 1n+t, vs, m1, r, most, c, e, ok))

def named(z: Bool, +n: Nat, +t: Nat, +m: Mm.Buffers, +r: M.Rest, +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +g: {U32.is_eq(Sv.Spirv.control(m, 1), 0) == z : Bool},
  +e: {M.Steps(n, Bool.pick(M.Cfg, z, M.On(M.Load(M.Ready(m, t)), 1n+t, r), M.Cfg.bad{}), most) == c : M.Cfg}) -> Goes(n, t, m, r, most, c):
  match z:
    case True{}:
      loaded(M.Load(M.Ready(m, t)), n, t, m, r, most, c, ok, U.u32.eq(Sv.Spirv.control(m, 1), 0, g), {==}, e)
    case False{}:
      Tu.not_bad(Goes(n, t, m, r, most, c), n, most, c, e, ok)

# what is left for the dispatches after the next one
def Later(+ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes()) -> M.Rest:
  M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}

def model(+n: Nat, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +c: M.Cfg, +ok: {Tu.is_bad(c) == False{} : Bool}, +e: {M.Steps(n, M.Next(m, M.Rest{ts, gs, xs, qs}), most) == c : M.Cfg}) ->
  Goes(n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c):
  named(U32.is_eq(Sv.Spirv.control(m, 1), 0), n, Sv.Spirv.turn(ts), m, Later(ts, gs, xs, qs), most, c, ok, {==}, e)

# A dispatch of both
# ------------------

# x comes to y in one step more than the lanes take, b at most, and y goes on as the model does with k steps left
def Joined(+b: Nat, +h: Sv.Spirv.Host, +ts: List<&2, Sv.Spirv.Round>, +x: Sv.Spirv.Next, +k: Nat, +c: M.Cfg) -> Type:
  Sigma<&2, &1, Nat, u => Sigma<&2, &1, Sv.Spirv.Next, y => Sigma<&2, &1, M.Cfg, d => Sigma<&2, &1, List<&2, Nat>, os => Sigma<&2, &1, K.P2(L.Le(u, b), K.P2(Sr.Rel(h, os, ts, y, d), {M.Steps(k, d, Sv.Spirv.Host.most(h)) == c : M.Cfg})), _ =>
    @+f: Nat -> {Sv.Spirv.go(Nat.add(u, 1n+f), x, h) == Sv.Spirv.go(f, y, h) : Oc.Outcome}>>>>>

def over(+h: Sv.Spirv.Host, +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +s: Me.St, +sm: {M.Has.host(Sv.Spirv.Host.most(h)) == True{} : Bool}, e: {Mm.Buffers.settle(ds) == C.St.bs(s) : Mm.Buffers}) ->
  Sr.Rel(h, order, ts, Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs), M.Over(Some{s}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h))):
  match s:
    case Me.St{+vs, +m}:
      +y = Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs)
      %e : Sr.Rel(h, order, ts, y, M.Serve(Sv.Spirv.control(_, 0), _, Sv.Spirv.control(_, 3), Sv.Spirv.control(_, 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 0), Sv.Spirv.control(ds, 0), Se.control(ds, 0)) :
        Sr.Rel(h, order, ts, y, M.Serve(_, Mm.Buffers.settle(ds), Sv.Spirv.control(Mm.Buffers.settle(ds), 3), Sv.Spirv.control(Mm.Buffers.settle(ds), 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 3), Sv.Spirv.control(ds, 3), Se.control(ds, 3)) :
        Sr.Rel(h, order, ts, y, M.Serve(Sv.Spirv.control(ds, 0), Mm.Buffers.settle(ds), _, Sv.Spirv.control(Mm.Buffers.settle(ds), 4), M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      %Equal.sym(U32, Sv.Spirv.control(Mm.Buffers.settle(ds), 4), Sv.Spirv.control(ds, 4), Se.control(ds, 4)) :
        Sr.Rel(h, order, ts, y, M.Serve(Sv.Spirv.control(ds, 0), Mm.Buffers.settle(ds), Sv.Spirv.control(ds, 3), _, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)))
      Sr.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), order, ts, gs, xs, qs, sm)

def joined(+b: Nat, +h: Sv.Spirv.Host, +lc: Ln.Code, +s: Me.St, +x: Sv.Spirv.Next, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +k: Nat, +c: M.Cfg, +e: {M.Steps(k, M.Over(Some{s}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)), Sv.Spirv.Host.most(h)) == c : M.Cfg},
  +sm: {M.Has.host(Sv.Spirv.Host.most(h)) == True{} : Bool}, v: On.Served(b, h, lc, C.St.bs(s), x, order, ts, gs, xs, qs)) -> Joined(b, h, ts, x, k, c):
  match v:
    case (+u, (+ds, ((+a, +t), g))):
      +os = List.drop(&2, Nat, order, u)
      (u, (Sv.Spirv.serve(Sv.Spirv.control(ds, 0), h, ds, Sv.Spirv.control(ds, 3), Sv.Spirv.control(ds, 4), os, ts, gs, xs, qs), (M.Over(Some{s}, M.Rest{ts, gs, xs, qs}, Sv.Spirv.Host.most(h)), (os,
        ((a, (over(h, ds, os, ts, gs, xs, qs, s, sm, t), e)), +f => g(1n+f))))))

def most.is(+words: Nat, +g: U32, +most: U32) -> {Sv.Spirv.Host.most(Lw.Host(words, g, most)) == most : U32}:
  {==}

def only(+ds: Mm.Buffers, one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}) -> {Sv.Spirv.control(ds, 1) == 0 : U32}:
  %Se.control(ds, 1) : {_ == 0 : U32}
  one

def full.pad(n: Nat, +m: Nat, w: Word(n)) -> {N.full(Nat.add(n, 1n+m), Sd.Word.pad(n, 1n+m, w)) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+p WCon{True{}, t}:
      full.pad(p, m, t)

# LAW: The driver group count 1 + pad(groups) is strictly positive (> 0)
def groups.pos(+k: Word(Nu.n16())) -> {U32.is_lt(0, U32.inc(U32{Sd.Word.pad(Nu.n16(), Nu.n16(), k)})) == True{} : Bool}:
  +x : Word(Nu.n32()) = Sd.Word.pad(Nu.n16(), Nu.n16(), k)
  +y : U32 = U32.inc(U32{x})
  +ef : {N.full(Nu.n32(), x) == False{} : Bool} = full.pad(Nu.n16(), 15n, k)
  +eto : {U32.to_nat(y) == 1n+N.to(Nu.n32(), x) : Nat} =
    (%ef : {N.to(Nu.n32(), Word.inc(Nu.n32(), x)) == N.bump(_, N.to(Nu.n32(), x)) : Nat};
     N.inc.nat(Nu.n32(), x))
  Equal.trans(Bool, U32.is_lt(0, y), Nat.is_lt(0n, U32.to_nat(y)), True{}, Na.lt.to(0, y),
    (%Equal.sym(Nat, U32.to_nat(y), 1n+N.to(Nu.n32(), x), eto) : {Nat.is_lt(0n, _) == True{} : Bool}; {==}))

def groups.live(ts: List<&2, Sv.Spirv.Round>, +g: U32, some: Yes(U32.is_lt(0, g))) -> Yes(U32.is_lt(0, Sv.Spirv.groups(ts, g))):
  match ts:
    case Nil{}:
      some
    case Con{Sv.Spirv.Round{_, +k, _}, _}:
      groups.pos(k)

# there is a group, and a host that may give pages
def Fits(+g: U32, +most: U32) -> Data:
  K.P2(Yes(U32.is_lt(0, g)), {M.Has.host(most) == True{} : Bool})

def both(+words: Nat, +g: U32, +most: U32, +few: L.Le(Lw.Single(), words), +some: Fits(g, most), +ds: Mm.Buffers, +order: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +j: Nat, +s: Me.St, +k: Nat, +c: M.Cfg,
  +one: {Sv.Spirv.control(Mm.Buffers.settle(ds), 1) == 0 : U32}, +a: L.Le(j, 1n+Sv.Spirv.turn(ts)), +run: {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(Mm.Buffers.settle(ds), Sv.Spirv.turn(ts))) == Some{s} : Maybe<&2, Me.St>},
  +e: {M.Steps(k, M.Over(Some{s}, Later(ts, gs, xs, qs), most), most) == c : M.Cfg}) ->
  Joined(Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(Sv.Spirv.groups(ts, g))), Nu.n71())), Lw.Host(words, g, most), Sv.Spirv.rest(Sv.Spirv.Round, ts), Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs), k, c):
  joined(Nat.add(Nat.add(Nu.n28(), Nat.add(Nu.n28(), T.Cost(j))), Nat.mul(K.pred(U32.to_nat(Sv.Spirv.groups(ts, g))), Nu.n71())), Lw.Host(words, g, most), Ds.Code.of(Ck.Tree(words)), s, Sv.Spirv.dispatch(Lw.Host(words, g, most), ds, order, ts, gs, xs, qs),
    order, Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs, k, c,
    (%Equal.sym(U32, Sv.Spirv.Host.most(Lw.Host(words, g, most)), most, most.is(words, g, most)) : {M.Steps(k, M.Over(Some{s}, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, _), _) == c : M.Cfg}; e),
    (%Equal.sym(U32, Sv.Spirv.Host.most(Lw.Host(words, g, most)), most, most.is(words, g, most)) : {M.Has.host(_) == True{} : Bool}; K.p2.snd(Yes(U32.is_lt(0, g)), {M.Has.host(most) == True{} : Bool}, some)), On.dispatch(words, g, most, ds, order, ts, gs, xs, qs, j, s, few, groups.live(ts, g, K.p2.fst(Yes(U32.is_lt(0, g)), {M.Has.host(most) == True{} : Bool}, some)), only(ds, one), a, run))
