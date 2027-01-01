import Base
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/nat.bend as Na
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/exp.bend as X
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S
import ../../impl.bend as Ma
import ./model.bend as M
import ./may.bend as Hm
import ./turns.bend as Tu
import ./run.bend as R
import ./slice.bend as Sl

# One dispatch of the machine, when it is known to end
# ====================================================
#
# ./run.bend goes from the steps to the shader. Here the end of the shader is known for more turns than it needs, and the host is free: the dispatch is the same for each choice of its later rounds.

def EndOf() -> Data:
  Maybe<&2, Me.St>

def Vars() -> Data:
  List<&2, U32>

# More turns change nothing after the end
# ---------------------------------------

def pick.more(b: Bool, +a: EndOf(), +c: EndOf(), +e: EndOf(), +s: Me.St, h: {Bool.pick(EndOf(), b, a, e) == Some{s} : EndOf()}, f: {a == Some{s} : EndOf()} -> {c == Some{s} : EndOf()}) -> {Bool.pick(EndOf(), b, c, e) == Some{s} : EndOf()}:
  match b:
    case True{}:
      f(h)
    case False{}:
      h

def Later(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds))

def Stop(+vs: Vars(), +m: Mm.Buffers) -> EndOf():
  Some{Me.St{vs, m}}

def none(-G: Type, +s: Me.St, h: {None{} == Some{s} : EndOf()}) -> G:
  K.none.some(Me.St, G, s, h)

def first(d: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +h: {Lo.Loop.run(0n, t, b, n, vs, m) == Some{s} : EndOf()}) -> {Lo.Loop.run(d, t, b, n, vs, m) == Some{s} : EndOf()}:
  match d:
    case 0n:
      h
    case 1n++p:
      X.given(U32, Me.St, {Lo.Loop.run(1n+p, t, b, n, vs, m) == Some{s} : EndOf()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(EndOf(), U32.is_ne(x, 0), None{}, Stop(vs, m)), s, h, x => q => r =>
        (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, q) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Stop(vs, m))) == Some{s} : EndOf()};
          pick.more(U32.is_ne(x, 0), None{}, Later(p, t, b, n, vs, m), Stop(vs, m), s, r, e => none({Later(p, t, b, n, vs, m) == Some{s} : EndOf()}, s, e))))

def loop(j: Nat, +d: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vars(), +m: Mm.Buffers, +s: Me.St, +h: {Lo.Loop.run(j, t, b, n, vs, m) == Some{s} : EndOf()}) -> {Lo.Loop.run(Nat.add(j, d), t, b, n, vs, m) == Some{s} : EndOf()}:
  match j:
    case 0n:
      first(d, t, b, n, vs, m, s, h)
    case 1n++p:
      X.given(U32, Me.St, {Lo.Loop.run(1n+Nat.add(p, d), t, b, n, vs, m) == Some{s} : EndOf()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Stop(vs, m)), s, h, x => q => r =>
        (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, q) : {Maybe.bind(&2, U32, Me.St, _, x => Bool.pick(EndOf(), U32.is_ne(x, 0), Later(Nat.add(p, d), t, b, n, vs, m), Stop(vs, m))) == Some{s} : EndOf()};
          pick.more(U32.is_ne(x, 0), Later(p, t, b, n, vs, m), Later(Nat.add(p, d), t, b, n, vs, m), Stop(vs, m), s, r, e =>
            C.ran({Later(Nat.add(p, d), t, b, n, vs, m) == Some{s} : EndOf()}, Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, e, ws => ds => a => c =>
              (%Equal.sym(EndOf(), Me.Code.run(b, n, 0, 0, vs, m), Some{Me.St{ws, ds}}, a) : {Me.St.then(_, us => es => Lo.Loop.run(Nat.add(p, d), t, b, n, us, es)) == Some{s} : EndOf()};
                loop(p, d, t, b, n, ws, ds, s, c))))))

def more.of(+v: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +j: Nat, +d: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, +h: {S.Shader.run(Sh.Shader{v, a, t, b, c}, j, n, m) == Some{s} : EndOf()}) -> {S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}:
  +z = S.Zeros(U32.to_nat(v))
  C.ran({S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}, Me.St.then(Me.Code.run(a, n, 0, 0, z, m), vs => bs => Lo.Loop.run(j, t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs), s, h, us => u => +q => +r =>
    C.ran({S.Shader.run(Sh.Shader{v, a, t, b, c}, Nat.add(j, d), n, m) == Some{s} : EndOf()}, Me.Code.run(a, n, 0, 0, z, m), vs => bs => Lo.Loop.run(j, t, b, n, vs, bs), Me.St{us, u}, q, xs => y => +e => +g =>
      (%Equal.sym(EndOf(), Me.Code.run(a, n, 0, 0, z, m), Some{Me.St{xs, y}}, e) : {Me.St.then(Me.St.then(_, vs => bs => Lo.Loop.run(Nat.add(j, d), t, b, n, vs, bs)), vs => bs => Me.Code.run(c, n, 0, 0, vs, bs)) == Some{s} : EndOf()};
       %Equal.sym(EndOf(), Lo.Loop.run(Nat.add(j, d), t, b, n, xs, y), Some{Me.St{us, u}}, loop(j, d, t, b, n, xs, y, Me.St{us, u}, g)) : {Me.St.then(_, vs => bs => Me.Code.run(c, n, 0, 0, vs, bs)) == Some{s} : EndOf()};
       r)))

# LEMMA
def more(w: Sh.Shader, +j: Nat, +d: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, +h: {S.Shader.run(w, j, n, m) == Some{s} : EndOf()}) -> {S.Shader.run(w, Nat.add(j, d), n, m) == Some{s} : EndOf()}:
  match w h:
    case Sh.Shader{+v, +a, +t, +b, +c} +h:
      more.of(v, a, t, b, c, j, d, n, m, s, h)

def same.end(+j: Nat, +k: Nat, +m: Mm.Buffers, +s: Me.St, +x: Me.St, +le: L.Le(j, k), +h: {S.Shader.run(Ma.Machine.shader(), j, 0, m) == Some{s} : EndOf()}, g: {S.Shader.run(Ma.Machine.shader(), k, 0, m) == Some{x} : EndOf()}) -> {s == x : Me.St}:
  K.some.inj(Me.St, s, x, Equal.trans(EndOf(), Some{s}, S.Shader.run(Ma.Machine.shader(), k, 0, m), Some{x}, Equal.sym(EndOf(), S.Shader.run(Ma.Machine.shader(), k, 0, m), Some{s},
    (%K.le.sub(j, k, le) : {S.Shader.run(Ma.Machine.shader(), _, 0, m) == Some{s} : EndOf()}; more(Ma.Machine.shader(), j, Nat.sub(k, j), 0, m, s, h))), g))

# The dispatch
# ------------

def Rounds() -> Data:
  List<&2, Sv.Spirv.Round>

# a next dispatch of 1 + t turns, and then ts
def Begin(+t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes()) -> M.Rest:
  M.Rest{Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts}, gs, xs, qs}

def Served(+u: Mm.Buffers, +r: M.Rest, +most: U32) -> M.Cfg:
  M.Serve(Sv.Spirv.control(u, 0), u, Sv.Spirv.control(u, 3), Sv.Spirv.control(u, 4), r, most)

# the dispatch has j turns, and after 1 + j steps the host serves u
def Once(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +ws: Vars(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Nat, j => K.P2({Sv.Spirv.control(m, 1) == 0 : U32}, K.P2(L.Le(j, 1n+t), K.P2({S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)) == Some{Me.St{ws, u}} : EndOf()},
    {M.Steps(1n+j, M.Next(m, Begin(t, ts, gs, xs, qs)), most) == Served(u, M.Rest{ts, gs, xs, qs}, most) : M.Cfg})))>

def next.is(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +one: {Sv.Spirv.control(m, 1) == 0 : U32}) -> {M.Next(m, Begin(t, ts, gs, xs, qs)) == M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}) : M.Cfg}:
  %Equal.sym(U32, Sv.Spirv.control(m, 1), 0, one) : {Bool.pick(M.Cfg, U32.is_eq(_, 0), M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}), M.Cfg.bad{}) == M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}) : M.Cfg}
  {==}

def once.of(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +ws: Vars(), +u: Mm.Buffers, +k: Nat, +le: L.Le(1n+t, k), +run: {S.Shader.run(Ma.Machine.shader(), k, 0, M.Ready(m, t)) == Some{Me.St{ws, u}} : EndOf()}, +c: M.Cfg,
  h: R.Goes(2n+t, t, m, M.Rest{ts, gs, xs, qs}, most, c)) -> Once(m, t, ts, gs, xs, qs, most, ws, u):
  match h:
    case Tuple{+one, Inr{Tuple{+no, _}}}:
      K.ff(Once(m, t, ts, gs, xs, qs, most, ws, u), Equal.trans(Bool, False{}, Nat.is_le(2n+t, 1n+t), True{}, Equal.sym(Bool, Nat.is_le(2n+t, 1n+t), False{}, Na.succ.not(1n+t)), no))
    case Tuple{+one, Inl{Tuple{+j, Tuple{+s, Tuple{+k2, Tuple{Tuple{+lj, +e}, Tuple{_, Tuple{+w, _}}}}}}}}:
      +r = {M.Rest{ts, gs, xs, qs} : M.Rest}
      +es = {same.end(j, k, M.Ready(m, t), s, Me.St{ws, u}, K.le.trans(j, 1n+t, k, lj, le), e, run) : {s == Me.St{ws, u} : Me.St}}
      (j, (one, (lj, ((%es : {S.Shader.run(Ma.Machine.shader(), j, 0, M.Ready(m, t)) == Some{_} : EndOf()}; e),
        (%Equal.sym(M.Cfg, M.Next(m, Begin(t, ts, gs, xs, qs)), M.On(M.Load(M.Ready(m, t)), 1n+t, r), next.is(m, t, ts, gs, xs, qs, one)) : {M.Steps(1n+j, _, most) == Served(u, M.Rest{ts, gs, xs, qs}, most) : M.Cfg};
          %es : {M.Steps(1n+j, M.On(M.Load(M.Ready(m, t)), 1n+t, M.Rest{ts, gs, xs, qs}), most) == M.Over(Some{_}, M.Rest{ts, gs, xs, qs}, most) : M.Cfg};
          w)))))

# LEMMA: the machine ends within k turns, and the run is not bad for 2 + t steps. So its dispatch is over after j turns, and the host serves what it left
def once(+m: Mm.Buffers, +t: Nat, +ts: Rounds(), +gs: List<&2, Maybe<&2, Nat>>, +xs: M.Bytes(), +qs: M.Bytes(), +most: U32, +ws: Vars(), +u: Mm.Buffers, +k: Nat, +le: L.Le(1n+t, k), +run: {S.Shader.run(Ma.Machine.shader(), k, 0, M.Ready(m, t)) == Some{Me.St{ws, u}} : EndOf()},
  +ok: {Tu.is_bad(M.Steps(2n+t, M.Next(m, Begin(t, ts, gs, xs, qs)), most)) == False{} : Bool}) -> Once(m, t, ts, gs, xs, qs, most, ws, u):
  once.of(m, t, ts, gs, xs, qs, most, ws, u, k, le, run, M.Steps(2n+t, M.Next(m, Begin(t, ts, gs, xs, qs)), most), R.model(2n+t, m, Con{Sv.Spirv.Round{t, N.from(Nu.n16(), 0n), False{}}, ts}, gs, xs, qs, most, M.Steps(2n+t, M.Next(m, Begin(t, ts, gs, xs, qs)), most), ok, {==}))

# What was known of the whole rest holds of the rest after it
# -----------------------------------------------------------

# so many steps from the start are so many from u
def after(+j: Nat, +f: Nat, +x: M.Cfg, +y: M.Cfg, +most: U32, +e: {M.Steps(1n+j, x, most) == y : M.Cfg}) -> {M.Steps(Nat.add(1n+j, f), x, most) == M.Steps(f, y, most) : M.Cfg}:
  %e : {M.Steps(Nat.add(1n+j, f), x, most) == M.Steps(f, _, most) : M.Cfg}
  Sl.steps.add(1n+j, f, x, most)

def may(+j: Nat, +f: Nat, +x: M.Cfg, +y: M.Cfg, +most: U32, +e: {M.Steps(1n+j, x, most) == y : M.Cfg}, +h: {Hm.Steps.may(Nat.add(1n+j, f), x, most) == True{} : Bool}) -> {Hm.Steps.may(f, y, most) == True{} : Bool}:
  %e : {Hm.Steps.may(f, _, most) == True{} : Bool}
  Hm.later(1n+j, f, x, most, h)
