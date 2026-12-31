# The start of a dispatch does not write to the cells
# ===================================================
#
# LEMMA next.cells: the buffer 1 is the same before the next dispatch and in its first turn.
# LEMMA reads: a machine that waits gives the bytes of the buffer 1 that the model has there.

import Base
import ../../../../shared/target.bend as T
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/impl.bend as Sv
import ../../../Model/host.bend as Sh
import ../../../Model/shared/memory.bend as Mm
import ../../../Model/shared/dispatch.bend as Ds
import ../../../Model/shared/lane.bend as Ln
import ../../../Shader/impl.bend as S
import ../../../Shader/proofs/meaning.bend as Me
import ../../../Shader/proofs/shader.bend as Ss
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../dispatch.bend as D
import ../writes.bend as W
import ./model.bend as M
import ./law.bend as Lw
import ./serve.bend as Sr
import ./one.bend as On
import ./stand.bend as Sd

# Code without a put
# ------------------

def Pure(c: S.Code) -> Bool:
  match c:
    case S.Code.end{}: True{}
    case S.Code.set{_, _, d}: Pure(d)
    case S.Code.put{_, _, _, _}: False{}
    case S.Code.if{_, a, b, d}: Pure(a) && Pure(b) && Pure(d)
    case S.Code.switch{_, cs, d}: Pure(cs) && Pure(d)
    case S.Code.case{a, cs}: Pure(a) && Pure(cs)

def Keeps(y: Maybe<&2, Me.St>, +m: Mm.Buffers) -> Data:
  match y:
    case None{}: Unit
    case Some{Me.St{_, d}}: {d == m : Mm.Buffers}

def bound(x: Maybe<&2, U32>, -f: U32 -> Maybe<&2, Me.St>, +m: Mm.Buffers, h: @+v: U32 -> Keeps(f(v), m)) -> Keeps(Maybe.bind(&2, U32, Me.St, x, f), m):
  match x:
    case None{}: Unit{}
    case Some{+v}: h(v)

def then(y: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +m: Mm.Buffers, g: Keeps(y, m), h: @+vs: List<&2, U32> -> Keeps(f(vs)(m), m)) -> Keeps(Me.St.then(y, f), m):
  match y:
    case None{}: Unit{}
    case Some{Me.St{+vs, +d}}:
      %Equal.sym(Mm.Buffers, d, m, g) : Keeps(f(vs)(_), m)
      h(vs)

def picked(b: Bool, -x: Maybe<&2, Me.St>, -y: Maybe<&2, Me.St>, +m: Mm.Buffers, g: Keeps(x, m), h: Keeps(y, m)) -> Keeps(Bool.pick(Maybe<&2, Me.St>, b, x, y), m):
  match b:
    case True{}: g
    case False{}: h

# LEMMA
def pure(c: S.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +h: {Pure(c) == True{} : Bool}) -> Keeps(Me.Code.run(c, n, k, i, vs, m), m):
  match c:
    case S.Code.end{}: {==}
    case S.Code.set{+v, +e, +d}:
      bound(Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), m, +x => pure(d, n, k, i, Me.With(U32, vs, v, 0, x), m, h))
    case S.Code.put{+b, +at, +e, +d}: K.ff(Keeps(Me.Code.run(S.Code.put{b, at, e, d}, n, k, i, vs, m), m), h)
    case S.Code.if{+t, +a, +b, +d}:
      bound(Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), m, +x =>
        then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), m,
          picked(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), m, pure(a, n, k, i, vs, m, K.and.l(Pure(a), Pure(b), K.and.l(Pure(a) && Pure(b), Pure(d), h))), pure(b, n, k, i, vs, m, K.and.r(Pure(a), Pure(b), K.and.l(Pure(a) && Pure(b), Pure(d), h)))),
          +ws => pure(d, n, k, i, ws, m, K.and.r(Pure(a) && Pure(b), Pure(d), h))))
    case S.Code.switch{+e, +cs, +d}:
      bound(Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), m, +x =>
        then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds), m, pure(cs, n, x, 0, vs, m, K.and.l(Pure(cs), Pure(d), h)), +ws => pure(d, n, k, i, ws, m, K.and.r(Pure(cs), Pure(d), h))))
    case S.Code.case{+a, +rest}:
      picked(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(rest, n, k, U32.inc(i), vs, m), m, pure(a, n, k, i, vs, m, K.and.l(Pure(a), Pure(rest), h)), pure(rest, n, k, U32.inc(i), vs, m, K.and.r(Pure(a), Pure(rest), h)))

# LEMMA
def loads(+m: Mm.Buffers) -> Keeps(M.Load(m), m):
  pure(Ck.A(Ma.Machine.shader()), 0, 0, 0, Ss.Zeros(28n), m, {==})

# The cells
# ---------

def control.of(b0: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +i: U32, +v: U32) -> {Mm.Buffers.at(Maybe.default(&2, Mm.Buffers, Maybe.map(&2, Mm.Buffer, Mm.Buffers, b => Mm.Buffers.with(m, 0, Sv.Spirv.with_word(b, i, v)), b0), m), 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}:
  match b0:
    case None{}: {==}
    case Some{+b}: W.with.other(m, 0, Sv.Spirv.with_word(b, i, v), 1, {==})

def ready(+m: Mm.Buffers, +n: Nat) -> {Mm.Buffers.at(M.Ready(m, n), 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}:
  +a = Sv.Spirv.with_control(m, 0, 0)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(M.Ready(m, n), 1), Mm.Buffers.at(a, 1), Mm.Buffers.at(m, 1), control.of(Mm.Buffers.at(a, 0), a, 2, U32.from_nat(n)), control.of(Mm.Buffers.at(m, 0), m, 0, 0))

def Cells(c: M.Cfg) -> Maybe<&2, Mm.Buffer>:
  match c:
    case M.Cfg.on{_, m, _, _}: Mm.Buffers.at(m, 1)
    case _: None{}

def IsOn(c: M.Cfg) -> Bool:
  match c:
    case M.Cfg.on{_, _, _, _}: True{}
    case _: False{}

def on.cells(y: Maybe<&2, Me.St>, +m: Mm.Buffers, +n: Nat, +b: Nat, +r: M.Rest, k: Keeps(y, M.Ready(m, n)), on: {IsOn(M.On(y, b, r)) == True{} : Bool}) -> {Cells(M.On(y, b, r)) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}:
  match y:
    case None{}: K.ff({Cells(M.On(None{}, b, r)) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, on)
    case Some{Me.St{+vs, +d}}:
      %Equal.sym(Mm.Buffers, d, M.Ready(m, n), k) : {Mm.Buffers.at(_, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}
      ready(m, n)

def next.if(z: Bool, +m: Mm.Buffers, +n: Nat, +b: Nat, +r: M.Rest, on: {IsOn(Bool.pick(M.Cfg, z, M.On(M.Load(M.Ready(m, n)), b, r), M.Cfg.bad{})) == True{} : Bool}) -> {Cells(Bool.pick(M.Cfg, z, M.On(M.Load(M.Ready(m, n)), b, r), M.Cfg.bad{})) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}:
  match z:
    case True{}: on.cells(M.Load(M.Ready(m, n)), m, n, b, r, loads(M.Ready(m, n)), on)
    case False{}: K.ff({None{} == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, on)

# LEMMA
def next.cells(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +xs: M.Bytes(), +qs: M.Bytes(), +vs: List<&2, U32>, +d: Mm.Buffers, +b: Nat, +r: M.Rest, +e: {M.Next(m, M.Rest{ts, gs, xs, qs}) == M.Cfg.on{vs, d, b, r} : M.Cfg}) -> {Mm.Buffers.at(d, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}:
  +t = Sv.Spirv.turn(ts)
  %e : {Cells(_) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}
  next.if(U32.is_eq(Sv.Spirv.control(m, 1), 0), m, t, 1n+t, M.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}, (%Equal.sym(M.Cfg, M.Next(m, M.Rest{ts, gs, xs, qs}), M.Cfg.on{vs, d, b, r}, e) : {IsOn(_) == True{} : Bool}; {==}))

# LEMMA
def reads(+words: Nat, +g: U32, +most: U32, +ds: Mm.Buffers, +os: List<&2, Nat>, +ts: List<&2, Sv.Spirv.Round>, +gs: Sr.Grows(), +a: Nat, +n: Nat) ->
  {Sh.Spirv.read(Sd.Live(words, g, most, ds, os, ts, gs), a, n) == Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(Mm.Buffers.settle(ds), 1), b => Sh.Spirv.slice(a, n, b)) : Maybe<&2, T.Bytes()>}:
  +t = Sv.Spirv.turn(ts)
  +bs = On.Fresh(ds, t)
  %Equal.sym(Ds.Run, Sd.Run.of(words, g, ds, ts), Ds.Run.on{D.Later(U32.to_nat(Sv.Spirv.groups(ts, g)), 0n, Nat.mul(1n+t, words)), Mm.Buffers.settle(bs)}, D.new(words, Sv.Spirv.groups(ts, g), Nat.mul(1n+t, words), bs)) :
    {Sh.Spirv.read(Sh.Spirv.Resident.live{Lw.Host(words, g, most), Sd.State.of(Ds.Code.of(Ck.Tree(words)), _, os, ts, gs, Nil{}, Nil{})}, a, n) == Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(Mm.Buffers.settle(ds), 1), b => Sh.Spirv.slice(a, n, b)) : Maybe<&2, T.Bytes()>}
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, T.Bytes()>, y => Maybe.bind(&2, Mm.Buffer, T.Bytes(), y, b => Sh.Spirv.slice(a, n, b)), Mm.Buffers.at(Mm.Buffers.settle(bs), 1), Mm.Buffers.at(Mm.Buffers.settle(ds), 1),
    (%On.ready(ds, t) : {Mm.Buffers.at(_, 1) == Mm.Buffers.at(Mm.Buffers.settle(ds), 1) : Maybe<&2, Mm.Buffer>}; ready(Mm.Buffers.settle(ds), t)))
