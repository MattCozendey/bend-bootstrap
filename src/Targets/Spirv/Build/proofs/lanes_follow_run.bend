# What a turn leaves in the variables and in two places that it never writes
# ==========================================================================
#
# For Turn.law of ./lanes_follow_way.bend. LEMMA run.stops: a turn that had no more turns to go stops the run. LEMMA from: the machine behind
# a turn stands as it says. LEMMA one.stays: the word 1 of control, when the touches may be. LEMMA from.with: a variable that is not of the cpu.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/group_quits.bend as Gq
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def St.vs(s: Me.St) -> Tr.Vs():
  match s:
    case Me.St{vs, _}:
      vs

def Halts(+s: Me.St) -> Data:
  {Me.At(U32, St.vs(s), Ma.Run(), 0) == Some{0} : Mu()}

def Idle(+vs: Tr.Vs()) -> Data:
  {Me.At(U32, vs, Ma.Left(), 0) == Some{0} : Mu()}

def first(us: Tr.Vs(), +nx: U32, h: Idle(us)) -> {Me.At(U32, Gq.Tail.vars(us, nx, 0), Ma.Run(), 0) == Some{0} : Mu()}:
  match us:
    case Nil{}:
      K.none.some(U32, {Me.At(U32, Gq.Tail.vars(Nil{}, nx, 0), Ma.Run(), 0) == Some{0} : Mu()}, 0, h)
    case Con{x, rest}:
      {==}

def tail.at(+us: Tr.Vs(), +u: Mm.Buffers, +s: Me.St, +nx: U32, +hl: Idle(us), +hn: R.Is(Ma.V(Ma.Next()), us, u, nx), h: {R.Run(Ks.Turn.tail(), 0, 0, us, u) == Some{s} : R.End()}) -> Halts(s):
  %K.some.inj(Me.St, Me.St{Gq.Tail.vars(us, nx, 0), u}, s, Equal.trans(R.End(), Some{Me.St{Gq.Tail.vars(us, nx, 0), u}}, R.Run(Ks.Turn.tail(), 0, 0, us, u), Some{s}, Equal.sym(R.End(), R.Run(Ks.Turn.tail(), 0, 0, us, u), Some{Me.St{Gq.Tail.vars(us, nx, 0), u}}, Gq.tail(us, u, nx, 0, hn, hl)), h)) : Halts(_)
  first(us, nx, hl)

def Then2() -> Sh.Code:
  Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}

def tail(+us: Tr.Vs(), +u: Mm.Buffers, +s: Me.St, +hl: Idle(us), +h: {R.Run(Ks.Turn.tail(), 0, 0, us, u) == Some{s} : R.End()}) -> Halts(s):
  X.given(U32, Me.St, Halts(s), Me.Exp.eval(Ma.V(Ma.Next()), 0, us, u), x => R.Run(Then2(), 0, 0, Me.With(U32, us, Ma.Pc(), 0, x), u), s, h, +nx => +e => _ => tail.at(us, u, s, nx, hl, e, h))

def Front1() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def Front2() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

def Six() -> Sh.Exp:
  Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6))

def stays(+c: Sh.Code, +k: U32, +vs: Tr.Vs(), +v: Mm.Buffers, +us: Tr.Vs(), +u: Mm.Buffers, +ok: Ts.Yes(Ts.Code.keeps(c, Ma.Left())), +run: {R.Run(c, k, 0, vs, v) == Some{Me.St{us, u}} : R.End()}, +h: Idle(vs)) -> Idle(us):
  Equal.trans(Mu(), Me.At(U32, us, Ma.Left(), 0), Me.At(U32, vs, Ma.Left(), 0), Some{0}, Ts.stays(c, k, 0, Ma.Left(), vs, v, Me.St{us, u}, ok, run), h)

def front(b: Bool, +vs: Tr.Vs(), +v: Mm.Buffers, +us: Tr.Vs(), +u: Mm.Buffers, +hl: Idle(vs), run: {Bool.pick(R.End(), b, R.Run(Front1(), 0, 0, vs, v), R.Run(Front2(), 0, 0, vs, v)) == Some{Me.St{us, u}} : R.End()}) -> Idle(us):
  match b:
    case True{}:
      stays(Front1(), 0, vs, v, us, u, {==}, run, hl)
    case False{}:
      stays(Front2(), 0, vs, v, us, u, {==}, run, hl)

def tested(+vs: Tr.Vs(), +v: Mm.Buffers, +s: Me.St, +hl: Idle(vs), h: {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, vs, v) == Some{s} : R.End()}) -> Halts(s):
  X.given(U32, Me.St, Halts(s), Me.Exp.eval(Six(), 0, vs, v), +x => R.Then(Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(Front1(), 0, 0, vs, v), R.Run(Front2(), 0, 0, vs, v)), Ks.Turn.tail(), 0, 0), s, h, +x => _ => g =>
    C.ran(Halts(s), Bool.pick(R.End(), U32.is_ne(x, 0), R.Run(Front1(), 0, 0, vs, v), R.Run(Front2(), 0, 0, vs, v)), ws => ds => R.Run(Ks.Turn.tail(), 0, 0, ws, ds), s, g, +us => +u => p => +q =>
      tail(us, u, s, front(U32.is_ne(x, 0), vs, v, us, u, hl, p), q)))

# LEMMA
def run.stops(+vs: Tr.Vs(), +v: Mm.Buffers, +s: Me.St, +hl: Idle(vs), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Halts(s):
  C.ran(Halts(s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +h => r => X.given(U32, Me.St, Halts(s), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), k => R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), s, r, +k => _ => r2 =>
      C.ran(Halts(s), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), ws => ds => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, ds), s, r2, +ws => +u => +c => r3 =>
        tested(ws, u, s, stays(Ma.Ops.cases(Ma.Ops.all()), k, xs, y, ws, u, {==}, c, stays(Ks.Turn.head(), 0, vs, v, xs, y, {==}, h, hl)), r3))))

# LEMMA
def from(+two: Nat, +us: Tr.Vs(), +v: Mm.Buffers, +ys: Tr.Vs(), +u: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, +f: Tr.From(two, us, d), +c: S.Vars.cpu(ys, d1), +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{ys, u}} : R.End()}) -> Tr.From(two, ys, d1):
  (_, f1) = f
  (_, +t) = f1
  (Tr.turn.full(two, us, v, ys, u, d, f, run), (c, Wm.two.turn(us, v, ys, u, Gr.U(two), t, run)))

def has.with(+vs: Tr.Vs(), +i: U32, +k: U32, +x: U32, +y: U32, +n: {U32.is_eq(i, k) == False{} : Bool}, h: S.Vars.has(vs, k, y)) -> S.Vars.has(Me.With(U32, vs, i, 0, x), k, y):
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, i, 0, x), k, 0), Me.At(U32, vs, k, 0), Some{y}, Bs.with.other(vs, i, k, 0, x, n), h)

# LEMMA
def from.with(+two: Nat, +vs: Tr.Vs(), d: S.Cpu, +i: U32, +x: U32, +a: {U32.is_eq(i, Ma.Pc()) == False{} : Bool}, +b: {U32.is_eq(i, Ma.Fp()) == False{} : Bool}, +c: {U32.is_eq(i, Ma.Alt()) == False{} : Bool}, +e: {U32.is_eq(i, Ma.Sp()) == False{} : Bool}, +g: {U32.is_eq(i, Ma.Acc()) == False{} : Bool}, +t: {U32.is_eq(i, Ma.Two()) == False{} : Bool},
  h: Tr.From(two, vs, d)) -> Tr.From(two, Me.With(U32, vs, i, 0, x), d):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{f, Tuple{Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}, h6}}:
      (Ts.full.with(vs, i, x, f), ((has.with(vs, i, Ma.Pc(), x, pc, a, h1), (has.with(vs, i, Ma.Fp(), x, fp, b, h2), (has.with(vs, i, Ma.Alt(), x, alt, c, h3), (has.with(vs, i, Ma.Sp(), x, sp, e, h4), has.with(vs, i, Ma.Acc(), x, acc, g, h5))))), has.with(vs, i, Ma.Two(), x, Gr.U(two), t, h6)))

def writes.one(+i: U32, +two: U32, e: {U32.is_eq(1, i) == True{} : Bool}, h: Yes(Ls.Writes(two, i))) -> Yes(False{}):
  (%Equal.sym(U32, 1, i, Q.eq.of(1, i, e)) : Yes(Ls.Writes(two, _)); h)

def apart.if(c: Bool, z: Bool, +b: U32, +i: U32, +two: U32, +ec: {U32.is_eq(0, b) == c : Bool}, +ez: {U32.is_eq(1, i) == z : Bool}, h: Yes(Bool.not(U32.is_eq(b, 0)) || Ls.Writes(two, i))) -> Yes(Bool.or(Bool.not(c), Bool.not(z))):
  match c z:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      writes.one(i, two, ez, (%Q.eq.sym(0, b, True{}, ec) : Yes(Bool.not(_) || Ls.Writes(two, i)); h))

def apart.one(+b: U32, +i: U32, +two: U32, h: Yes(Bool.not(U32.is_eq(b, 0)) || Ls.Writes(two, i))) -> Yes(W.Apart(b, i, 0, 1)):
  apart.if(U32.is_eq(0, b), U32.is_eq(1, i), b, i, two, {==}, {==}, h)

def touch.spares(t: T.Touch, +two: U32, h: Yes(Ls.Touch.may(two, t))) -> Yes(Sp.Touch.spares(t, 0, 1)):
  match t h:
    case T.Touch{False{}, _, _} _:
      {==}
    case T.Touch{True{}, +b, +i} h0:
      apart.one(b, i, two, h0)

def spares(ts: T.Touches(), +two: U32, +h: Yes(Ls.Touches.may(two, ts))) -> Yes(Sp.Spares(ts, 0, 1)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Sp.Touch.spares(t, 0, 1), Sp.Spares(rest, 0, 1), touch.spares(t, two, K.and.l(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)), spares(rest, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)))

# LEMMA
def one.stays(+two: U32, +vs: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}, +h: Yes(Ls.Touches.may(two, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)))) -> {Me.Read(u, 0, 1) == Me.Read(v, 0, 1) : Mu()}:
  K.p2.fst({Me.Read(u, 0, 1) == Me.Read(v, 0, 1) : Mu()}, {W.Size(u, 0) == W.Size(v, 0) : Mu()}, Sp.code(Ma.Turn(), 0, 0, 0, vs, v, Me.St{ws, u}, 0, 1, run, spares(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), two, h)))
