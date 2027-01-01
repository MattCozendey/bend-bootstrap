# The plain turn of a return, when the status is not 6 behind it
# =============================================================
#
# As in ./lanes_plain_goto.bend, but with Steady of ./lanes_behind_lane.bend: the status is a word that is not 6. LEMMA arity: the function takes as many words as the return says. LEMMA frame: the frame that goes on is the other one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_lane.bend as Ln
import ./lanes_jumps.bend as J
import ./lanes_only_lets.bend as Ol
import ./lanes_return_run.bend as Rr
import ./lanes_plain_goto.bend as Pg
import ./lanes_plain_value.bend as Pv
import ./lanes_state.bend as S
import ./lanes_steps.bend as T

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def six(-A: Data, +u: Mm.Buffers, +z: Mm.Buffers, h: {u == z : Mm.Buffers}, a: {Me.Read(z, 0, 0) == Some{6} : Mu()}, b: Ln.Steady(u)) -> A:
  match b:
    case Tuple{+k, Tuple{+r, +n}}:
      +e = {K.some.inj(U32, k, 6, Equal.trans(Mu(), Some{k}, Me.Read(u, 0, 0), Some{6}, Equal.sym(Mu(), Me.Read(u, 0, 0), Some{k}, r), (%Equal.sym(Mm.Buffers, u, z, h) : {Me.Read(_, 0, 0) == Some{6} : Mu()}; a))) : {k == 6 : U32}}
      K.ft(A, (%e : {U32.is_eq(6, _) == False{} : Bool}; n))

def ends(-A: Data, +ys: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: Ol.Fin(R.Run(Ks.Turn.tail(), 0, 0, ys, z), ws, u), a: {Me.Read(z, 0, 0) == Some{6} : Maybe<&2, U32>}, +b: Ln.Steady(u)) -> A:
  six(A, u, z, K.p2.fst({u == z : Mm.Buffers}, J.Sets(ys, ws, [Ma.Pc(), Ma.Left(), Ma.Run()]), Ol.run(Ks.Turn.tail(), [Ma.Pc(), Ma.Left(), Ma.Run()], 0, 0, ys, z, ws, u, {==}, {==}, h)), a, b)

def stops(-A: Data, m: Maybe<&2, Mm.Buffers>, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +e: {Me.Write(v, 0, 0, 6) == m : Maybe<&2, Mm.Buffers>}, +hc: S.Vars.has(Me.With(U32, xs, Ma.Run(), 0, 0), Ma.Code(), J.Goto()), +hm: S.Vars.has(Me.With(U32, xs, Ma.Run(), 0, 0), Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Me.Code.run(Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 0, J.Goto(), J.Goto(), xs, cs)), Pg.Tail(), 0, 0), ws, u), +b: Ln.Steady(u)) -> A:
  match m:
    case None{}:
      Ol.none(A, ws, u, h)
    case Some{+z}:
      +ys = {Me.With(U32, xs, Ma.Run(), 0, 0) : Vs()}
      ends(A, ys, z, ws, u, (%Pg.rests(ys, z, hc, hm) : Ol.Fin(_, ws, u); h), W.there(v, 0, 0, 6, z, e), b)

def after(b: Bool, +a: U32, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +e: {U32.is_eq(a, p) == b : Bool}, +rd: {Me.Read(v, 3, xl) == Some{a} : Maybe<&2, U32>}, +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hm: S.Vars.has(xs, Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(R.Then(Bool.pick(Maybe<&2, Me.St>, b, R.Run(Pg.Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto()), Pg.Tail(), 0, 0), ws, u), +c: Ln.Steady(u)) -> Pg.Sure(v, xl, p):
  match b:
    case True{}:
      %Q.eq.of(a, p, e) : Pg.Sure(v, xl, _)
      rd
    case False{}:
      +j = {([Le.Known{Ma.Run(), 0}], ({==}, ({==}, {==}))) : J.Sets(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()])}
      stops(Pg.Sure(v, xl, p), Me.Write(v, 0, 0, 6), xs, v, ws, u, {==}, T.sets.stay(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()], Ma.Code(), J.Goto(), r, {==}, j, hc), T.sets.stay(xs, Me.With(U32, xs, Ma.Run(), 0, 0), [Ma.Run()], Ma.Many.var(), 0, r, {==}, j, hm),
        (%Pg.then.end(R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)) : Ol.Fin(R.Then(_, Pg.Tail(), 0, 0), ws, u); h), c)

def loaded(m: Maybe<&2, U32>, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +e: {Me.Read(v, 3, xl) == m : Maybe<&2, U32>}, +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hm: S.Vars.has(xs, Ma.Many.var(), 0),
  h: Ol.Fin(R.Then(Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, m, a => Some{Me.Bit(U32.is_eq(a, p))}), x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(Pg.Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto())), Pg.Tail(), 0, 0), ws, u), +c: Ln.Steady(u)) -> Pg.Sure(v, xl, p):
  match m:
    case None{}:
      Ol.none(Pg.Sure(v, xl, p), ws, u, h)
    case Some{+a}:
      after(U32.is_eq(a, p), a, xs, v, ws, u, xl, p, r, {==}, e, hc, hm, (%Pg.ne.bit(U32.is_eq(a, p)) : Ol.Fin(R.Then(R.Then(Bool.pick(Maybe<&2, Me.St>, _, R.Run(Pg.Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto()), Pg.Tail(), 0, 0), ws, u); h), c)

# LEMMA
def arity(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xl: U32, +p: U32, +r: Le.Room(xs), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +hx: S.Vars.has(xs, Ma.XL(), xl), +hp: S.Vars.has(xs, Ma.PD(), p), +hm: S.Vars.has(xs, Ma.Many.var(), 0), h: J.Runs(Ks.Turn.sw(), xs, v, ws, u), +c: Ln.Steady(u)) -> Pg.Sure(v, xl, p):
  loaded(Me.Read(v, 3, xl), xs, v, ws, u, xl, p, r, {==}, hc, hm,
    (%Pg.asked(xs, v, xl, p, hx, hp) : Ol.Fin(R.Then(Maybe.bind(&2, U32, Me.St, _, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(Pg.Good(), J.Goto(), J.Goto(), xs, v), R.Run(Ma.Stop(Ma.K(6)), J.Goto(), J.Goto(), xs, v)), Ma.End(), J.Goto(), J.Goto())), Pg.Tail(), 0, 0), ws, u);
      %Pg.chosen(xs, v, hc) : Ol.Fin(_, ws, u);
      h), c)

# ys: behind the operation
def after.op(+ys: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +alt: U32, +h: S.Vars.has(ys, Ma.Fp(), alt), +run: {R.Run(Pg.Tail(), 0, 0, ys, v) == Some{Me.St{ws, u}} : R.End()}) -> S.Vars.has(ws, Ma.Fp(), alt):
  La.stays(Pg.Tail(), 0, 0, Ma.Fp(), alt, ys, v, ws, u, {==}, run, h)

# LEMMA
def frame(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +r: Le.Room(xs), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +rd: Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD())), +h: J.Runs(Ks.Turn.sw(), xs, v, ws, u)) -> S.Vars.has(ws, Ma.Fp(), T.D(xs, Ma.Alt())):
  +xl = T.D(xs, Ma.XL())
  +yl = T.D(xs, Ma.YL())
  +yh = T.D(xs, Ma.YHi())
  +e = T.D(xs, Ma.PE())
  +alt = T.D(xs, Ma.Alt())
  +fp = T.D(xs, Ma.Fp())
  +nw = {Rr.New(xl, yl, yh, e, alt, fp) : Le.Sets()}
  +ys = {Le.Puts(nw, xs) : Vs()}
  +as = {(T.held(xs, Ma.XL(), r, {==}), (T.held(xs, Ma.YL(), r, {==}), (T.held(xs, Ma.YHi(), r, {==}), (T.held(xs, Ma.PD(), r, {==}), (T.held(xs, Ma.PE(), r, {==}), (T.held(xs, Ma.Alt(), r, {==}), (T.held(xs, Ma.Fp(), r, {==}), Unit{}))))))) : Rr.Asks(xs, xl, yl, yh, T.D(xs, Ma.PD()), e, alt, fp)}
  after.op(ys, v, ws, u, alt, Le.knows(nw, xs, Ma.Fp(), alt, r, {==}, {==}),
    (%Pv.op(xs, v, xl, yl, yh, T.D(xs, Ma.PD()), e, alt, fp, r, as, rd) : {R.Then(_, Pg.Tail(), 0, 0) == Some{Me.St{ws, u}} : R.End()}; (%Pg.chosen(xs, v, hc) : {_ == Some{Me.St{ws, u}} : R.End()}; h)))
