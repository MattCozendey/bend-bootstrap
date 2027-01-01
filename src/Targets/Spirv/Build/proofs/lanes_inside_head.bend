# A turn at its operation
# =======================
#
# What a turn does behind its head, in the walk (on w) and in the lane (on v): the head only sets variables (still), so both come to the same operation with the same variables (Seen of ../../Machine/proofs/turn_same.bend). A helper reads 0 in place of a word of the arrays: then it goes on at the end of the turn. LEMMA tails: what
# the end of a turn touches is touched by the turn. LEMMA ends: from the same variables, but for U, the end does the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../../../Shared/proofs/u32.bend as U32p
import ./lanes_sprung.bend as Sp
import ./lanes_inside_touch.bend as To
import ./lanes_inside_mute.bend as Mu
import ./lanes_done_five.bend as Df
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Tail() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Get() -> U32:
  Ma.Op.number(Ma.Op.flat_get{})

def On(+q: Sh.Code, +n: U32, +k: U32, +i: U32, s: Me.St) -> T.Touches():
  match s:
    case Me.St{+ws, +ds}:
      T.Code.touches(q, n, k, i, ws, ds)

# LEMMA
def still(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +y: Mm.Buffers, h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y)) -> {y == v : Mm.Buffers}:
  Df.still(Ks.Turn.head(), {==}, vs, v, xs, y, h)

# What comes behind a code touches what both touch
# ------------------------------------------------

def second(c: Sh.Code, +q: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +ts: T.Touches(), +ws: Vs(), +ds: Mm.Buffers, +fl: Yes(To.Flat(c)), run: {Me.Code.run(c, n, k, i, vs, m) == Some{Me.St{ws, ds}} : Mst()}, h: Xt.Subs(T.Code.touches(Ks.Seq(c, q), n, k, i, vs, m), ts)) -> Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, Me.St{ws, ds}, run) : Xt.Subs(On(q, n, k, i, _), ts)
      h
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), Me.St{ws, ds}, run,
        +x => +p => +r => second(d, q, n, k, i, Me.With(U32, vs, v, 0, x), m, ts, ws, ds, fl, r,
          (%p : Xt.Subs(T.Next(_, x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), ts); Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, h))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), Me.Exp.eval(t, n, vs, m), x => Me.St.then(To.Arm(a, b, n, k, i, vs, m, x), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, ds}, run,
        +x => +p => +r => C.ran(Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), To.Arm(a, b, n, k, i, vs, m, x), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, ds}, r,
          +us => +cs => +p2 => +r2 => second(d, q, n, k, i, us, cs, ts, ws, ds, fl, r2,
            (%p2 : Xt.Subs(T.After(_, us => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, us, cs)), ts); Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(To.Arm(a, b, n, k, i, vs, m, x), us => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, us, cs)), ts,
              (%p : Xt.Subs(T.Next(_, x => To.If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), ts); Xt.subs.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => To.If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), ts, h)))))))
    case Sh.Code.put{+b, +at, +e, +d}:
      K.ff(Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), fl)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), fl)
    case Sh.Code.case{+a, +rest}:
      K.ff(Xt.Subs(T.Code.touches(q, n, k, i, ws, ds), ts), fl)

# the operation k, and then the end
def tail.of(+k: U32, +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, +ts: T.Touches(), +a: R.Is(Mu.Num(), xs, y, k), +ca: Gt.Runs(To.Ops(), k, 0, xs, y, ys, z), h: Xt.Subs(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, y), ts)) -> Xt.Subs(T.Code.touches(Tail(), 0, 0, 0, ys, z), ts):
  %ca : Xt.Subs(T.After(_, ws => ds => T.Code.touches(Tail(), 0, 0, 0, ws, ds)), ts)
  Xt.subs.r(T.Code.touches(To.Ops(), 0, k, 0, xs, y), T.After(Me.Code.run(To.Ops(), 0, k, 0, xs, y), ws => ds => T.Code.touches(Tail(), 0, 0, 0, ws, ds)), ts,
    (%a : Xt.Subs(T.Next(_, x => To.Switch.on(To.Ops(), Tail(), 0, 0, 0, xs, y, x)), ts); Xt.subs.r(T.Exp.touches(Sp.Low(), 0, xs, y), T.Next(Me.Exp.eval(Sp.Low(), 0, xs, y), x => To.Switch.on(To.Ops(), Tail(), 0, 0, 0, xs, y, x)), ts, h)))

# LEMMA
def tails(+vs: Vs(), +v: Mm.Buffers, +k: U32, +xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Mu.Num(), xs, y, k), +ca: Gt.Runs(To.Ops(), k, 0, xs, y, ys, z)) -> Xt.Subs(T.Code.touches(Tail(), 0, 0, 0, ys, z), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)):
  +ts = T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)
  tail.of(k, xs, y, ys, z, ts, a, ca, second(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, 0, vs, v, ts, xs, y, {==}, h, Tl.subs.all(ts)))

# The end of the turn
# -------------------

# what is the same where a helper reads 0: the machine has the number of the word in U
def Rest() -> Ts.Mask():
  Ts.Mask.with(Ts.Seen(), Ma.U(), 0, False{})

def rest(+xs: Vs(), +us: Vs(), +at: U32, +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}) -> {Ts.Only(Me.With(U32, xs, Ma.U(), 0, at), Rest()) == Ts.Only(us, Rest()) : Vs()}:
  Equal.trans(Vs(), Ts.Only(Me.With(U32, xs, Ma.U(), 0, at), Rest()), Ts.Only(xs, Rest()), Ts.Only(us, Rest()), Ts.clear(xs, Ts.Seen(), Ma.U(), 0, at), Ts.move(Rest(), Ts.Seen(), xs, us, q, Ts.clear.thru(xs, Ts.Seen(), Ma.U(), 0), Ts.clear.thru(us, Ts.Seen(), Ma.U(), 0)))

def St.vars(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

# both words are 0
def zeros.of(+xs: Vs(), +us: Vs(), +v: Mm.Buffers, h: Ts.Same(Rest(), R.Run(Ma.Both(Ma.K(0), Ma.K(0)), 0, 0, us, v), Me.St{Gt.Heads.none(xs), v})) -> {Ts.Only(Gt.Heads.none(xs), Rest()) == Ts.Only(Gt.Heads.none(us), Rest()) : Vs()}:
  (+ws, h1) = h
  (r, h2) = h1
  (e, _) = h2
  %Equal.sym(Vs(), Gt.Heads.none(us), ws, Equal.cong(Me.St, Vs(), s => St.vars(s), Me.St{Gt.Heads.none(us), v}, Me.St{ws, v}, K.some.inj(Me.St, Me.St{Gt.Heads.none(us), v}, Me.St{ws, v}, r))) : {Ts.Only(Gt.Heads.none(xs), Rest()) == Ts.Only(_, Rest()) : Vs()}
  e

def zeros(+xs: Vs(), +us: Vs(), +v: Mm.Buffers, +q: {Ts.Only(xs, Rest()) == Ts.Only(us, Rest()) : Vs()}, +fx: Gt.Full(xs), +fu: Gt.Full(us)) -> {Ts.Only(Gt.Heads.none(xs), Rest()) == Ts.Only(Gt.Heads.none(us), Rest()) : Vs()}:
  zeros.of(xs, us, v, Ts.same(Ma.Both(Ma.K(0), Ma.K(0)), 0, 0, Rest(), Rest(), xs, us, v, Me.St{Gt.Heads.none(xs), v}, {==}, q, fx, fu, {==}))

def Ends() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), Rest()))

# LEMMA. k: no test
def ends(+k: U32, +ys: Vs(), +zs: Vs(), +v: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == False{} : Bool}, +a: R.Is(Mu.Num(), ys, v, k), +q: {Ts.Only(ys, Rest()) == Ts.Only(zs, Rest()) : Vs()}, +fy: Gt.Full(ys), +fz: Gt.Full(zs), +run: {R.Run(Tail(), 0, 0, ys, v) == Some{s} : R.End()}) -> Ts.Same(Tr.More(), R.Run(Tail(), 0, 0, zs, v), s):
  %Equal.sym(R.End(), R.Run(Tail(), 0, 0, zs, v), R.Run(Ts.No(), 0, 0, zs, v), Ts.tested.no(zs, v, k, Ts.value(Mu.Num(), Rest(), ys, zs, v, k, {==}, q, a), l)) : Ts.Same(Tr.More(), _, s)
  Tr.kept(Ends(), R.Run(Ts.No(), 0, 0, zs, v), s, {==}, Ts.same(Ts.No(), 0, 0, Rest(), Ends(), ys, zs, v, s, {==}, q, fy, fz,
    Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, ys, v), R.Run(Tail(), 0, 0, ys, v), Some{s}, Equal.sym(R.End(), R.Run(Tail(), 0, 0, ys, v), R.Run(Ts.No(), 0, 0, ys, v), Ts.tested.no(ys, v, k, a, l)), run)))
