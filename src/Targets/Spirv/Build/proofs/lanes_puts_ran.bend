# The whole pass of the kind joins on the slice
# =============================================
# LEMMA ran: the turn that the kind tells (Deeds of ./lanes_value_deed.bend) runs up to the quiet end, and comes to the same machine and the same slice as the turn of the plain machine. ws0, u0: where the plain machine is.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_plain_value.bend as Pv
import ./lanes_last_jump.bend as Lj
import ./lanes_pops_turn.bend as Pt
import ./lanes_lane.bend as L
import ./lanes_puts_pass.bend as Pp
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te
import ./lanes_value_deed.bend as Vd
import ./lanes_value_turn.bend as Vt

def Vs() -> Data:
  List<&2, U32>

# xs: after the head; g: the mark; ws: where the operation begins; qs: at the quiet end
def Passed(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs(), +ws0: Vs(), +u0: Mm.Buffers) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())), Gc.And(Pp.Four(vs, v, xs, g, ws), Gc.And(Pp.Out(vs, v, xs, ws, qs), Gc.And(Pv.Valued(vs, v, xs, ws0, u0), Pv.Same.turn(ws0, u0, qs, Pp.Last(xs, v))))))

def Pass(+vs: Vs(), +v: Mm.Buffers, +ws0: Vs(), +u0: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), xs => Hp.Ex(U32, g => Hp.Ex(Vs(), ws => Hp.Ex(Vs(), qs => Passed(vs, v, xs, g, ws, qs, ws0, u0)))))

def Slots(+vs: Vs(), +v: Mm.Buffers, +two: Nat) -> Type:
  @+xs: Vs() -> J.Runs(Ks.Turn.head(), vs, v, xs, v) -> J.Sets(vs, xs, Pt.Head.vars()) -> Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))

def ended(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +ws0: Vs(), +u0: Mm.Buffers, +l: Pt.Long(vs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +fo: Pp.Four(vs, v, xs, g, ws), +va: Pv.Valued(vs, v, xs, ws0, u0), h: Hp.Ex(Vs(), qs => Pp.Out(vs, v, xs, ws, qs))) -> Pass(vs, v, ws0, u0):
  (+qs, +o) = h
  (xs, (g, (ws, (qs, ((hd, jx), (fo, (o, (va, Pp.same.of(vs, v, xs, ws, qs, ws0, u0, l, va, o)))))))))

def sets.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), h: Pp.Four(vs, v, xs, g, ws)) -> J.Sets(Lj.Start(Pt.On(xs, g)), ws, Pp.Found()):
  (_, (_, (j, _))) = h
  j

def four(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws0: Vs(), +u0: Mm.Buffers, +l: Pt.Long(vs), +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), i: Gc.And(W.In(v, 0, Pp.At(xs)), W.In(v, 0, U32.add(Pp.At(xs), 1))), +va: Pv.Valued(vs, v, xs, ws0, u0), h: Pp.Fours(vs, v, xs)) -> Pass(vs, v, ws0, u0):
  (+i1, +i2) = i
  (+g, (+ws, +fo)) = h
  ended(vs, v, xs, g, ws, ws0, u0, l, hd, jx, fo, va, Pp.out(vs, v, xs, g, ws, l, jx, ag, hc, sets.of(vs, v, xs, g, ws, fo), i1, i2))

def in.v(+v: Mm.Buffers, +two: Nat, +alt: U32, +e: U32, h: Pt.Slot(v, two, alt, e)) -> Gc.And(W.In(v, 0, Te.Spot(alt, e)), W.In(v, 0, U32.add(Te.Spot(alt, e), 1))):
  (_, (_, a)) = h
  a

def code.of(+xs: Vs(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, h: Jo.Returns(xs, v, xl, xh, yl, yh, q, k)) -> S.Vars.has(xs, Ma.Code(), J.Goto()):
  ((c, _), _) = h
  c

def read(+n: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +xs: Vs(), +ws0: Vs(), +u0: Mm.Buffers, +l: Pt.Long(vs), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hj: S.Vars.has(vs, G.Join(), 0), +pl: J.Runs(Ma.Turn(), vs, v, ws0, u0), slots: Slots(vs, v, two), h: Vt.Read(5n, n, vs, v, xs, bs)) -> Pass(vs, v, ws0, u0):
  match h:
    case Tuple{Tuple{+hd, +jx}, Tuple{Tuple{Tuple{+ret, +ew}, Tuple{+ph, Tuple{Tuple{+g, Tuple{Tuple{_, +gn}, +mk}}, _}}}, +su}}:
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +rx = {T.room(xs, lx) : Le.Room(xs)}
      +sl = {slots(xs)(hd)(jx) : Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))}
      +hc = {code.of(xs, v, T.D(xs, Ma.XL()), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), 0, T.D(xs, Ma.Left()), ret) : S.Vars.has(xs, Ma.Code(), J.Goto())}
      +va = {Pv.value(vs, v, xs, ws0, u0, two, l, hd, jx, hc, su, sl, pl) : Pv.Valued(vs, v, xs, ws0, u0)}
      four(vs, v, xs, ws0, u0, l, hd, jx, ag, hc, in.v(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), sl), va,
        Pp.four(vs, v, xs, g, 0, l, jx, hd, st, ag, su, T.sets.stay(vs, xs, Pt.Head.vars(), G.Join(), 0, T.room(vs, l), {==}, jx, hj),
          (%Equal.sym(U32, T.D(xs, Ma.YL()), T.D(xs, G.Watch()), ew) : S.Vars.has(xs, G.Watch(), _); T.held(xs, G.Watch(), rx, {==})), (%Q.eq.of(T.D(xs, G.Phase()), 1, ph) : S.Vars.has(xs, G.Phase(), _); T.held(xs, G.Phase(), rx, {==})), mk, Pt.ne(g, gn), ret))

def read.to(+n: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +ws0: Vs(), +u0: Mm.Buffers, +l: Pt.Long(vs), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hj: S.Vars.has(vs, G.Join(), 0), +pl: J.Runs(Ma.Turn(), vs, v, ws0, u0), slots: Slots(vs, v, two), h: Hp.Ex(Vs(), xs => Vt.Read(5n, n, vs, v, xs, bs))) -> Pass(vs, v, ws0, u0):
  (+xs, h) = h
  read(n, two, vs, v, bs, xs, ws0, u0, l, st, ag, hj, pl, slots, h)

# LEMMA
def ran(+n: U32, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +ws0: Vs(), +u0: Mm.Buffers, +la: Vt.Lane(vs, v, bs, start, size, w, ws0, u0), +dd: Vd.Deeds(5n, n, Me.St{vs, bs}), +st: S.Vars.has(vs, G.Stage(), 0), +hj: S.Vars.has(vs, G.Join(), 0), slots: Slots(vs, v, two)) -> Pass(vs, v, ws0, u0):
  ((+l, _), ((_, (_, (_, +ag))), (+pl, _))) = la
  read.to(n, two, vs, v, bs, ws0, u0, l, st, ag, hj, pl, slots, Vt.read(5n, n, vs, v, bs, start, size, w, ws0, u0, la, dd))
