# A turn with other words of the host
# ===================================
#
# The host keeps the words 1 and 46 to 49 of control for itself. LEMMA turn: a turn that touches none of them does the same when they have other values, and it touches none of them then. ys: some variables of the same machine, as in Unseen of
# ./lanes_solo_call.bend.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_alike.bend as Al
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_unasked.bend as Qu
import ./lanes_done_touches.bend as Dt
import ./lanes_rides.bend as Ri

# the words of the host with the values a to e
def Marks(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32) -> Bl.Marks():
  [Bl.Mark{1, a}, Bl.Mark{46, b}, Bl.Mark{47, c}, Bl.Mark{48, d}, Bl.Mark{49, e}]

def Touch(+vs: Gt.Vars(), +v: Mm.Buffers) -> T.Touches():
  Bl.Touch(Ma.Turn(), 0, vs, v)

def Turn(+vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers) -> Data:
  {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}

def hosts(+ys: Gt.Vars(), +v: Mm.Buffers, h: Ri.Blind(ys, v)) -> Bl.Misses(Touch(ys, v), Ri.Hosts()):
  (_, b) = h
  b

def far(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +ys: Gt.Vars(), +v: Mm.Buffers, +t: {Touch(vs, v) == Touch(ys, v) : T.Touches()}, +bl: Ri.Blind(ys, v)) -> Bx.Far(Touch(vs, v), Marks(a, b, c, d, e)):
  Bx.far.of(Marks(a, b, c, d, e), Touch(vs, v), (%Equal.sym(T.Touches(), Touch(vs, v), Touch(ys, v), t) : Bl.Misses(_, Marks(a, b, c, d, e)); hosts(ys, v, bl)))

def both(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +ys: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +q: Dt.Like(vs, ys, Ts.Kept()), +fv: Gt.Full(vs), +fy: Gt.Full(ys), +run: Turn(vs, v, ws, u), +bl: Ri.Blind(ys, v), +t: {Touch(vs, v) == Touch(ys, v) : T.Touches()}, +fa: Bx.Far(Touch(vs, v), Marks(a, b, c, d, e)),
  +r2: Turn(vs, Bx.On(Marks(a, b, c, d, e), v), ws, Bx.On(Marks(a, b, c, d, e), u))) -> Gc.And(Turn(vs, Bx.On(Marks(a, b, c, d, e), v), ws, Bx.On(Marks(a, b, c, d, e), u)), Ri.Blind(ys, Bx.On(Marks(a, b, c, d, e), v))):
  +v2 = {Bx.On(Marks(a, b, c, d, e), v) : Mm.Buffers}
  +t2 = {Dt.turn(vs, ys, v2, Me.St{ws, Bx.On(Marks(a, b, c, d, e), u)}, q, fv, fy, r2) : {Touch(vs, v2) == Touch(ys, v2) : T.Touches()}}
  +t1 = {Al.code(Ma.Turn(), 0, 0, 0, vs, Touch(vs, v), v, v2, Me.St{ws, u}, run, Tl.subs.all(Touch(vs, v)), Bx.agree(Touch(vs, v), Marks(a, b, c, d, e), v, fa)) : {Touch(vs, v2) == Touch(vs, v) : T.Touches()}}
  (r2, (%Equal.sym(T.Touches(), Touch(ys, v2), Touch(ys, v), K.trans3(T.Touches(), Touch(ys, v2), Touch(vs, v2), Touch(vs, v), Touch(ys, v), Equal.sym(T.Touches(), Touch(vs, v2), Touch(ys, v2), t2), t1, t)) : Gc.And(Bl.Misses(_, Qu.Six()), Bl.Misses(_, Ri.Hosts())); bl))

def with.far(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +ys: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +q: Dt.Like(vs, ys, Ts.Kept()), +fv: Gt.Full(vs), +fy: Gt.Full(ys), +run: Turn(vs, v, ws, u), +bl: Ri.Blind(ys, v), +t: {Touch(vs, v) == Touch(ys, v) : T.Touches()}, +fa: Bx.Far(Touch(vs, v), Marks(a, b, c, d, e))) ->
  Gc.And(Turn(vs, Bx.On(Marks(a, b, c, d, e), v), ws, Bx.On(Marks(a, b, c, d, e), u)), Ri.Blind(ys, Bx.On(Marks(a, b, c, d, e), v))):
  both(a, b, c, d, e, vs, ys, v, ws, u, q, fv, fy, run, bl, t, fa, Bx.exact(Ma.Turn(), 0, 0, 0, vs, v, Me.St{ws, u}, Marks(a, b, c, d, e), run, fa))

# LEMMA
def turn(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +vs: Gt.Vars(), +ys: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +q: Dt.Like(vs, ys, Ts.Kept()), +fv: Gt.Full(vs), +fy: Gt.Full(ys), +run: Turn(vs, v, ws, u), +bl: Ri.Blind(ys, v)) ->
  Gc.And(Turn(vs, Bx.On(Marks(a, b, c, d, e), v), ws, Bx.On(Marks(a, b, c, d, e), u)), Ri.Blind(ys, Bx.On(Marks(a, b, c, d, e), v))):
  +t = {Dt.turn(vs, ys, v, Me.St{ws, u}, q, fv, fy, run) : {Touch(vs, v) == Touch(ys, v) : T.Touches()}}
  with.far(a, b, c, d, e, vs, ys, v, ws, u, q, fv, fy, run, bl, t, far(a, b, c, d, e, vs, ys, v, t, bl))
