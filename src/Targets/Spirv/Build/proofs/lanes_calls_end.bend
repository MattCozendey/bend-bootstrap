# The end of the pass of a sure jump of calls
# ===========================================
#
# The value goes to the words of the function that goes on, the lane writes nothing else, and it has the memory and the machine that the turn of ./lanes_plain_value.bend comes to. So LEMMA ends: behind the quiet end the lane is where the plain machine is.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_keeps.bend as Bk
import ./lanes_call_mark.bend as Cm
import ./lanes_calls_mark.bend as Mk
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_turn.bend as Ct
import ./lanes_goto.bend as Go
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_lane_call.bend as Lc
import ./lanes_last_behind.bend as Lb
import ./lanes_last_jump.bend as Lj
import ./lanes_plain_goto.bend as Pg
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

# behind the operation
def Ps(+xs: Vs(), +ws: Vs()) -> Vs():
  Le.Puts(Cp.Gs(xs), ws)

# the memory with the value
def Last(+xs: Vs(), +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Te.Given(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), v)

def At(+xs: Vs()) -> U32:
  Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))

# what the pass sets, from the mark on
def Jump.vars() -> Vs():
  List.append(&2, U32, Jo.Begun(), List.append(&2, U32, Jo.Found(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()])))

def All.vars() -> Vs():
  List.append(&2, U32, List.append(&2, U32, Pt.Head.vars(), [G.Goes()]), List.append(&2, U32, Jump.vars(), Te.End.vars()))

# zs: the last state of the pass
def Out(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs()) -> Data:
  Gc.And(J.Runs(Lc.Quiet.code(), Ps(xs, ws), v, qs, Last(xs, v)), Gc.And(Gc.And(J.Sets(vs, qs, All.vars()), J.Writes(v, Last(xs, v), [At(xs), U32.add(At(xs), 1)], Nil{})),
    Gc.And(S.Vars.has(qs, Ma.Pc(), U32.add(Cp.XL(xs), 1)), Gc.And(S.Vars.has(qs, Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(qs, Ma.Alt(), T.D(xs, Ma.Fp()))))))

def out(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()), +i1: W.In(v, 0, At(xs)), +i2: W.In(v, 0, U32.add(At(xs), 1))) -> Hp.Ex(Vs(), qs => Out(vs, v, xs, ws, qs)):
  +xl = {Cp.XL(xs) : U32}
  +yl = {T.D(xs, Ma.YL()) : U32}
  +yh = {T.D(xs, Ma.YHi()) : U32}
  +e = {T.D(xs, Ma.PE()) : U32}
  +alt = {T.D(xs, Ma.Alt()) : U32}
  +fp = {T.D(xs, Ma.Fp()) : U32}
  +k = {T.D(xs, Ma.Left()) : U32}
  +y0 = {Pt.On(xs, g) : Vs()}
  +y1 = {Lj.Start(y0) : Vs()}
  +gs = {Cp.Gs(xs) : Le.Sets()}
  +ps = {Ps(xs, ws) : Vs()}
  +zs = {Me.With(U32, ps, G.Goes(), 0, 0) : Vs()}
  +rv = {T.room(vs, l) : Le.Room(vs)}
  +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
  +ly = {Mk.long.on(xs, g, lx) : Pt.Long(y0)}
  +ry = {T.room(y0, ly) : Le.Room(y0)}
  +l1 = {Cp.long.start(y0, ly) : Pt.Long(y1)}
  +lw = {Jo.long.sets(y1, ws, Jo.Found(), l1, j) : Pt.Long(ws)}
  +rw = {T.room(ws, lw) : Le.Room(ws)}
  +jp = {(gs, ({==}, ({==}, {==}))) : J.Sets(ws, ps, Go.Goto.vars())}
  +lp = {Jo.long.sets(ws, ps, Go.Goto.vars(), lw, jp) : Pt.Long(ps)}
  +rp = {T.room(ps, lp) : Le.Room(ps)}
  +go = {[G.Goes()] : Vs()}
  +jg = {([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==}))) : J.Sets(ps, zs, go)}
  +jz = {T.sets.then(y0, y1, zs, Jo.Begun(), List.append(&2, U32, Jo.Found(), List.append(&2, U32, Go.Goto.vars(), go)), Jo.start(y0), T.sets.then(y1, ws, zs, Jo.Found(), List.append(&2, U32, Go.Goto.vars(), go), j, T.sets.then(ws, ps, zs, Go.Goto.vars(), go, jp, jg))) : J.Sets(y0, zs, Jump.vars())}
  +lz = {Jo.long.sets(ps, zs, go, lp, jg) : Pt.Long(zs)}
  +rz = {T.room(zs, lz) : Le.Room(zs)}
  +nx = {U32.add(xl, 1) : U32}
  +more = {U32.is_ne(k, 0) : Bool}
  +hv = {Jump.vars() : Vs()}
  +hfp = {T.sets.stay(ps, zs, go, Ma.Fp(), alt, rp, {==}, jg, Le.knows(gs, ws, Ma.Fp(), alt, rw, {==}, {==})) : S.Vars.has(zs, Ma.Fp(), alt)}
  +hal = {T.sets.stay(ps, zs, go, Ma.Alt(), fp, rp, {==}, jg, Le.knows(gs, ws, Ma.Alt(), fp, rw, {==}, {==})) : S.Vars.has(zs, Ma.Alt(), fp)}
  +all = {(T.sets.stay(y0, zs, hv, Ma.Code(), J.Goto(), ry, {==}, jz, Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc)), (T.sets.stay(ps, zs, go, Ma.Many.var(), 1, rp, {==}, jg, Le.knows(gs, ws, Ma.Many.var(), 1, rw, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.Next(), nx, rp, {==}, jg, Le.knows(gs, ws, Ma.Next(), nx, rw, {==}, {==})),
    (T.sets.stay(y0, zs, hv, Ma.Left(), k, ry, {==}, jz, Ct.on.has(xs, g, lx, Ma.Left(), {==}, {==})), (T.sets.stay(ps, zs, go, Ma.To(), alt, rp, {==}, jg, Le.knows(gs, ws, Ma.To(), alt, rw, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.PD(), e, rp, {==}, jg, Le.knows(gs, ws, Ma.PD(), e, rw, {==}, {==})),
      (T.sets.stay(ps, zs, go, Ma.RL(), yl, rp, {==}, jg, Le.knows(gs, ws, Ma.RL(), yl, rw, {==}, {==})), (T.sets.stay(ps, zs, go, Ma.RH(), yh, rp, {==}, jg, Le.knows(gs, ws, Ma.RH(), yh, rw, {==}, {==})), Unit{})))))))) : Le.Has.all(Te.Us(nx, k, alt, e, yl, yh), zs)}
  +qs = {Le.Puts(Te.New(more, nx, k, alt, e), zs) : Vs()}
  +je = {Te.sets(more, zs, nx, k, alt, e) : J.Sets(zs, qs, Te.End.vars())}
  +ja = {T.sets.then(vs, y0, qs, List.append(&2, U32, Pt.Head.vars(), go), List.append(&2, U32, hv, Te.End.vars()), T.sets.then(vs, xs, y0, Pt.Head.vars(), go, jx, Pt.on(xs, g)), T.sets.then(y0, zs, qs, hv, Te.End.vars(), jz, je)) : J.Sets(vs, qs, All.vars())}
  +ay = {Cm.put(xs, g, G.Again(), 0, {==}, T.sets.stay(vs, xs, Pt.Head.vars(), G.Again(), 0, rv, {==}, jx, ag)) : S.Vars.has(y0, G.Again(), 0)}
  (qs, (Lb.quiet.run(ps, v, zs, v, qs, Last(xs, v), T.sets.stay(y0, zs, hv, G.Again(), 0, ry, {==}, jz, ay), Te.ends(more, zs, v, nx, k, alt, e, yl, yh, rz, all, i1, i2, {==})),
    ((ja, Pt.given.writes(v, alt, e, yl, yh, i1, i2)), (Pt.placed(more, zs, nx, k, alt, e, rz), (T.sets.stay(zs, qs, Te.End.vars(), Ma.Fp(), alt, rz, {==}, je, hfp), T.sets.stay(zs, qs, Te.End.vars(), Ma.Alt(), fp, rz, {==}, je, hal))))))

# The plain turn
# --------------

def same.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs(), +p0: Vs(), +v2: Mm.Buffers, +l: Pt.Long(vs), a: Pv.Valued(vs, v, xs, p0, v2), h: Out(vs, v, xs, ws, qs)) -> Pv.Same.turn(p0, v2, qs, Last(xs, v)):
  match h:
    case Tuple{_, Tuple{Tuple{+j, _}, +m}}:
      Pv.same.turn(vs, v, xs, p0, v2, qs, Last(xs, v), All.vars(), l, a, (v, (Bk.none(v), {==})), j, {==}, {==}, m)
