# The pass of a return to the join that the lane waits for
# ========================================================
# On what the lane sees of its slice, from Met of ./lanes_value_met.bend: Jumps finds the frame that the lane watches, and the join that it waits for is done: Join is 1. Nothing else changes. LEMMA four gives what ./lanes_jump_steps.bend asks of a jump, LEMMA out the quiet end.
# The way is the one of ./lanes_calls_pass.bend and ./lanes_calls_end.bend, with Join among the words that Jumps sets

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_back.bend as Bk2
import ./lanes_behind_keeps.bend as Bk
import ./lanes_call_mark.bend as Cm
import ./lanes_calls_mark.bend as Mk
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_turn.bend as Ct
import ./lanes_goto.bend as Go
import ./lanes_joins.bend as Jo
import ./lanes_jump_op.bend as Jr
import ./lanes_jump_steps.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_jumps_proof.bend as Jp
import ./lanes_lane_call.bend as Lc
import ./lanes_last_behind.bend as Lb
import ./lanes_last_jump.bend as Lj
import ./lanes_pass_behind.bend as Bh
import ./lanes_plain_goto.bend as Pg
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Back() -> Bh.Jump:
  Mk.Back()

def Found() -> Vs():
  List.append(&2, U32, Jo.Found(), [G.Join()])

def Goes(+ys: Vs(), +v: Mm.Buffers, +ws: Vs(), +xl: U32, +yl: U32, +yh: U32) -> Data:
  Gc.And(J.Runs(G.Before(), Lj.Start(ys), v, ws, v), Gc.And(J.Sets(Lj.Start(ys), ws, Found()), Gc.And(Gc.And(S.Vars.has(ws, G.KL(), yl), S.Vars.has(ws, G.KH(), yh)), Gc.And(S.Vars.has(ws, G.KF(), xl), S.Vars.has(ws, G.Goes(), 1)))))

def start.has(+ys: Vs(), +i: U32, +x: U32, +l: Pt.Long(ys), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +h: S.Vars.has(ys, i, x)) -> S.Vars.has(Lj.Start(ys), i, x):
  T.sets.stay(ys, Lj.Start(ys), Jo.Begun(), i, x, T.room(ys, l), f, Jo.start(ys), h)

def long.start(+ys: Vs(), +l: Pt.Long(ys)) -> Pt.Long(Lj.Start(ys)):
  Jo.long.sets(ys, Lj.Start(ys), Jo.Begun(), l, Jo.start(ys))

def stays(+ys: Vs(), +ws: Vs(), +i: U32, +x: U32, +l: Pt.Long(ys), +j: J.Sets(Lj.Start(ys), ws, Found()), +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +g: {Bt.Numbers.has(Found(), i) == False{} : Bool}, +h: S.Vars.has(ys, i, x)) -> S.Vars.has(ws, i, x):
  T.sets.stay(Lj.Start(ys), ws, Found(), i, x, T.room(Lj.Start(ys), long.start(ys, l)), g, j, start.has(ys, i, x, l, f, h))

# w: the frame that the lane watches
def goes.of(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +q: U32, +l: Pt.Long(ys), +f: {J.Jump.is_frame(yh) == True{} : Bool}, +hq: S.Vars.has(ys, G.Late.var(), q), +eq: {U32.and(q, 1) == 0 : U32}, +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), yl), +hp: S.Vars.has(ys, G.Phase(), 1), h: Cp.Way(ys, v, xl, yl, yh)) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  (+us, h1) = h
  (+j, h2) = h1
  (+a, h3) = h2
  (+b, h4) = h3
  (+c, h5) = h4
  (+d, run) = h5
  +lu = {Jo.long.sets(Lj.Start(ys), us, Jo.Found(), long.start(ys, l), j) : Pt.Long(us)}
  +ru = {T.room(us, lu) : Le.Room(us)}
  +ws = {Le.Puts(Bk2.Join.on(), us) : Vs()}
  +jw = {(Bk2.Join.on(), ({==}, ({==}, {==}))) : J.Sets(us, ws, [G.Join()])}
  +on = {Bk2.enters.run(us, v, yl, Cp.stays(ys, us, G.Join(), 0, l, j, {==}, {==}, hj), a, Cp.stays(ys, us, G.Watch(), yl, l, j, {==}, {==}, hw), Cp.stays(ys, us, G.Phase(), 1, l, j, {==}, {==}, hp)) : J.Runs(G.Back(), us, v, ws, v)}
  (ws, (run(ws)(v)((%Equal.sym(J.Way, J.Jump.way(J.Goto(), xl, yh, xl), J.Way.back{}, Jo.frame.way(J.Jump.is_frame(yh), xl, U32.is_eq(xl, xl), f, Q.eq.same(xl))) : J.Runs(J.Way.code(_), us, v, ws, v); on))(q)(T.sets.stay(us, ws, [G.Join()], G.Late.var(), q, ru, {==}, jw, Cp.stays(ys, us, G.Late.var(), q, l, j, {==}, {==}, hq)))(eq), (T.sets.then(Lj.Start(ys), us, ws, Jo.Found(), [G.Join()], j, jw),
    ((T.sets.stay(us, ws, [G.Join()], G.KL(), yl, ru, {==}, jw, a), T.sets.stay(us, ws, [G.Join()], G.KH(), yh, ru, {==}, jw, b)), (T.sets.stay(us, ws, [G.Join()], G.KF(), xl, ru, {==}, jw, c), T.sets.stay(us, ws, [G.Join()], G.Goes(), 1, ru, {==}, jw, d))))))

def goes.with(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +yl: U32, +yh: U32, +q: U32, +l: Pt.Long(ys), +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), yl), +hp: S.Vars.has(ys, G.Phase(), 1), a: Gc.And({J.Jump.is_frame(yh) == True{} : Bool}, Gc.And(S.Vars.has(ys, G.Late.var(), q), {U32.and(q, 1) == 0 : U32})), h: Cp.Way(ys, v, xl, yl, yh)) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  (+f, (+hq, +e)) = a
  goes.of(ys, v, xl, yl, yh, q, l, f, hq, e, hj, hw, hp, h)

# LEMMA
def goes(+ys: Vs(), +v: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +q: U32, +k: U32, +l: Pt.Long(ys), +h: Jo.Returns(ys, v, xl, xh, yl, yh, q, k), +hj: S.Vars.has(ys, G.Join(), 0), +hw: S.Vars.has(ys, G.Watch(), yl), +hp: S.Vars.has(ys, G.Phase(), 1)) -> Hp.Ex(Vs(), ws => Goes(ys, v, ws, xl, yl, yh)):
  goes.with(ys, v, xl, yl, yh, q, l, hj, hw, hp, Cp.and.of(ys, v, xl, xh, yl, yh, q, k, h), Cp.way(ys, v, xl, xh, yl, yh, q, k, l, h))

def Four(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs()) -> Data:
  Gc.And(Js.Four(Back(), vs, v, xs, J.Goto(), g, 0, ws, v, Le.Puts(Cp.Gs(xs), ws)), Goes(Pt.On(xs, g), v, ws, Cp.XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())))

def Fours(+vs: Vs(), +v: Mm.Buffers, +xs: Vs()) -> Data:
  Hp.Ex(U32, g => Hp.Ex(Vs(), ws => Four(vs, v, xs, g, ws)))

def on.keeps(+xs: Vs(), +g: U32, +ws: Vs(), +i: U32, +l: Pt.Long(xs), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Found()), +ok: Le.Yes(Le.Ok(i)), +ne: {U32.is_eq(G.Goes(), i) == False{} : Bool}, +f: {Bt.Numbers.has(Jo.Begun(), i) == False{} : Bool}, +h: {Bt.Numbers.has(Found(), i) == False{} : Bool}) -> S.Vars.has(ws, i, T.D(xs, i)):
  stays(Pt.On(xs, g), ws, i, T.D(xs, i), Mk.long.on(xs, g, l), j, f, h, Ct.on.has(xs, g, l, i, ok, ne))

def op.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hf: S.Vars.has(xs, G.Fail(), 0), +mk: J.Runs(Bh.Op(Back()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool},
  +rd: {Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()}, +h: Goes(Pt.On(xs, g), v, ws, Cp.XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()))) -> Four(vs, v, xs, g, ws):
  match h:
    case Tuple{+bef, Tuple{+j, _}}:
      +ys = {Pt.On(xs, g) : Vs()}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      +ly = {Mk.long.on(xs, g, lx) : Pt.Long(ys)}
      +ls = {long.start(ys, ly) : Pt.Long(Lj.Start(ys))}
      +lw = {Jo.long.sets(Lj.Start(ys), ws, Found(), ls, j) : Pt.Long(ws)}
      +op = {Jr.run(Back(), ws, Cp.XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), T.D(xs, Ma.PD()), T.D(xs, Ma.PE()), T.D(xs, Ma.Alt()), T.D(xs, Ma.Fp()), v, lw, on.keeps(xs, g, ws, Ma.XL(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.YL(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.YHi(), lx, j, {==}, {==}, {==}, {==}),
        on.keeps(xs, g, ws, Ma.PD(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.PE(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.Alt(), lx, j, {==}, {==}, {==}, {==}), on.keeps(xs, g, ws, Ma.Fp(), lx, j, {==}, {==}, {==}, {==}), rd) : J.Runs(Ma.Op.code(Bh.Jump.op(Back())), ws, v, Le.Puts(Cp.Gs(xs), ws), v)}
      (((head, (mk, (bef, op))), ((st, (hc, {==})), ((gn, (Le.with.same(xs, G.Goes(), 0, g, Le.there(xs, G.Goes(), T.room(xs, lx), {==})), (Cm.put(xs, g, G.Again(), 0, {==}, T.sets.stay(vs, xs, Pt.Head.vars(), G.Again(), 0, T.room(vs, l), {==}, jx, ag)), start.has(ys, Ma.Sp(), 1, ly, {==}, Cm.put(xs, g, Ma.Sp(), 1, {==}, sp))))),
        (T.sets.stay(Lj.Start(ys), ws, Found(), G.Taken(), 0, T.room(Lj.Start(ys), ls), {==}, j, Jo.taken(ys, T.room(ys, ly))), (stays(ys, ws, G.Fail(), 0, ly, j, {==}, {==}, Cm.put(xs, g, G.Fail(), 0, {==}, hf)), stays(ys, ws, Ma.Code(), J.Goto(), ly, j, {==}, {==}, Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc))))))), h)

def with.goes(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +sp: S.Vars.has(xs, Ma.Sp(), 1), +hf: S.Vars.has(xs, G.Fail(), 0), +mk: J.Runs(Bh.Op(Back()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool},
  +rd: {Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()}, h: Hp.Ex(Vs(), ws => Goes(Pt.On(xs, g), v, ws, Cp.XL(xs), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())))) -> Fours(vs, v, xs):
  (+ws, +k) = h
  (g, (ws, op.of(vs, v, xs, g, ws, l, jx, head, st, ag, hc, sp, hf, mk, gn, rd, k)))

# LEMMA. q: the late value; rd: the function takes as many words as the return says
def four(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +q: U32, +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +head: J.Runs(Ks.Turn.head(), vs, v, xs, v), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +rd: {Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Mu()},
  +hj: S.Vars.has(xs, G.Join(), 0), +hw: S.Vars.has(xs, G.Watch(), T.D(xs, Ma.YL())), +hp: S.Vars.has(xs, G.Phase(), 1), +mk: J.Runs(Bh.Op(Back()), xs, v, Pt.On(xs, g), v), +gn: {U32.is_ne(g, 0) == True{} : Bool},
  h: Jo.Returns(xs, v, Cp.XL(xs), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), q, T.D(xs, Ma.Left()))) -> Fours(vs, v, xs):
  match h:
    case Tuple{Tuple{+hc, _}, Tuple{Tuple{+hq, Tuple{+hk, Tuple{+sp, +hf}}}, +r3}}:
      +ys = {Pt.On(xs, g) : Vs()}
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
      with.goes(vs, v, xs, g, l, jx, head, st, ag, hc, sp, hf, mk, gn, rd, goes(ys, v, Cp.XL(xs), T.D(xs, Ma.XHi()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi()), q, T.D(xs, Ma.Left()), Mk.long.on(xs, g, lx),
        ((Cm.put(xs, g, Ma.Code(), J.Goto(), {==}, hc), (Ct.on.has(xs, g, lx, Ma.XL(), {==}, {==}), (Ct.on.has(xs, g, lx, Ma.XHi(), {==}, {==}), (Ct.on.has(xs, g, lx, Ma.YL(), {==}, {==}), Ct.on.has(xs, g, lx, Ma.YHi(), {==}, {==}))))),
          ((Cm.put(xs, g, G.Late.var(), q, {==}, hq), (Cm.put(xs, g, Ma.Left(), T.D(xs, Ma.Left()), {==}, hk), (Cm.put(xs, g, Ma.Sp(), 1, {==}, sp), Cm.put(xs, g, G.Fail(), 0, {==}, hf)))), r3)),
        Cm.put(xs, g, G.Join(), 0, {==}, hj), Cm.put(xs, g, G.Watch(), T.D(xs, Ma.YL()), {==}, hw), Cm.put(xs, g, G.Phase(), 1, {==}, hp)))

# The quiet end
# -------------

def Ps(+xs: Vs(), +ws: Vs()) -> Vs():
  Le.Puts(Cp.Gs(xs), ws)

def Last(+xs: Vs(), +v: Mm.Buffers) -> Mm.Buffers:
  St.After(Te.Given(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), T.D(xs, Ma.YL()), T.D(xs, Ma.YHi())), v)

def At(+xs: Vs()) -> U32:
  Te.Spot(T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))

def Jump.vars() -> Vs():
  List.append(&2, U32, Jo.Begun(), List.append(&2, U32, Found(), List.append(&2, U32, Go.Goto.vars(), [G.Goes()])))

def All.vars() -> Vs():
  List.append(&2, U32, List.append(&2, U32, Pt.Head.vars(), [G.Goes()]), List.append(&2, U32, Jump.vars(), Te.End.vars()))

# zs: the last state of the pass
def Out(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs()) -> Data:
  Gc.And(J.Runs(Lc.Quiet.code(), Ps(xs, ws), v, qs, Last(xs, v)), Gc.And(Gc.And(J.Sets(vs, qs, All.vars()), J.Writes(v, Last(xs, v), [At(xs), U32.add(At(xs), 1)], Nil{})),
    Gc.And(S.Vars.has(qs, Ma.Pc(), U32.add(Cp.XL(xs), 1)), Gc.And(S.Vars.has(qs, Ma.Fp(), T.D(xs, Ma.Alt())), S.Vars.has(qs, Ma.Alt(), T.D(xs, Ma.Fp()))))))

# LEMMA
def out(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +j: J.Sets(Lj.Start(Pt.On(xs, g)), ws, Found()), +i1: W.In(v, 0, At(xs)), +i2: W.In(v, 0, U32.add(At(xs), 1))) -> Hp.Ex(Vs(), qs => Out(vs, v, xs, ws, qs)):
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
  +l1 = {long.start(y0, ly) : Pt.Long(y1)}
  +lw = {Jo.long.sets(y1, ws, Found(), l1, j) : Pt.Long(ws)}
  +rw = {T.room(ws, lw) : Le.Room(ws)}
  +jp = {(gs, ({==}, ({==}, {==}))) : J.Sets(ws, ps, Go.Goto.vars())}
  +lp = {Jo.long.sets(ws, ps, Go.Goto.vars(), lw, jp) : Pt.Long(ps)}
  +rp = {T.room(ps, lp) : Le.Room(ps)}
  +go = {[G.Goes()] : Vs()}
  +jg = {([Le.Known{G.Goes(), 0}], ({==}, ({==}, {==}))) : J.Sets(ps, zs, go)}
  +jz = {T.sets.then(y0, y1, zs, Jo.Begun(), List.append(&2, U32, Found(), List.append(&2, U32, Go.Goto.vars(), go)), Jo.start(y0), T.sets.then(y1, ws, zs, Found(), List.append(&2, U32, Go.Goto.vars(), go), j, T.sets.then(ws, ps, zs, Go.Goto.vars(), go, jp, jg))) : J.Sets(y0, zs, Jump.vars())}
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

# LEMMA
def same.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs(), +p0: Vs(), +v2: Mm.Buffers, +l: Pt.Long(vs), a: Pv.Valued(vs, v, xs, p0, v2), h: Out(vs, v, xs, ws, qs)) -> Pv.Same.turn(p0, v2, qs, Last(xs, v)):
  match h:
    case Tuple{_, Tuple{Tuple{+j, _}, +m}}:
      Pv.same.turn(vs, v, xs, p0, v2, qs, Last(xs, v), All.vars(), l, a, (v, (Bk.none(v), {==})), j, {==}, {==}, m)

