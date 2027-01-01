# A trapped jump, for each kind
# ==============================
#
# LAW trap: Trap.law of ./lanes_behind_goes.bend for each kind, from LEMMA falls of ./lanes_trap_falls.bend, when the pass is known up to its stop (Site.law) and the program itself is not stuck (Alone.law).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/passes.bend as Pa
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_after.bend as Af
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_goes.bend as Go2
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_op.bend as Op
import ./lanes_bulk.bend as Blk
import ./lanes_fails_law.bend as Fa
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_wide.bend as Wi
import ./lanes_room.bend as Ro2
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_trap_falls.bend as Tf2
import ./lanes_trap_law.bend as Law
import ./lanes_words.bend as Lw

def Vs() -> Data:
  List<&2, U32>

# The pass of a trapped jump: where it stops, and what it wrote until then
def Site(+h: L.Here, +x: Me.St) -> Data:
  Hp.Ex(Wi.Ps(), ps => Hp.Ex(Me.St, y => Gc.And(Gc.And({L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, L.Stopped(L.Here.n(h), y)), Gc.And(Law.Fell(ps, x, y), Gc.And(Qpr.Pr(L.Here.l(h), ps, L.Here.two(h), C.St.bs(x)), Fa.Lent(C.St.vs(x)))))))

# the lane has the task of the program itself
def First(+own: Maybe<&2, S.Own>) -> Data:
  {own == None{} : Maybe<&2, S.Own>}

# PREMISE, of each kind: a lane with an offer stands at the stop of its pass
def Site.law(+q0: L.Deed) -> Type:
  @+bl: S.Blocks() -> @+nu: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+mk: Lw.Marks() -> @+q: Ss.Fix -> @+s0: Fl.Step -> @+r: U32 -> @+e0: U32 -> @+wd: Nat -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a0: S.All -> @+j0: N.Far -> @+b0: Mm.Buffers -> @+i: N.Far -> @+m1: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+s: S.Space -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+u: Me.St -> @+tx: St.Ts() -> @+ty: St.Ts() -> @+sd: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+k: Nt.Wd -> @+z: S.Cpu -> @+b: Mm.Buffers -> @+m0: H.Mem() -> @+ks: H.Spots() -> @+hs: N.Halfs() -> @+ns: List<&2, S.Noted> -> @+ys: N.Halfs() -> @+j: Nat -> @+zh: S.Cpu -> @+wh: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+ws: Vs() -> @+v2: Mm.Buffers ->
    Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)) -> Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s) -> Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}) -> Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)) -> Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))) -> Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) -> Go2.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es) -> {Me.Code.run(Ma.Turn(), 0, 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs)) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>} -> Op.Traps(v2) -> Gc.Alt(First(own), Site(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}))

# PREMISE, for all kinds: the program itself is not stuck, so the lane of its task has no trapped jump
def Alone.law(+q0: L.Deed) -> Type:
  @+bl: S.Blocks() -> @+nu: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+mk: Lw.Marks() -> @+q: Ss.Fix -> @+s0: Fl.Step -> @+r: U32 -> @+e0: U32 -> @+wd: Nat -> @+d: M.Disp -> @+l: Nat -> @+w0: Nat -> @+most: Nat -> @+a0: S.All -> @+j0: N.Far -> @+b0: Mm.Buffers -> @+i: N.Far -> @+m1: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+ss: List<&2, S.Lane> -> @+s: S.Space -> @+vs: Vs() -> @+bs: Mm.Buffers -> @+u: Me.St -> @+tx: St.Ts() -> @+ty: St.Ts() -> @+sd: List<&2, S.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+k: Nt.Wd -> @+z: S.Cpu -> @+b: Mm.Buffers -> @+m0: H.Mem() -> @+ks: H.Spots() -> @+hs: N.Halfs() -> @+ns: List<&2, S.Noted> -> @+ys: N.Halfs() -> @+j: Nat -> @+zh: S.Cpu -> @+wh: Mm.Buffers -> @+t: Mm.Buffers -> @+last: Bool -> @+ws: Vs() -> @+v2: Mm.Buffers ->
    M.Right(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}) -> N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) -> Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)) -> Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s) -> Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}) -> Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)) -> Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))) -> Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}) -> Go2.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es) -> {Me.Code.run(Ma.Turn(), 0, 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs)) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>} -> Op.Traps(v2) -> First(own) -> Empty

def site(room: Ro2.Room.law(), h: L.Here, +x: Me.St, +u: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, me: N.Means(L.Here.t(h), a), +wi: I.Wide(h), +wk: I.Works(h, x), +sv: I.Saves(h, x, u), +old: I.Old(h, a, i, C.St.bs(u)), ow: Sk.With(Some{cs}, h, i, a, C.St.bs(u)), s: Site(h, x)) -> Sk.Goes(h, x, u, a, Some{cs}):
  match s:
    case Tuple{+ps, Tuple{+y, Tuple{Tuple{+rn, +sp}, Tuple{+fe, Tuple{+pr, +lt}}}}}:
      Tf2.falls.of(room, ps, h, x, u, a, i, cs, y, me, wi, wk, sv, old, ow, rn, sp, fe, pr, lt)

def told(+q0: L.Deed, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +ws: Vs(), +v2: Mm.Buffers, room: Ro2.Room.law(), alone: Alone.law(q0), ri: M.Right(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), +bd: Lc.Bound(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), +gr: Bg.Ground(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +dq: Fm.Deeds(q0, L.Here.n(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0)), Me.St{vs, bs}), +ld: Go2.Lead(Blk.Of.machine(vs), Qs.At(l, two, bs), own, c, es), +rn: {Me.Code.run(Ma.Turn(), 0, 0, 0, Blk.Of.machine(vs), Qs.At(l, two, bs)) == Some{Me.St{ws, v2}} : Maybe<&2, Me.St>}, +tr: Op.Traps(v2), ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), st: Bg.State(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es), si: Gc.Alt(First(own), Site(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}))) -> Sk.Goes(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), Some{S.Cells{m1, shown, notes, ss}}):
  match ln st si:
    case _ _ Inl{+e}:
      Empty.absurd(Sk.Goes(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), Some{S.Cells{m1, shown, notes, ss}}), alone(bl)(nu)(y)(top)(two)(mk)(q)(s0)(r)(e0)(wd)(d)(l)(w0)(most)(a0)(j0)(b0)(i)(m1)(shown)(notes)(ss)(s)(vs)(bs)(u)(tx)(ty)(sd)(ck)(own)(c)(es)(k)(z)(b)(m0)(ks)(hs)(ns)(ys)(j)(zh)(wh)(t)(last)(ws)(v2)(ri)(me)(bd)(gr)(sr)(go)(wa)(dq)(ld)(rn)(tr)(e))
    case Tuple{_, Tuple{_, Tuple{+wk, +sv}}} Tuple{Tuple{+old, _}, Tuple{+op, _}} Inr{+sf}:
      site(room, St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, me, bd, wk, sv, old, Af.with(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, l, w0, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, C.St.bs(u), d, most, a0, j0, b0, op), sf)

# LAW, of each kind
def trap(+q0: L.Deed, room: Ro2.Room.law(), site: Site.law(q0), alone: Alone.law(q0)) -> Go2.Trap.law(q0):
  +bl => +nu => +y => +top => +two => +mk => +q => +s0 => +r => +e0 => +wd => +d => +l => +w0 => +most => +a0 => +j0 => +b0 => +i => +m1 => +shown => +notes => +ss => +s => +vs => +bs => +u => +tx => +ty => +sd => +ck => +own => +c => +es => +k => +z => +b => +m0 => +ks => +hs => +ns => +ys => +j => +zh => +wh => +t => +last => +ws => +v2 => ri => me => +bd => +gr => +sr => +go => +wa => +dq => +ld => +rn => +tr =>
    told(q0, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, ws, v2, room, alone, ri, me, bd, gr, sr, go, wa, dq, ld, rn, tr, Go2.lane.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), Go2.state.of(bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, vs, bs, u, tx, ty, sd, ck, own, c, es, gr), site(bl)(nu)(y)(top)(two)(mk)(q)(s0)(r)(e0)(wd)(d)(l)(w0)(most)(a0)(j0)(b0)(i)(m1)(shown)(notes)(ss)(s)(vs)(bs)(u)(tx)(ty)(sd)(ck)(own)(c)(es)(k)(z)(b)(m0)(ks)(hs)(ns)(ys)(j)(zh)(wh)(t)(last)(ws)(v2)(bd)(gr)(sr)(go)(wa)(dq)(ld)(rn)(tr))
