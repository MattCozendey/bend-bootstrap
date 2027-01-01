# A turn of the kind calls in the state
# =====================================
#
# The premises of LEMMA ran of ./lanes_calls_ran.bend, from what the state says of the lane. LEMMA ran: the lane is at work (Lane of ./lanes_behind_ground.bend), its turn has run (Turn of ./lanes_behind_walk.bend), and it is at the next known call.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_firm.bend as Fm
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_lane.bend as Ln
import ./lanes_behind_sure.bend as Su
import ./lanes_behind_walk.bend as Wk
import ./lanes_bulk.bend as Blk
import ./lanes_calls_late.bend as Cl
import ./lanes_calls_ran.bend as Cr
import ./lanes_calls_slot.bend as Cs
import ./lanes_calls_start.bend as Ca
import ./lanes_calls_turn.bend as Ct
import ./lanes_follow_front.bend as Ff
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_inside_view.bend as Iv
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_quits_saves.bend as Qs
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Rd
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_walk_turn.bend as Wt

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The machine, in all variables of the lane
# -----------------------------------------

def up(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +i: U32, +x: U32, h: S.Vars.has(vm, i, x)) -> S.Vars.has(Gt.Lane.vars(vm, more), i, x):
  Gt.wide.exp(Ma.V(i), vm, more, v, x, h)

def cpu(d: S.Cpu, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, h: S.Vars.cpu(vm, d)) -> S.Vars.cpu(Gt.Lane.vars(vm, more), d):
  match d h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+e, +f}}}}:
      (up(vm, more, v, Ma.Pc(), pc, a), (up(vm, more, v, Ma.Fp(), fp, b), (up(vm, more, v, Ma.Alt(), alt, c), (up(vm, more, v, Ma.Sp(), sp, e), up(vm, more, v, Ma.Acc(), acc, f)))))

# the program of the walk is that of the lane
def code(g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +w: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: Vs(), +v: Mm.Buffers,
  h: Ah.Goes.on(g, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ys}, Ah.Now{j, zh, w, t, last}, vm, v)) -> Gc.And({Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Mb()}, S.Vars.cpu(vm, zh)):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +mk} Tuple{_, Tuple{Tuple{Tuple{+cp, _}, Tuple{Tuple{_, +ur}, +an}}, Tuple{+nk, Tuple{Tuple{_, +vw}, +sc}}}}:
      (Equal.sym(Mb(), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), Su.code(l, y, ks, ys, N.Task.count(own, es, ns), s, two, last, w, t, v, ((ur, an), (nk, (vw, sc))))), cp)

# The late value
# --------------

def Lates(+x: Me.St) -> Data:
  Hp.Ex(U32, q => Gc.And(L.Var(x, G.Late.var(), q), Cl.Some.late(q)))

def lates(+x: Me.St, h: L.Learns(x)) -> Lates(x):
  match h:
    case Inl{+a}:
      (0, (a, Inl{{==}}))
    case Inr{Inl{+a}}:
      (1, (a, Inr{Inl{{==}}}))
    case Inr{Inr{Tuple{Tuple{+a, _}, _}}}:
      (2, (a, Inr{Inr{{==}}}))

# what the turn asks of the lane. w: the count of the variables, q: the late value
def Asked(+vs: Vs(), +w: U32, +q: U32) -> Data:
  Gc.And(Gc.And(S.Vars.has(vs, G.Stage(), 0), S.Vars.has(vs, G.Again(), 0)), Ct.Starts(vs, w, q))

def asked.of(+x: Me.St, +w: U32, +st: L.Var(x, G.Stage(), 0), +hw: L.Var(x, G.Vars(), w), +fl: L.Var(x, G.Fail(), 0), +go: L.Var(x, G.Goes(), 0), +ag: L.Var(x, G.Again(), 0), h: Lates(x)) -> Hp.Ex(U32, q => Gc.And(Gc.And(L.Var(x, G.Stage(), 0), L.Var(x, G.Again(), 0)), Gc.And(Gc.And(L.Var(x, G.Vars(), w), L.Var(x, G.Fail(), 0)), Gc.And(Gc.And(L.Var(x, G.Goes(), 0), L.Var(x, G.Late.var(), q)), Cl.Some.late(q))))):
  (+q, h1) = h
  (+a, +b) = h1
  (q, ((st, ag), ((hw, fl), ((go, a), b))))

def asked(+h: L.Here, +vs: Vs(), +bs: Mm.Buffers, w: I.Works(h, Me.St{vs, bs})) -> Hp.Ex(U32, w => Hp.Ex(U32, q => Asked(vs, w, q))):
  match w:
    case Tuple{+st, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+hw, _}}}}, Tuple{_, Tuple{_, Tuple{+fl, Tuple{+go, Tuple{+ag, Tuple{+le, _}}}}}}}, _}}}:
      (Gr.U(M.Turn.w(L.Here.t(h))), asked.of(Me.St{vs, bs}, Gr.U(M.Turn.w(L.Here.t(h))), st, hw, fl, go, ag, lates(Me.St{vs, bs}, le)))

# The pass
# --------

# the variables of the lane behind the plain turn of the machine
def After(+vs: Vs(), +ws: Vs()) -> Vs():
  Gt.Lane.vars(ws, Blk.Of.lane(vs))

def turn(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +v2: Mm.Buffers, +ec: {vs == Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)) : Vs()}, +f: Gt.Full(Blk.Of.machine(vs)), +r: J.Runs(Ma.Turn(), Blk.Of.machine(vs), v, ws, v2)) -> J.Runs(Ma.Turn(), vs, v, After(vs, ws), v2):
  %Equal.sym(Vs(), vs, Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)), ec) : J.Runs(Ma.Turn(), _, v, After(vs, ws), v2)
  Gt.wide.run(Ma.Turn(), 0, 0, Blk.Of.machine(vs), Blk.Of.lane(vs), v, ws, v2, {==}, f, r)

def framed(+n: Lr.Nums, +top: Nat, +e: Ss.Call, z: S.Cpu, +ws: Vs(), +more: Vs(), +v2: Mm.Buffers, cp: S.Vars.cpu(ws, z), h: Ca.Cpu.started(n, top, e, z)) -> Hp.Ex(U32, a => Gc.And(S.Vars.has(Gt.Lane.vars(ws, more), Ma.Fp(), a), Cs.Framed(top, a))):
  match z cp h:
    case S.Cpu{_, +fp, _, _, _} Tuple{_, Tuple{+b, _}} Tuple{+f, _}:
      (fp, (up(ws, more, v2, Ma.Fp(), fp, b), f))

def ran.to(+h: L.Here, +top: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, late: Cl.Ends(h, Me.St{vs, bs}), +dq: Fm.Deeds(L.Deed.calls{}, L.Here.n(h), Me.St{vs, bs}), +ws: Vs(), +v2: Mm.Buffers, +d: S.Cpu, +w: U32, +q: U32, +start: U32, +size: Nat, +ec: {vs == Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)) : Vs()}, +f: Gt.Full(Blk.Of.machine(vs)), +l: Pt.Long(vs), +se: V.Sees(vs, v, bs, start, size), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat},
  +cp: S.Vars.cpu(Blk.Of.machine(vs), d), +aim: Ai.Aims(top, d, v), +run: J.Runs(Ma.Turn(), Blk.Of.machine(vs), v, ws, v2), +sy: Ln.Steady(v2), +as: Asked(vs, w, q), hf: Hp.Ex(U32, a => Gc.And(S.Vars.has(After(vs, ws), Ma.Fp(), a), Cs.Framed(top, a)))) -> Cr.Ran(two, top, vs, v, After(vs, ws), v2):
  match as hf:
    case Tuple{Tuple{+st, +ag}, +ss} Tuple{+a, +fr}:
      Cr.ran(two, top, d, vs, v, After(vs, ws), v2, a, q, xs => hd => jx => Ct.met(h, vs, bs, late, v, start, size, xs, w, q, l, ss, se, hd, jx, dq), l, (%Equal.sym(Vs(), vs, Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)), ec) : La.Fits(_); Ff.fits(Blk.Of.machine(vs), Blk.Of.lane(vs), f)), sz, sm, e2, st, ag,
        (%Equal.sym(Vs(), vs, Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)), ec) : S.Vars.cpu(_, d); cpu(d, Blk.Of.machine(vs), Blk.Of.lane(vs), v, cp)), aim, turn(vs, v, ws, v2, ec, f, run), sy, fr)
