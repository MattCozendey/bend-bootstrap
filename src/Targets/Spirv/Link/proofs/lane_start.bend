# Where the walk of a lane starts
# ===============================
#
# What the link asks of the slice of a lane between two turns, clause by clause (Stands): the state of ./contracts.bend with nobody below the lane, in a control that is one slice. FACT start: a lane that stands so, before the first
# instruction of a function and with its words in the frame, is a start of ./ins_turns.bend. FACT stays: a state of the link stands so, when control still is one slice.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Machine/proofs/group.bend as G
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/walk.bend as Hw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ./cells.bend as Ce
import ./frames.bend as Fr
import ./grow.bend as Gw
import ./ins.bend as I
import ./ins_hop.bend as H
import ./ins_turns.bend as Tu
import ./lane_floor.bend as Fl
import ./rel.bend as Re
import ./state.bend as St

# control is one slice
def Slice(+top: Nat, +v: Mm.Buffers) -> Data:
  K.P2({W.Size(v, 0) == Some{Gr.U(G.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, {N.fits(Nu.n30(), G.Slice.size(Nat.double(top))) == True{} : Bool})

# no question is open, and the program has frames of two words
def Quiet(+two: U32, +v: Mm.Buffers) -> Data:
  K.P2(Ov.Reads(v, 0, 0, 0), K.P2(Ov.Reads(v, 0, 1, 0), K.P2(Ov.Reads(v, 0, 5, 0), Ov.Reads(v, 3, 4, two))))

# the memory, the registers and the arrays of Native are there. The words of the arrays that nobody uses are 0
def Holds(+ev: I.Env, +st: I.St, +v: Mm.Buffers) -> Data:
  K.P2(St.Is(I.Env.n(ev), I.St.nt(st, ev, Nil{}), v), K.P2(Ce.FlatZero(v, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(I.St.ws(st), Nt.Flat.at())))),
    K.P2(Gw.SizeBound(v, 1, I.Env.most(ev)), K.P2(Gw.SizeBound(v, 2, I.Env.most(ev)), K.P2(Li.Le(1n, I.St.pg(st)), Li.Le(Nv.Wds.length(I.St.gs_r(st)), 8n))))))

def Stands(+ev: I.Env, +st: I.St, +v: Mm.Buffers) -> Data:
  K.P2(Slice(I.Env.top(ev), v), K.P2(Quiet(I.Env.two(ev), v), Holds(ev, st, v)))

def state(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +bank: Bool, +us: List<&2, Nt.Wd>, h: Stands(ev, st, v), ws: St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank))) -> H.SI(ev, H.Low(), bank, us, st, v):
  ((+sz, +fit), ((r0, (r1, (r5, +r4))), (sis, rest))) = h
  (((Fl.big(v, I.Env.top(ev), sz, fit), (r0, (r1, r4))), (Fl.room(v, I.Env.top(ev), sz, fit, r4), (sis, (ws, Fl.floor(I.Env.n(ev), I.Env.top(ev), v))))), (r5, rest))

# up: whether the lane is in a dispatch, with left turns after the next one
def start(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +bank: Bool, +at_f: U32, +up: Bool, +left: U32, +o: Lv.Other, +b: Nat, +ts: Tu.Rounds(), +gs: Tu.Grants(), +hx: {I.Env.xs(ev) == Nil{} : Md.Bytes()},
  h: Stands(ev, st, v), ws: St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank)), pl: Re.Place.at(I.Env.n(ev), f, at_f), bu: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  H.Comes(f, us, ev, H.Low(), st, v, gs, Hw.Start(Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, v}, o), v, b, ts, gs, I.Env.qs(ev))):
  %hx : H.Comes(f, us, ev, H.Low(), st, v, gs, Md.Cfg.on{Lv.Vars(T.Kept{Bool.pick(U32, up, 1, 0), left, U32.add(at_f, 1), U32.from_nat(Fr.Fp(1n, I.Env.top(ev), bank)), U32.from_nat(Fr.Alt(1n, I.Env.top(ev), bank)), 1, I.Env.two(ev), 4294967295, v}, o), v, b, Md.Rest{ts, gs, _, I.Env.qs(ev)}})
  (bank, (at_f, (pl, (state(ev, st, v, bank, us, h, ws), (up, (left, (b, (ts, ((o, {==}), bu)))))))))

def stays(+ev: I.Env, +st: I.St, +v: Mm.Buffers, +bank: Bool, +us: List<&2, Nt.Wd>, +sl: Slice(I.Env.top(ev), v), h: H.SI(ev, H.Low(), bank, us, st, v)) -> K.P2(Stands(ev, st, v), St.Words(us, I.Env.n(ev), v, 0, Fr.Fp(1n, I.Env.top(ev), bank))):
  (((_, (r0, (r1, r4))), (_, (sis, (ws, _)))), (r5, rest)) = h
  ((sl, ((r0, (r1, (r5, r4))), (sis, rest))), ws)
