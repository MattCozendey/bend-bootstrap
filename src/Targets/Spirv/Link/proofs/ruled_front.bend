import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./block.bend as Bl
import ./buffers.bend as Bf
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./state.bend as St
import ./frames.bend as Fr
import ./refs.bend as Rf
import ./may_slots.bend as Ms
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/writes.bend as W
import ./layout.bend as Ly
import ./control.bend as Ct
import ./ruled_control.bend as Ctq
import ./exp.bend as Ex
import ./ruled_exp.bend as Exq
import ./ruled_host_step.bend as Hsq
import ./contracts.bend as Ic
import ./ins_step.bend as Is
import ./ruled_ins_step.bend as Isq
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/turn_memory.bend as Mt
import ./lead.bend as Own
import ./ruled_keep.bend as Kq
import ./ruled_lead.bend as Ldq
import ../../Machine/proofs/host/rule_mark.bend as Rm
import ../../Machine/impl.bend as Ma

# Two steps of a marked call
# ==========================

# The plain step over the mark
# ----------------------------

def front.on(+ru: Qr.Rule, +d: U32, +c: Md.Cfg, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +su: {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, +pl: Rm.Plain(m, two, Sp.Rest(ts, io)), up: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)), h: Ldq.Reads(ru, two, d, m, pc, fp)) ->
  Sp.At(Qr.Step(ru, c, most), m, U32.add(pc, d), fp, alt, sp, two, acc, io):
  (+xl, (+xh, (+yl, (+yh, r)))) = h
  Rm.going(ru, c, left, two, pc, fp, alt, sp, acc, m, U32.add(pc, d), fp, alt, sp, acc, m, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up, pl,
    Rm.front(ru, 189, two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m, False{}, U32.add(pc, d), fp, alt, sp, acc, d, xl, xh, fp, m, r, Own.does(two, pc, fp, alt, sp, acc, 0, d, xl, xh, yl, yh, m), ({==}, {==}), su, {==}, {==}, {==}))

# LEMMA
def front(+ru: Qr.Rule, +i: Nat, +d: U32, +c: Md.Cfg, +m: Mm.Buffers, +top: Nat, +dp: Nat, +bank: Bool, +two: U32, +pc: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hi4: Li.Le(1n+i, top), +r4: F.At(m, 3, 4, two), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+dp, Nu.n16()), hf: Ly.Skip(i, d, m, pc),
  +su: {Mk.Sure(m, U32.to_nat(two), pc) == True{} : Bool}, +pl: Rm.Plain(m, two, Sp.Rest(ts, io)),
  up: Aw.Up(c, m, left, pc, U32.from_nat(Fr.Fp(dp, top, bank)), U32.from_nat(Fr.Alt(dp, top, bank)), U32.from_nat(dp), two, acc, b, Sp.Rest(ts, io))) ->
  Sp.At(Qr.Step(ru, c, most), m, U32.add(pc, d), U32.from_nat(Fr.Fp(dp, top, bank)), U32.from_nat(Fr.Alt(dp, top, bank)), U32.from_nat(dp), two, acc, io):
  front.on(ru, d, c, m, two, pc, U32.from_nat(Fr.Fp(dp, top, bank)), U32.from_nat(Fr.Alt(dp, top, bank)), U32.from_nat(dp), acc, left, b, ts, io, most, su, pl, up,
    Ldq.ins(ru, two, i, d, m, pc, U32.from_nat(Fr.Fp(dp, top, bank)), hf, Ldq.slot(ru, two, m, top, dp, bank, i, pc, r4, hr, hsp, hi4), Ldq.slot(ru, two, m, top, dp, bank, 0n, pc, r4, hr, hsp, Own.one(i, top, hi4))))

# The return
# ----------

def no.words(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, h: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Sp.Inv(n, top, two, s, Nil{}, cs, bank, m):
  (a, (b, (c, (_, e)))) = h
  (a, (b, (c, (Unit{}, e))))

def no.state(+n: Re.Nums, +top: Nat, +two: U32, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +most: U32, +h: Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most)) -> Ic.StateInv(n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, cs, bank, m, most):
  Is.state_inv.of_same125(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, Nil{}, cs, cs, bank, bank, m, m, most, ({==}, ({==}, {==})), no.words(n, top, two, Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}}, vs, cs, bank, m, Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, cs, bank, m, most, h)), h)

# LEMMA: the return of the word w. What the words of the callee are does not matter any more
def back(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +ws_m: List<&2, Nt.Wd>, +gs_r: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +pc2: U32, +bank2: Bool, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +re: Cd.Ref, +xs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hvs2: Li.Le(1n+Nv.Wds.length(vs2), top), +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), Nu.n16()),
  +hsi: Ic.StateInv(n, top, U32.from_nat(Nat.double(top)), ws_m, gs_r, pg, Md.Max(most), vs, Con{Fr.Saved{pc2, bank2, vs2}, cs}, bank, m, most),
  hx: Ctq.RefHolds(ru, U32.from_nat(Nat.double(top)), re, n, w, m, Fr.Fp(1n+List.length(&2, Fr.Saved, cs), top, bank)),
  hdat: F.At(m, 3, U32.add(pc2, 3), U32.from_nat(Nv.Wds.length(vs2))),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.return{}, re, Cd.Ref.any{}, 0, Cd.Word32.k{0}}, xs}, n, m, pc, kc),
  at: Sp.At(c, m, pc, U32.from_nat(Fr.Fp(1n+List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(1n+List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(1n+List.length(&2, Fr.Saved, cs)), U32.from_nat(Nat.double(top)), acc, io)) ->
  Isq.RetOut5(ru, 2n, n, top, ws_m, gs_r, pg, Nt.Wds.snoc(vs2, w), cs, bank2, pc2, c, m, acc, io, most):
  +two = U32.from_nat(Nat.double(top))
  +c2 = {Con{Fr.Saved{pc2, bank2, vs2}, cs} : List<&2, Fr.Saved>}
  +s = {Nt.State{ws_m, gs_r, pg, Md.Max(most), Nil{}} : Nt.State}
  +si = no.state(n, top, two, ws_m, gs_r, pg, vs, c2, bank, m, most, hsi)
  +hi = Ic.state_inv.inv(n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, c2, bank, m, most, si)
  Isq.ret.step5.fin(ru, 0n, n, top, ws_m, gs_r, pg, Nil{}, pc2, bank2, vs2, w, cs, bank, c, 0n, m, m, acc, io, most, {==}, Kq.refl(m), si,
    Isq.return.step5(ru, n, top, s, Nil{}, pc2, bank2, vs2, cs, bank, re, Cd.Word32.k{0}, w, xs, c, m, pc, kc, acc, io, most,
      Ic.state_inv.gs8(n, top, two, ws_m, gs_r, pg, Md.Max(most), vs, c2, bank, m, most, hsi), K.le.add(0n, top), hvs2, hsp, hi, Ic.state_inv.r5(n, top, two, ws_m, gs_r, pg, Md.Max(most), Nil{}, c2, bank, m, most, si), hx, hdat, hb, at))
