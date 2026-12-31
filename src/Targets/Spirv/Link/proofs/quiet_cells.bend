import Base
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/quiet.bend as Sure
import ../../Machine/proofs/may.bend as My
import ./may_slots.bend as Ms
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./quiet_step.bend as Spq
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./quiet_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/quiet.bend as Qu
import ./cells.bend as Own

# Generated from cells.bend by handover/tools/quiet/gen.py: the same lemmas for steps that make no cell (../../Machine/proofs/host/quiet.bend)

def StepTo(+max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, max_k),
      K.P2(Bl.Same3(m, m3),
        K.P2(Own.SameMem(m, m3),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m3),
            Sp.InFrame(Sure.Steps(k, c, most), m3, pc2, sp, top, bank, two, acc2, io)))))>>

def wake.turn.fin(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sm_1: Own.SameMem(m, m1),
  hup: Aw.Up(Sure.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+m2, (+s3_2, (sm_2, (hi2, turn)))) = res
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qu.going(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Spq.steps.succ(k, c, most)) :
          Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, io);
        at2))))))

def wake.turn.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn.fin(n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, io, most, hk, s3_1, sm_1, hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn.go(n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, (hgs, (hvs, hsp)), hi,
    Hsq.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat),
    body)

def set.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: Li.Le(1n+i, 8n), +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hk: {N.fits(Nms.n31(), Nat.add(8n, i)) == True{} : Bool},
  rw: Re.Is(n, w, xl, xh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(8n, i)), xl, xh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +k = Nat.add(8n, i)
  +hge6 = Li.le([i], [], Li.E.k{6n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Unit{}, {==})
  +hp2 : {T.Puts(m1, 0, O.Left(U32.add(8, U32.from_nat(i)), 1n), xl, xh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Left(U32.add(8, U32.from_nat(i)), 1n), St.At(k), Own.at.reg8(i)) : {T.Puts(m1, 0, _, xl, xh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 0, St.At(k), xl, xh, m2, hp, {==}),
     (Own.same.mem.put(m1, 0, St.At(k), xl, xh, m2, hp, {==}),
      ((Wr.inv.put.reg(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, i, w, xl, xh, hp, hi8, hgs, hvs, hsp, rw, hi1),
        Sp.r5.put.ctl(m1, k, xl, xh, m2, hp, hk, hge6, r5_1)),
       Qu.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.add(8, U32.from_nat(i)), xl, xh, fp, m2,
         ins, Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, m2, hp2,
           (%Equal.sym(U32, O.Left(U32.add(8, U32.from_nat(i)), 1n), St.At(k), Own.at.reg8(i)) : My.Yes(My.Puts(two, _)); Ms.reg.puts(two, i, hi8))), ({==}, {==}), {==})))))

def set.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: Li.Le(1n+i, 8n), +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  rw: Re.Is(n, w, xl, xh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +k = Nat.add(8n, i)
  +hk_end = Li.le([i, Nat.mul(Nms.n16(), Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, (hi8, Unit{}), {==})
  +hk = Fr.room.fits(m1, top, k, hr1, hk_end)
  set.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, bounds, hk, rw, hi1, r5_1, ins,
    Fr.room.can(m1, top, k, xl, xh, hr1, hk_end))

def ins.set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: Li.Le(1n+i, 8n), +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  rw: Re.Is(n, w, xl, xh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      set.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, (hgs, (hvs, hsp)), rw, hi1, fins(m1)(ws1)(lw)))

def store.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eaddr: {U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  can: W.Can.two(m1, 1, St.At(b), yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp2 : {T.Puts(m1, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 1, St.At(b), yl, yh, m2, hp, {==}),
     (Own.same.mem.put(m1, 1, St.At(b), yl, yh, m2, hp, {==}),
      ((Own.inv.put.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, w, yl, yh, hp, hb, hne1, hws, rw, hi1),
        Own.r5.put.buf(m1, 1, St.At(b), yl, yh, m2, hp, {==}, r5_1)),
       Qu.none(55, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, fp, m2,
         ins, Ch.store(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, m2, hp2), ({==}, {==}), {==})))))

def store.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hcnt: St.Counts(m1, 1, Nms.n16(), pg)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +ha0_q : Li.Le(1n+a0, Q.times2(13n, q)) =
    Li.le([a0, i, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, ((%eb : Li.Le(1n+_, Q.times2(13n, q)); hle_q), Unit{}), {==})
  +hf8 = Own.le.q.fits8(a0, q, fq, ha0_q)
  +eaddr : {U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%Equal.sym(U32, xl, Cd.Low8(a0), exl) : {U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32};
     %Equal.sym(Nat, b, Nat.add(i, a0), eb) : {U32.add(O.Right(Cd.Low8(a0), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32};
     %K.add.comm(a0, i) : {U32.add(O.Right(Cd.Low8(a0), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32};
     Rf.cell.addr(a0, i, hf8))
  store.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eaddr, hb, hne1, hws, rw, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, yl, yh, hsz, fq, hle_q))

def store.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  store.body.cnt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, r5_1, ins,
    Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))

def ins.store.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hlo: Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most):
  (+a0, (+eb, +exl)) = hlo
  +hb = Own.mem.has.le(b, pg, hhas)
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    bounds, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      store.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, fins(m1)(ws1)(lw)))

def ins.store(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a_wd: Nt.Wd, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +hplus: {Nt.Wd.plus(Some{a_wd}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  ra: Re.Is(n, a_wd, xl, xh), rw: Re.Is(n, w, yl, yh),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  ins.store.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, hhas, hne1, hws, rw, hi5, hat, fins, Own.wd.plus.lo(n, a_wd, i, b, xl, xh, hplus, ra))

def put.add.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sm_1: Own.SameMem(m, m1), +s1_1: {Mm.Buffers.at(m1, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +hfit: {N.fits(Nms.n31(), Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  hup: Aw.Up(Sure.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh)) ->
  Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Sp.InFrame(Sure.Steps(k2, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io)))))))>>:
  (_, (_, (+hd, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(d, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(slot), Sp.place.comm(fp, d)) : {T.Puts(m1, 0, _, U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  turn = Qu.one(7, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(d), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(d), U32.add(xl, yl), xh, U32.from_nat(fp), m1, m2,
    ins, V.add(xl, xh, yl, yh, m1)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(d)), ({==}, {==}), hp2, Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, d, hi1, hsp, hd), {==})
  +at2 = Qu.going(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, Bl.same3.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, hp, {==}), s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, Own.same.mem.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, hp, {==})),
       (Bf.trans(1, m2, m1, m, Bf.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, 1, hp, {==}), s1_1),
        (Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, d, U32.add(xl, yl), xh, m1, m2, bounds, hp, (hi1, r5_1)),
         (W.puts.there(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, St.at.ne.next(slot, hfit), hp),
          %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Spq.steps.succ(k, c, most)) :
            Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
          at2))))))))

def put.add.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Sp.InFrame(Sure.Steps(k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io)))))))>>:
  (+hgs, (+hvs_d, (+hd_top, +hsp))) = bounds
  (_, (+hr0, _)) = hi
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +s1_1 = Bf.low(ws1, m, m1, 1, {==}, lw)
  +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd_top, Unit{})), {==})
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +hr1 = Fr.room.low(ws1, m, m1, top, lw, hr0)
  +slot = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  put.add.put(n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, k, m, m1, pc, acc, left, b, ts, io, most,
    hk, s3_1, sm_1, s1_1, (hgs, (hvs_d, (hd_top, hsp))), hfit, hi1, r5_1, hup, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, U32.add(xl, yl), xh, hr1, hlt_end))

def put.add(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(Nv.Wds.length(St.State.regs(s)), 8n),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Aw.At(Sure.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)))))))>>:
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd_top, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  put.add.go(n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most, (hgs, (hvs_d, (hd_top, hsp))), hi,
    Hsq.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat), fins)

def put.byte.body.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +is_lo: Bool, +sh: Nat, +e_ins: U32, +y1: U32, +x1: U32, +lo: U32, +hi0: U32, +w_new: Nt.Wd, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eidx: {O.Right(x1, 2n) == Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)) : U32},
  +esh: {Mw.Bits(O.Left(x1, 3n)) == sh : Nat},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, x1, xh, y1, yh),
  hstep: Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Bool.pick(U32, is_lo, lo, hi0)),
      K.P2({Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+m2, (rat, (+hw, hhas2))) = hstep
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +v0 = Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)
  +hw_hi : {Me.Write(m1, 1, Bool.pick(U32, Bool.not(is_lo), U32.add(St.At(b), 1), St.At(b)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Own.not.pick.u32(is_lo, St.At(b), U32.add(St.At(b), 1)) : {Me.Write(m1, 1, _, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw)
  +rat_ch : F.At(m1, 1, O.Right(x1, 2n), Bool.pick(U32, is_lo, lo, hi0)) =
    (%Equal.sym(U32, O.Right(x1, 2n), Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), eidx) : F.At(m1, 1, _, Bool.pick(U32, is_lo, lo, hi0)); rat)
  +hw_ch : {Me.Write(m1, 1, O.Right(x1, 2n), Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, Mw.Bits(O.Left(x1, 3n)))) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Right(x1, 2n), Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), eidx) : {Me.Write(m1, 1, _, Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, Mw.Bits(O.Left(x1, 3n)))) == Some{m2} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(Nat, Mw.Bits(O.Left(x1, 3n)), sh, esh) : {Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, _)) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw)
  (m2,
    (Bl.same3.write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}),
     (Own.same.mem.write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}),
      ((Own.inv.write.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, Bool.not(is_lo), v0, w_new, hw_hi, hb, hne1, hws, hhas2, hi1),
        Own.r5.write.buf(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}, r5_1)),
       Qu.none(56, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, x1, xh, fp, m2,
         ins, Ch.put(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, Bool.pick(U32, is_lo, lo, hi0), m2, rat_ch, hw_ch), ({==}, {==}), {==})))))

def put.byte.body.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +f31b: {N.fits(Nms.n31(), b) == True{} : Bool}, +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  hhas: St.Has(n, Nt.Mem.get(ws, b), m1, 1, b),
  hin: K.P2(W.In(m1, 1, St.At(b)), W.In(m1, 1, U32.add(St.At(b), 1))),
  hdec: K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), j)), 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32},
             {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), j)), 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat})) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+lo, (+hi0, (rold, (rlo, rhi)))) = hhas
  (in0, in1) = hin
  (eidx, esh) = hdec
  +is_lo = Nat.is_lt(j, 4n)
  +sh = Bool.pick(Nat, is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n))
  +y1 : U32 = U32{Sd.Word.resize(8n, Nms.n32(), byte)}
  +x1 = Gr.U(Nat.add(Q.times2(3n, b), j))
  +rnew0 = Own.raw.put.eq(j, Nt.Mem.get(ws, b), byte, w_new, lo, hi0, n, hput, hj, rold)
  +rnew = Own.pick.sh.elim(is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n), lo, hi0, y1, n, w_new, rnew0)
  put.byte.body.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, is_lo, sh, e_ins, y1, x1, lo, hi0, w_new, xh, yh, m1, pc, acc, eidx, esh, hb, hne1, hws, hi1, r5_1, ins,
    Own.put.byte.half(is_lo, n, m1, b, lo, hi0, sh, y1, w_new, f31b, in0, in1, rlo, rhi, rnew))

def put.byte.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  hmem: St.Words(ws, n, m1, 1, 0n),
  hcnt: St.Counts(m1, 1, Nms.n16(), pg)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+q, (hle_pq, (hlt_q, (+hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Dou.fits.times2(13n, Nms.n16(), q, fq)
  +f29b = N.fits.le(Nms.n29(), b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle_q, Unit{}), {==}), f29q)
  +f31b = {N.fits.more(Nms.n29(), 2n, b, f29b) : {N.fits(Nms.n31(), b) == True{} : Bool}}
  put.byte.body.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, f31b, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    Own.mem.get.has(ws, b, n, m1, q, hsz, fq, hle_q, hmem),
    Rf.buf.in.slot(m1, 1, q, b, hsz, fq, hle_q),
    Own.put.addr.decode(b, j, f29b, hj))

def put.byte.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  put.byte.body.cnt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    Own.inv.mem.words(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1),
    Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))

def ins.put.byte.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  harith: Sigma<&2, &2, Nat, b1 => Sigma<&2, &2, Nat, j1 =>
    K.P2({Nt.Place.of(off, a0) == Nt.Place{b1, j1} : Nt.Place},
      K.P2({Nat.is_lt(j1, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), j1) : Nat}))>>) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most):
  (+b1, (+j1, (ep1, (hj1, eq1)))) = harith
  +ep : {Nt.Place{b1, j1} == Nt.Place{b, j} : Nt.Place} = Equal.trans(Nt.Place, Nt.Place{b1, j1}, Nt.Place.of(off, a0), Nt.Place{b, j}, Equal.sym(Nt.Place, Nt.Place.of(off, a0), Nt.Place{b1, j1}, ep1), epl)
  +eb : {b1 == b : Nat} = Equal.cong(Nt.Place, Nat, p => Own.Place.word(p), Nt.Place{b1, j1}, Nt.Place{b, j}, ep)
  +ej : {j1 == j : Nat} = Equal.cong(Nt.Place, Nat, p => Own.Place.byte(p), Nt.Place{b1, j1}, Nt.Place{b, j}, ep)
  +hj : {Nat.is_lt(j, 8n) == True{} : Bool} = (%ej : {Nat.is_lt(_, 8n) == True{} : Bool}; hj1)
  +eq : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b), j) : Nat} =
    (%eb : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, _), j) : Nat};
     %ej : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), _) : Nat}; eq1)
  +ex1 : {U32.add(Cd.Low8(a0), U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, b), j)) : U32} =
    Equal.trans(U32, U32.add(Cd.Low8(a0), U32.from_nat(off)), Gr.U(Nat.add(Q.times2(3n, a0), off)), Gr.U(Nat.add(Q.times2(3n, b), j)),
      Own.low8.add.u(a0, off), Equal.cong(Nat, U32, k => Gr.U(k), Nat.add(Q.times2(3n, a0), off), Nat.add(Q.times2(3n, b), j), eq))
  +hb = Own.mem.has.le(b, pg, hhas)
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    bounds, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      put.byte.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1,
        (%ex1 : S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, _, xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh); fins(m1)(ws1)(lw))))

def ins.put.byte(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh)) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  ins.put.byte.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, off, b, j, byte, w_new, e_ins, xh, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, epl, hhas, hne1, hws, hput, hi5, hat, fins, Own.place.of.arith(off, a0))

def flat.get.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +rl: U32, +rh: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hfit: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +hge6: Li.Le(6n, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  rw: Re.Is(n, w, rl, rh),
  rlo: F.At(m1, 2, O.Right(Cd.Low8(a), 2n), rl), rhi: F.At(m1, 2, U32.add(O.Right(Cd.Low8(a), 2n), 1), rh),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), St.At(slot), Sp.place.comm(fp, Nv.Wds.length(vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}),
     (Own.same.flat.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}),
      (Bf.put(m1, 0, St.At(slot), rl, rh, m2, 2, hp, {==}),
       ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
         Sp.r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)),
        Qu.one(43, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(Nv.Wds.length(vs)), rl, rh, U32.from_nat(fp), m1, m2,
          ins, Rs.flat_get(Cd.Low8(a), xh, yl, yh, m1, rl, rh, rlo, rhi)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(Nv.Wds.length(vs))), ({==}, {==}), hp2,
          Ms.inv.puts(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, Nv.Wds.length(vs), hi1, hsp, hvs), {==}))))))

def flat.get.body.has(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  +hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  hhas: St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m1, 2, Nat.add(a, 0n))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+rl, (+rh, (rw0, (rlo0, rhi0)))) = hhas
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +rw : Re.Is(n, w, rl, rh) = (%ew : Re.Is(n, _, rl, rh); rw0)
  +rlo : F.At(m1, 2, O.Right(Cd.Low8(a), 2n), rl) =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : F.At(m1, 2, _, rl);
     %K.add.zero(a) : F.At(m1, 2, St.At(_), rl); rlo0)
  +rhi : F.At(m1, 2, U32.add(O.Right(Cd.Low8(a), 2n), 1), rh) =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : F.At(m1, 2, U32.add(_, 1), rh);
     %K.add.zero(a) : F.At(m1, 2, U32.add(St.At(_), 1), rh); rhi0)
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hlt_end = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  +hge6 = Li.le([Nv.Wds.length(vs), fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  flat.get.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, rl, rh, xh, yl, yh, m1, pc, acc, (hgs, (hvs, hsp)), hfit, hge6, rw, rlo, rhi, hi1, r5_1, ins,
    Fr.room.can(m1, top, slot, rl, rh, hr1, hlt_end))

def flat.get.body.arr(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +ha: Li.Le(1n+a, Q.times2(13n, fpg)),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: Own.FlatZero(m1, Nv.Wds.length(fws)), hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  harr0: K.P2(St.Words(fws, n, m1, 2, 0n), St.Counts(m1, 2, Nms.n18(), fpg))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (hfmem, (+q, (hle_pq, (hlt_q, (hsz, _))))) = harr0
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(fpg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = Own.le.q.fits8(a, q, fq, hle_q)
  +eright = Rf.low8.right2(a, hf8)
  +ha0 : Li.Le(1n+Nat.add(a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +fz0 : Own.FlatZero(m1, Nat.add(Nv.Wds.length(fws), 0n)) =
    (%Equal.sym(Nat, Nat.add(Nv.Wds.length(fws), 0n), Nv.Wds.length(fws), K.add.zero(Nv.Wds.length(fws))) : Own.FlatZero(m1, _); fz1)
  flat.get.body.has(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, a, w, e_ins, xh, yl, yh, m1, pc, acc, bounds, eright, ew, hr1, hi1, r5_1, ins,
    Own.flat.get.has.go(fws, a, n, m1, q, 0n, hsz, fq, ha0, hfmem, fz0))

def flat.get.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +harr = Own.inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.get.body.arr(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), a, w, e_ins, xh, yl, yh, m1, pc, acc, bounds, ha, ew, fz1, hr1, hi1, r5_1, ins, harr)

def ins.flat_get.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sf_1: Own.SameFlat(m, m1), fz1: Own.FlatZero(m1, Nv.Wds.length(fws)),
  hup: Aw.Up(Sure.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(fws)),
        Sp.InFrame(Sure.Steps(k0, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+m2, (+s3_2, (sf_2, (+s2_2, (hi2, turn))))) = hbody
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qu.going(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Own.same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (Own.flat.zero.move(m1, m2, Nv.Wds.length(fws), s2_2, fz1),
         %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Spq.steps.succ(k, c, most)) :
           Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
         at2)))))))

def ins.flat_get.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hvs_le: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hsq.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Sp.InFrame(Sure.Steps(k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sf_1 = Own.same.flat.low(ws1, m, m1, lw)
  +s2_1 = Bf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs_le, hsp, calm1, hi)
  +fz1 = Own.flat.zero.move(m, m1, Nv.Wds.length(fws), s2_1, fz)
  ins.flat_get.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, w, c, m, m1, k, left, b, ts, pc, acc, io, most, hk, s3_1, sf_1, fz1, hup,
    flat.get.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, m1, pc, acc, (hgs, (hvs, hsp)), ha, ew, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

def ins.flat_get(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Aw.At(Sure.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), hsp, htop)
  ins.flat_get.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hgs, hvs, hvs_le, hsp, Own.mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), ew, fz, hi,
    Hsq.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), r5, nz, hat), fins)

def flat.set.body.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hp: W.Put(m1, 2, St.At(a), lo, hi, m2), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  hif: K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
            Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Bl.Same3(m1, m3),
      Own.P2T(Own.SameFlat(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m3),
          Own.P2T(Own.FlatZero(m3, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
            Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m3)))))>:
  (hi2, fz2) = hif
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp_ch : {T.Puts(m1, 2, O.Right(Cd.Low8(a), 2n), lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : {T.Puts(m1, 2, _, lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 2, St.At(a), lo, hi, m2, hp, {==}),
     (Own.same.flat.put(m1, 2, St.At(a), lo, hi, m2, hp, {==}),
      ((hi2, Own.r5.put.buf(m1, 2, St.At(a), lo, hi, m2, hp, {==}, r5_1)),
       (fz2,
        Qu.none(57, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Cd.Low8(a), xh, fp, m2,
          ins, Ch.flat_set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, m2, hp_ch), ({==}, {==}), {==}))))))

def flat.set.body.can(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  can: W.Can.two(m1, 2, St.At(a), lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+m2, +hp) = can
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  flat.set.body.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, e_ins, xh, lo, hi, m1, m2, pc, acc, hp, eright, r5_1, ins,
    Own.inv.put.flat_sets(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, a, w, lo, hi, hpg, hp, ha, hfws, hr, fz1, hi1))

def flat.set.body.arr(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  harr0: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m1)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (_, (+q, (hle_pq, (hlt_q, (hsz, _))))) = harr0
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(fpg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = Own.le.q.fits8(a, q, fq, hle_q)
  +eright = Rf.low8.right2(a, hf8)
  flat.set.body.can(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, eright, hfws, hr, fz1, hi1, r5_1, ins,
    Rf.buf.can(m1, 2, q, a, lo, hi, hsz, fq, hle_q))

def flat.set.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +harr = Own.inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.set.body.arr(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, hi1, r5_1, ins, harr)

def ins.flat_set.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sf_1: Own.SameFlat(m, m1),
  hup: Aw.Up(Sure.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Bl.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
            Spq.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
          Sp.InFrame(Sure.Steps(k0, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+m2, (+s3_2, (sf_2, (hi2, (fz2, turn))))) = hbody
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qu.going(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Own.same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (fz2,
         %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Spq.steps.succ(k, c, most)) :
           Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
         at2)))))))

def ins.flat_set.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi0: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hsq.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Sp.InFrame(Sure.Steps(k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sf_1 = Own.same.flat.low(ws1, m, m1, lw)
  +s2_1 = Bf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi0)
  +fz1 = Own.flat.zero.move(m, m1, Nv.Wds.length(fws), s2_1, fz)
  ins.flat_set.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, c, m, m1, k, left, b, ts, pc, acc, io, most, hk, s3_1, sf_1, hup,
    flat.set.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

def ins.flat_set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(Nv.Wds.length(gs), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top), +hpg: Li.Le(1n, pg),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Aw.At(Sure.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi0, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), hsp, htop)
  ins.flat_set.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), hpg, Own.mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), hfws, hr, fz, hi0,
    Hsq.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), r5, nz, hat), fins)
