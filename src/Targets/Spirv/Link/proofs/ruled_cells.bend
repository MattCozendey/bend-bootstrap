import Base
import ./valid.bend as Va
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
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
import ./ruled_step.bend as Spq
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./ruled_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/cell.bend as Qc
import ./ruled_ops.bend as Qo
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/turn_memory.bend as Mt
import ./touch.bend as Tz
import ./cells.bend as Own
import ./ruled_keep.bend as Kq

# Generated from cells.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def StepTo(+ru: Qr.Rule, +max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, max_k),
      K.P2(Kq.Same3(m, m3),
        K.P2(Own.SameMem(m, m3),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m3),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m3, pc2, sp, top, bank, two, acc2, io)))))>>

def step.trans.of(+ru: Qr.Rule, +k1: Nat, +k2: Nat, +j1: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +hj1: L.Le(j1, k1), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1),
  st2: StepTo(ru, k2, n, top, two, s2, vs2, cs, bank, Sure.Steps(ru, j1, c, most), m1, pc2, acc2, io, most)) ->
  StepTo(ru, Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+j2, (+m2, (+hj2, (+s3_2, (sm_2, (hi2, hat2)))))) = st2
  +sp = Fr.Depth(cs)
  +hj = Li.le([j1, k1, j2, k2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hj1, (hj2, Unit{})), {==})
  (Nat.add(j1, j2), (m2,
    (hj,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(j1, j2), c, most), Sure.Steps(ru, j2, Sure.Steps(ru, j1, c, most), most), Hsq.steps.add(ru, j1, j2, c, most)) :
          Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc2, io);
        hat2))))))

def step.trans(+ru: Qr.Rule, +k1: Nat, +k2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  st1: StepTo(ru, k1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, io, most),
  go: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
    Sp.InFrame(c1, m1, pc1, Fr.Depth(cs), top, bank, two, acc1, io) ->
    StepTo(ru, k2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, io, most)) ->
  StepTo(ru, Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (hi1, hat1)))))) = st1
  step.trans.of(ru, k1, k2, j1, n, top, two, s2, vs2, cs, bank, c, m, m1, pc2, acc2, io, most, hj1, s3_1, sm_1,
    go(Sure.Steps(ru, j1, c, most))(m1)(s3_1)(hi1)(hat1))

def wake.turn.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1),
  hup: Aw.Up(Sure.Steps(ru, k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+m2, (+s3_2, (sm_2, (hi2, turn)))) = res
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
          Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, io);
        at2))))))

def wake.turn.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn.fin(ru, n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, io, most, hk, s3_1, sm_1, hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn.go(ru, n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, (hgs, (hvs, hsp)), hi,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat),
    body)

def set.body.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hk: {N.fits(Nms.n31(), Nat.add(8n, i)) == True{} : Bool},
  rw: Re.Is(n, w, xl, xh), +hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(8n, i)), xl, xh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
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
    (Kq.reg(two, m1, i, xl, xh, m2, hp, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1), Va.set.valid(i, hi8)),
     (Own.same.mem.put(m1, 0, St.At(k), xl, xh, m2, hp, {==}),
      ((Wr.inv.put.reg(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, i, w, xl, xh, hp, Va.set.valid(i, hi8), hgs, hvs, hsp, rw, hi1),
        Sp.r5.put.ctl(m1, k, xl, xh, m2, hp, hk, hge6, r5_1)),
       Qr.none(ru, 58, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.add(8, U32.from_nat(i)), xl, xh, fp, m2,
         ins, Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, m2, hp2,
           (%Equal.sym(U32, O.Left(U32.add(8, U32.from_nat(i)), 1n), St.At(k), Own.at.reg8(i)) : My.Yes(My.Puts(two, _)); Ms.reg.puts(two, i, hi8))), ({==}, {==}), ({==}, {==}))))))

def set.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  rw: Re.Is(n, w, xl, xh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +k = Nat.add(8n, i)
  +hk_end = Li.le([i, Nat.mul(Nms.n16(), Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{1n}}, (Va.small(i, Va.set.valid(i, hi8)), Unit{}), {==})
  +hk = Fr.room.fits(m1, top, k, hr1, hk_end)
  set.body.put(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, bounds, hk, rw, hi1, r5_1, ins,
    Fr.room.can(m1, top, k, xl, xh, hr1, hk_end))

def ins.set(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: {Va.Reg.is_set(i) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  rw: Re.Is(n, w, xl, xh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  StepTo(ru, 2n, n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  wake.turn(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      set.body(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, (hgs, (hvs, hsp)), rw, hi1, fins(m1)(ws1)(lw)))

def store.body.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eaddr: {U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), +hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  can: W.Can.two(m1, 1, St.At(b), yl, yh), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp2 : {T.Puts(m1, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Kq.put.far(m1, 1, St.At(b), yl, yh, m2, hp, {==}, {==}),
     (Own.same.mem.put(m1, 1, St.At(b), yl, yh, m2, hp, {==}),
      ((Own.inv.put.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, w, yl, yh, hp, hb, hne1, hws, rw, hi1),
        Own.r5.put.buf(m1, 1, St.At(b), yl, yh, m2, hp, {==}, r5_1)),
       Qr.none.of(ru, 55, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, fp, m2,
         ins, Ch.store(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, m2, hp2), ({==}, {==}), {==}, Tz.store.mem(Qr.Rule.zo(ru), two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, i, xl, xh, yl, yh, m1, b, eaddr, Tz.fits.has(Re.Nums.has_host(n), m1, b, pg, hb, Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)), hz))))))

def store.body.cnt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hcnt: St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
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
  store.body.put(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eaddr, hb, hne1, hws, rw, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, yl, yh, hsz, fq, hle_q), hz)

def store.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  store.body.cnt(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, r5_1, ins,
    Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hz)

def ins.store.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hlo: Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  StepTo(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most):
  (+a0, (+eb, +exl)) = hlo
  +hb = Own.mem.has.le(b, pg, hhas)
  wake.turn(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    bounds, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      store.body(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, fins(m1)(ws1)(lw), hz))

def ins.store(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a_wd: Nt.Wd, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +hplus: {Nt.Wd.plus(Some{a_wd}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  ra: Re.Is(n, a_wd, xl, xh), rw: Re.Is(n, w, yl, yh),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  StepTo(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  ins.store.of(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, hhas, hne1, hws, rw, hi5, hat, fins, Own.wd.plus.lo(n, a_wd, i, b, xl, xh, hplus, ra), hz)

def put.add.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1), +s1_1: {Mm.Buffers.at(m1, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +hfit: {N.fits(Nms.n31(), Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  hup: Aw.Up(Sure.Steps(ru, k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh)) ->
  Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Sp.InFrame(Sure.Steps(ru, k2, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io)))))))>>:
  (_, (_, (+hd, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(d, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(slot), Sp.place.comm(fp, d)) : {T.Puts(m1, 0, _, U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  turn = Qr.one(ru, 7, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(d), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(d), U32.add(xl, yl), xh, U32.from_nat(fp), m1, m2,
    ins, V.add(xl, xh, yl, yh, m1)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(d)), ({==}, {==}), hp2, Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, d, hi1, hsp, hd), ({==}, {==}))
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Kq.trans(m2, m1, m, Kq.local(n, top, two, s, vs, cs, bank, d, m1, U32.add(xl, yl), xh, m2, hp, hi1, hsp, hd), s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, Own.same.mem.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, hp, {==})),
       (Bf.trans(1, m2, m1, m, Bf.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, 1, hp, {==}), s1_1),
        (Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, d, U32.add(xl, yl), xh, m1, m2, bounds, hp, (hi1, r5_1)),
         (W.puts.there(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, St.at.ne.next(slot, hfit), hp),
          %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
            Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
          at2))))))))

def put.add.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, d, top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io)))))))>>:
  (+hgs, (+hvs_d, (+hd_top, +hsp))) = bounds
  (_, (+hr0, _)) = hi
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +s1_1 = Bf.low(ws1, m, m1, 1, {==}, lw)
  +hvs = Li.le([Nv.Wds.length(vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd_top, Unit{})), {==})
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +hr1 = Fr.room.low(ws1, m, m1, top, lw, hr0)
  +slot = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  put.add.put(ru, n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, k, m, m1, pc, acc, left, b, ts, io, most,
    hk, s3_1, sm_1, s1_1, (hgs, (hvs_d, (hd_top, hsp))), hfit, hi1, r5_1, hup, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, U32.add(xl, yl), xh, hr1, hlt_end))

def put.add(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs_d: Li.Le(Nv.Wds.length(vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(xl, yl), xh),
            Aw.At(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)))))))>>:
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd_top, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  put.add.go(ru, n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most, (hgs, (hvs_d, (hd_top, hsp))), hi,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat), fins)

def put.byte.body.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +is_lo: Bool, +sh: Nat, +e_ins: U32, +y1: U32, +x1: U32, +lo: U32, +hi0: U32, +w_new: Nt.Wd, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eidx: {O.Right(x1, 2n) == Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)) : U32},
  +esh: {Mw.Bits(O.Left(x1, 3n)) == sh : Nat},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, x1, xh, y1, yh),
  hstep: Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Bool.pick(U32, is_lo, lo, hi0)),
      K.P2({Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Own.PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>, +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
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
    (Kq.write.far(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}, {==}),
     (Own.same.mem.write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}),
      ((Own.inv.write.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, Bool.not(is_lo), v0, w_new, hw_hi, hb, hne1, hws, hhas2, hi1),
        Own.r5.write.buf(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}, r5_1)),
       Qr.none.of(ru, 56, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, x1, xh, fp, m2,
         ins, Ch.put(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, Bool.pick(U32, is_lo, lo, hi0), m2, rat_ch, hw_ch), ({==}, {==}), {==}, Tz.put.mem(Qr.Rule.zo(ru), two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, x1, xh, y1, yh, m1, b, is_lo, eidx, Tz.fits.has(Re.Nums.has_host(n), m1, b, pg, hb, Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)), hz))))))

def put.byte.body.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +f31b: {N.fits(Nms.n31(), b) == True{} : Bool}, +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  hhas: St.Has(n, Nt.Mem.get(ws, b), m1, 1, b),
  hin: K.P2(W.In(m1, 1, St.At(b)), W.In(m1, 1, U32.add(St.At(b), 1))),
  hdec: K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), j)), 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32},
             {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), j)), 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat}), +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+lo, (+hi0, (rold, (rlo, rhi)))) = hhas
  (in0, in1) = hin
  (eidx, esh) = hdec
  +is_lo = Nat.is_lt(j, 4n)
  +sh = Bool.pick(Nat, is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n))
  +y1 : U32 = U32{Sd.Word.resize(8n, Nms.n32(), byte)}
  +x1 = Gr.U(Nat.add(Q.times2(3n, b), j))
  +rnew0 = Own.raw.put.eq(j, Nt.Mem.get(ws, b), byte, w_new, lo, hi0, n, hput, hj, rold)
  +rnew = Own.pick.sh.elim(is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n), lo, hi0, y1, n, w_new, rnew0)
  put.byte.body.fin(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, is_lo, sh, e_ins, y1, x1, lo, hi0, w_new, xh, yh, m1, pc, acc, eidx, esh, hb, hne1, hws, hi1, r5_1, ins,
    Own.put.byte.half(is_lo, n, m1, b, lo, hi0, sh, y1, w_new, f31b, in0, in1, rlo, rhi, rnew), hz)

def put.byte.body.cnt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  hmem: St.Words(ws, n, m1, 1, 0n),
  hcnt: St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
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
  put.byte.body.of(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, f31b, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    Own.mem.get.has(ws, b, n, m1, q, hsz, fq, hle_q, hmem),
    Rf.buf.in.slot(m1, 1, q, b, hsz, fq, hle_q),
    Own.put.addr.decode(b, j, f29b, hj), hz)

def put.byte.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh), +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2))))>:
  (+hi1, r5_1) = hi5
  put.byte.body.cnt(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    Own.inv.mem.words(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1),
    Own.inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hz)

def ins.put.byte.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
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
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh),
  harith: Sigma<&2, &2, Nat, b1 => Sigma<&2, &2, Nat, j1 =>
    K.P2({Nt.Place.of(off, a0) == Nt.Place{b1, j1} : Nt.Place},
      K.P2({Nat.is_lt(j1, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), j1) : Nat}))>>, +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  StepTo(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most):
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
  wake.turn(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    bounds, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      put.byte.body(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1,
        (%ex1 : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, _, xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh); fins(m1)(ws1)(lw)), hz))

def ins.put.byte(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, Nms.n32(), byte)}, yh), +hz: {Ck.Byte.ok(Qr.Rule.zo(ru), b) == True{} : Bool}) ->
  StepTo(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most):
  ins.put.byte.of(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, off, b, j, byte, w_new, e_ins, xh, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), htop, epl, hhas, hne1, hws, hput, hi5, hat, fins, Own.place.of.arith(off, a0), hz)

def flat.get.body.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +rl: U32, +rh: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hfit: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +hge6: Li.Le(6n, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  rw: Re.Is(n, w, rl, rh),
  rlo: F.At(m1, 2, O.Right(Cd.Low8(a), 2n), rl), rhi: F.At(m1, 2, U32.add(O.Right(Cd.Low8(a), 2n), 1), rh),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), St.At(slot), Sp.place.comm(fp, Nv.Wds.length(vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Kq.local(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Nv.Wds.length(vs), m1, rl, rh, m2, hp, hi1, hsp, hvs),
     (Own.same.flat.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}),
      (Bf.put(m1, 0, St.At(slot), rl, rh, m2, 2, hp, {==}),
       ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
         Sp.r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)),
        Qr.one(ru, 43, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(Nv.Wds.length(vs)), rl, rh, U32.from_nat(fp), m1, m2,
          ins, Rs.flat_get(Cd.Low8(a), xh, yl, yh, m1, rl, rh, rlo, rhi)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(Nv.Wds.length(vs))), ({==}, {==}), hp2,
          Ms.inv.puts(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, Nv.Wds.length(vs), hi1, hsp, hvs), ({==}, {==})))))))

def flat.get.body.has(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  +hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  hhas: St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m1, 2, Nat.add(a, 0n))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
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
  flat.get.body.put(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, rl, rh, xh, yl, yh, m1, pc, acc, (hgs, (hvs, hsp)), hfit, hge6, rw, rlo, rhi, hi1, r5_1, ins,
    Fr.room.can(m1, top, slot, rl, rh, hr1, hlt_end))

def flat.get.body.arr(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +ha: Li.Le(1n+a, Q.times2(13n, fpg)),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: Own.FlatZero(m1, Nv.Wds.length(fws)), hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh),
  harr0: K.P2(St.Words(fws, n, m1, 2, 0n), St.Counts(Re.Nums.has_host(n), m1, 2, Nms.n18(), fpg))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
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
  flat.get.body.has(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, a, w, e_ins, xh, yl, yh, m1, pc, acc, bounds, eright, ew, hr1, hi1, r5_1, ins,
    Own.flat.get.has.go(fws, a, n, m1, q, 0n, hsz, fq, ha0, hfmem, fz0))

def flat.get.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(gs, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +harr = Own.inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.get.body.arr(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), a, w, e_ins, xh, yl, yh, m1, pc, acc, bounds, ha, ew, fz1, hr1, hi1, r5_1, ins, harr)

def ins.flat_get.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sf_1: Own.SameFlat(m, m1), fz1: Own.FlatZero(m1, Nv.Wds.length(fws)),
  hup: Aw.Up(Sure.Steps(ru, k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameFlat(m1, m2), Own.P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(fws)),
        Sp.InFrame(Sure.Steps(ru, k0, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+m2, (+s3_2, (sf_2, (+s2_2, (hi2, turn))))) = hbody
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (Own.flat.zero.move(m1, m2, Nv.Wds.length(fws), s2_2, fz1),
         %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
           Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
         at2)))))))

def ins.flat_get.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hvs_le: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Sp.InFrame(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sf_1 = Own.same.flat.low(ws1, m, m1, lw)
  +s2_1 = Bf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs_le, hsp, calm1, hi)
  +fz1 = Own.flat.zero.move(m, m1, Nv.Wds.length(fws), s2_1, fz)
  ins.flat_get.fin(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, w, c, m, m1, k, left, b, ts, pc, acc, io, most, hk, s3_1, sf_1, fz1, hup,
    flat.get.body(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, m1, pc, acc, (hgs, (hvs, hsp)), ha, ew, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

def ins.flat_get(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 43, e_ins, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2), K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Aw.At(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), hsp, htop)
  ins.flat_get.woke(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hgs, hvs, hvs_le, hsp, Own.mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), ew, fz, hi,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), r5, nz, hat), fins)

def flat.set.body.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hp: W.Put(m1, 2, St.At(a), lo, hi, m2), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  hif: K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
            Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameFlat(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m3),
          Own.P2T(Own.FlatZero(m3, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m3)))))>:
  (hi2, fz2) = hif
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp_ch : {T.Puts(m1, 2, O.Right(Cd.Low8(a), 2n), lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : {T.Puts(m1, 2, _, lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Kq.put.far(m1, 2, St.At(a), lo, hi, m2, hp, {==}, {==}),
     (Own.same.flat.put(m1, 2, St.At(a), lo, hi, m2, hp, {==}),
      ((hi2, Own.r5.put.buf(m1, 2, St.At(a), lo, hi, m2, hp, {==}, r5_1)),
       (fz2,
        Qr.none(ru, 57, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Cd.Low8(a), xh, fp, m2,
          ins, Ch.flat_set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, m2, hp_ch), ({==}, {==}), ({==}, {==})))))))

def flat.set.body.can(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  can: W.Can.two(m1, 2, St.At(a), lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+m2, +hp) = can
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  flat.set.body.fin(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, e_ins, xh, lo, hi, m1, m2, pc, acc, hp, eright, r5_1, ins,
    Own.inv.put.flat_sets(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, a, w, lo, hi, hpg, hp, ha, hfws, hr, fz1, hi1))

def flat.set.body.arr(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  harr0: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m1)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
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
  flat.set.body.can(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, eright, hfws, hr, fz1, hi1, r5_1, ins,
    Rf.buf.can(m1, 2, q, a, lo, hi, hsz, fq, hle_q))

def flat.set.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: Own.FlatZero(m1, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +harr = Own.inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.set.body.arr(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, hi1, r5_1, ins, harr)

def ins.flat_set.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sf_1: Own.SameFlat(m, m1),
  hup: Aw.Up(Sure.Steps(ru, k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameFlat(m1, m2),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
          Own.P2T(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(fws, a, w))),
          Sp.InFrame(Sure.Steps(ru, k0, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+m2, (+s3_2, (sf_2, (hi2, (fz2, turn))))) = hbody
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (fz2,
         %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
           Sp.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io);
         at2)))))))

def ins.flat_set.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi0: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Sp.InFrame(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc, io))))))>>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sf_1 = Own.same.flat.low(ws1, m, m1, lw)
  +s2_1 = Bf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi0)
  +fz1 = Own.flat.zero.move(m, m1, Nv.Wds.length(fws), s2_1, fz)
  ins.flat_set.fin(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, c, m, m1, k, left, b, ts, pc, acc, io, most, hk, s3_1, sf_1, hup,
    flat.set.body(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

def ins.flat_set(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top), +hpg: Li.Le(1n, pg),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hfws: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: Own.FlatZero(m, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Kq.Same3(m, m2), K.P2(Own.SameFlat(m, m2),
      K.P2(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(Own.FlatZero(m2, Nv.Wds.length(Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Aw.At(Sure.Steps(ru, k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi0, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), hsp, htop)
  ins.flat_set.woke(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), hpg, Own.mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), hfws, hr, fz, hi0,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), r5, nz, hat), fins)

def StepTo0(+ru: Qr.Rule, +max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -io: Sp.Streams, -most: U32) -> Type:
  +sp = Fr.Depth(cs)
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(L.Le(k, max_k),
      Own.P2T(Kq.Same3(m, m3),
        Own.P2T(Own.SameMem(m, m3),
          Own.P2T(Own.SameAbove6(m, m3),
            Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m3),
              Sp.InFrame(Sure.Steps(ru, k, c, most), m3, pc2, sp, top, bank, two, acc2, io))))))>>

def step.to0.drop(+ru: Qr.Rule, +max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  st: StepTo0(ru, max_k, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most)) ->
  StepTo(ru, max_k, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+k, (+m3, (hk, (s3, (sm, (_, (hi5, at))))))) = st
  (k, (m3, (hk, (s3, (sm, (hi5, at))))))

def wake.turn0.fin(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1), sa6_1: Own.SameAbove6(m, m1),
  hup: Aw.Up(Sure.Steps(ru, k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Own.SameAbove6(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2)))))>) ->
  StepTo0(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+m2, (+s3_2, (sm_2, (sa6_2, (hi2, turn))))) = res
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
       (Own.same_above6.trans(m, m1, m2, sa6_1, sa6_2),
        (hi2,
         %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
           Sp.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, io);
         at2)))))))

def wake.turn0.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Own.SameAbove6(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2)))))>) ->
  StepTo0(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +sm_1 = Own.same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn0.fin(ru, n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, io, most, hk, s3_1, sm_1, Own.same_above6.low(ws1, m, m1, lw), hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn0(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      Own.P2T(Kq.Same3(m1, m2), Own.P2T(Own.SameMem(m1, m2), Own.P2T(Own.SameAbove6(m1, m2), Own.P2T(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2)))))>) ->
  StepTo0(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn0.go(ru, n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, (hgs, (hvs, hsp)), hi,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Sp.inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat), body)

def cell.body.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh),
  can: W.Can.two(m1, 1, St.At(Nat.add(i, h)), lo, hi), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameMem(m1, m2),
        Own.P2T(Own.SameAbove6(m1, m2),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, hi), m2)))))>:
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +b = Nat.add(i, h)
  +hp_ch : {T.Puts(m1, 1, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Kq.put.far(m1, 1, St.At(b), lo, hi, m2, hp, {==}, {==}),
     (Own.same.mem.put(m1, 1, St.At(b), lo, hi, m2, hp, {==}),
      (Own.same_above6.put.buf1(m1, St.At(b), lo, hi, m2, hp),
       ((Own.inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m2, b, w, lo, hi, hp, hb, hne1, hws, hr, hi1),
         Own.r5.put.buf(m1, 1, St.At(b), lo, hi, m2, hp, {==}, r5_1)),
        Qr.none.of(ru, 59, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), lo, hi, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, hi), U32.from_nat(i), lo, hi, fp, m2,
          ins, Ch.cell(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), lo, hi, yl, yh, m1, Cd.Low8(h), m2, Own.hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), hp_ch), ({==}, {==}), {==}, Tz.cell.mem(Qr.Rule.zo(ru), two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, i, lo, hi, yl, yh, m1, Cd.Low8(h), b, Own.hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), eaddr, Tz.fits.has(Re.Nums.has_host(n), m1, b, pg, hb, Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1)), hz)))))))

def cell.body.cnt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh),
  hcnt: St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameMem(m1, m2),
        Own.P2T(Own.SameAbove6(m1, m2),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, hi), m2)))))>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +b = Nat.add(i, h)
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = Own.le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hle_q, Unit{}), {==}))
  +eaddr : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%K.add.comm(h, i) : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32}; Rf.cell.addr(h, i, hf8))
  +hne1 = Own.ge2.ne1(b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h2, Unit{}), {==}))
  cell.body.of(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, hb, hne1, eaddr, hws, hr, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, lo, hi, hsz, fq, hle_q), hz)

def cell.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    Own.P2T(Kq.Same3(m1, m2),
      Own.P2T(Own.SameMem(m1, m2),
        Own.P2T(Own.SameAbove6(m1, m2),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, hi), m2)))))>:
  (+hi1, r5_1) = hi5
  cell.body.cnt(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, h2, hb, hws, hr, hi1, r5_1, ins,
    Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1), hz)

def cell.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh), +hz: {Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) == True{} : Bool}) ->
  Own.P2T({N.fits(Nms.n31(), Nv.Wds.length(Nt.Wds.set(ws, Nat.add(i, h), w))) == True{} : Bool},
      StepTo0(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), Sp.Streams{gs_h, xs, qs}, most)):
  (Own.wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, Nat.add(i, h), w, hb, hws, hi5),
   wake.turn0(ru, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
     Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, hi), Sp.Streams{gs_h, xs, qs}, most,
     (hgs, (hvs, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
       cell.body(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, h2, hb, hws, hr, hi1, fins(m1)(ws1)(lw), hz)))

def cell_two.body.of2(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hb1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool}, +hne2: {Nat.is_eq(1n+Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +eaddr2: {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+Nat.add(i, h)) : U32},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hws2: {N.fits(Nms.n31(), Nv.Wds.length(Nt.Wds.set(ws, Nat.add(i, h), w1))) == True{} : Bool},
  +hp1: W.Put(m1, 1, St.At(Nat.add(i, h)), l1, h1, m2),
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  can2: W.Can.two(m2, 1, St.At(1n+Nat.add(i, h)), l2, h2w), +hz: {(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) && Ck.Put.ok(Qr.Rule.zo(ru), 1n+Nat.add(i, h))) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Own.SameAbove6(m1, m3),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+m3, +hp2) = can2
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +b = Nat.add(i, h)
  +hi2 = Own.inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m2, b, w1, l1, h1, hp1, hb1, hne1, hws, hr1, hi1)
  +r5_2 = Own.r5.put.buf(m1, 1, St.At(b), l1, h1, m2, hp1, {==}, r5_1)
  +hi3 = Own.inv.put.mem.any(n, top, two, Nt.Wds.set(ws, b, w1), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m2, m3, 1n+b, w2, l2, h2w, hp2, hb2, hne2, hws2, hr2, hi2)
  +r5_3 = Own.r5.put.buf(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==}, r5_2)
  +hp1_ch : {T.Puts(m1, 1, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp2_ch : {T.Puts(m2, 1, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), l2, h2w) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), St.At(1n+b), eaddr2) : {T.Puts(m2, 1, _, l2, h2w) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp2)
  (m3,
    (Kq.trans(m3, m2, m1,
       Kq.put.far(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==}, {==}), Kq.put.far(m1, 1, St.At(b), l1, h1, m2, hp1, {==}, {==})),
     (Own.same.mem.trans(m1, m2, m3, Own.same.mem.put(m1, 1, St.At(b), l1, h1, m2, hp1, {==}), Own.same.mem.put(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==})),
      (Own.same_above6.trans(m1, m2, m3, Own.same_above6.put.buf1(m1, St.At(b), l1, h1, m2, hp1), Own.same_above6.put.buf1(m2, St.At(1n+b), l2, h2w, m3, hp2)),
       ((hi3, r5_3),
        Qr.none.of(ru, 60, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), l1, h1, l2, h2w, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, U32.and(h1, h2w)), U32.from_nat(i), l1, h1, fp, m3,
          ins, Ch.cell_two(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), l1, h1, l2, h2w, m1, Cd.Low8(h), m2, m3, Own.hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), hp1_ch, hp2_ch), ({==}, {==}), {==}, Tz.cell_two.mem(Qr.Rule.zo(ru), two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, i, l1, h1, l2, h2w, m1, Cd.Low8(h), b, Own.hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), eaddr, eaddr2, Tz.fits.has(Re.Nums.has_host(n), m1, b, pg, hb1, Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1)), Tz.fits.has(Re.Nums.has_host(n), m1, 1n+b, pg, hb2, Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1)), hz)))))))

def cell_two.body.of1(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +q: Nat, +hsz: {W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +hb1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hle_q1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, q)), +hle_q2: Li.Le(1n+(1n+Nat.add(i, h)), Q.times2(13n, q)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool}, +hne2: {Nat.is_eq(1n+Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +eaddr2: {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+Nat.add(i, h)) : U32},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  can1: W.Can.two(m1, 1, St.At(Nat.add(i, h)), l1, h1), +hz: {(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) && Ck.Put.ok(Qr.Rule.zo(ru), 1n+Nat.add(i, h))) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Own.SameAbove6(m1, m3),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+m2, +hp1) = can1
  +b = Nat.add(i, h)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m1, 1, St.At(b), l1, h1, m2, 1, hp1), hsz)
  +hws2 = Own.wds.set.fits31(ws, b, w1, q, fq, hle_q1, hws)
  cell_two.body.of2(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, m2, pc, acc,
    hb1, hb2, hne1, hne2, eaddr, eaddr2, hws, hws2, hp1, hr1, hr2, hi1, r5_1, ins,
    Rf.buf.can(m2, 1, q, 1n+b, l2, h2w, hsz2, fq, hle_q2), hz)

def cell_two.body.cnt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  hcnt: St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), +hz: {(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) && Ck.Put.ok(Qr.Rule.zo(ru), 1n+Nat.add(i, h))) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Own.SameAbove6(m1, m3),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+q, (hle_pq, (hlt_q, (+hsz, _)))) = hcnt
  +b = Nat.add(i, h)
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hb1 = Li.le([b, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hb2, Unit{}), {==})
  +hle_q2 : Li.Le(1n+(1n+b), Q.times2(13n, q)) =
    K.le.trans(1n+(1n+b), Q.times2(13n, pg), Q.times2(13n, q), hb2,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hle_q1 = Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle_q2, Unit{}), {==})
  +hf8 = Own.le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hle_q1, Unit{}), {==}))
  +eaddr : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%K.add.comm(h, i) : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32}; Rf.cell.addr(h, i, hf8))
  +eaddr2 : {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+b) : U32} =
    Equal.trans(U32, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), U32.add(St.At(b), 2), St.At(1n+b),
      Equal.cong(U32, U32, z => U32.add(z, 2), U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr),
      Own.at.succ(b))
  +hne1 = Own.ge2.ne1(b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}))
  +hne2 = Own.ge2.ne1(1n+b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (hge2, Unit{}), {==}))
  cell_two.body.of1(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc,
    q, hsz, fq, hb1, hb2, hle_q1, hle_q2, hne1, hne2, eaddr, eaddr2, hws, hr1, hr2, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, l1, h1, hsz, fq, hle_q1), hz)

def cell_two.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w), +hz: {(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) && Ck.Put.ok(Qr.Rule.zo(ru), 1n+Nat.add(i, h))) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Own.SameAbove6(m1, m3),
          Own.P2T(Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+hi1, r5_1) = hi5
  cell_two.body.cnt(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc, hge2, hb2, hws, hr1, hr2, hi1, r5_1, ins,
    Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1), hz)

def cell_two.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w), +hz: {(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)) && Ck.Put.ok(Qr.Rule.zo(ru), 1n+Nat.add(i, h))) == True{} : Bool}) ->
  Own.P2T({N.fits(Nms.n31(), Nv.Wds.length(Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2))) == True{} : Bool},
      StepTo0(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), Sp.Streams{gs_h, xs, qs}, most)):
  +b = Nat.add(i, h)
  +hb1 = Li.le([b, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hb2, Unit{}), {==})
  +hws1 = Own.wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, b, w1, hb1, hws, hi5)
  +hws2 = Own.wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, Nt.Wds.set(ws, b, w1), 1n+b, w2, hb2,
    hws1, hi5)
  (hws2,
   wake.turn0(ru, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
     Nt.State{Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), Sp.Streams{gs_h, xs, qs}, most,
     (hgs, (hvs, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
       cell_two.body(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc, hge2, hb2, hws, hr1, hr2, hi1, fins(m1)(ws1)(lw), hz)))

def new.body.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hfit: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +hge6: Li.Le(6n, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  +hw16: {Me.Write(m1, 0, 16, Cd.Low8(Nat.add(len, h))) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +rhp: F.At(m1, 0, 16, Cd.Low8(h)),
  +rptr: Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))),
  +hi2: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
  r5_2: Ov.Reads(m2, 0, 5, 0),
  +ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  can_put: W.Can.two(m2, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), Cd.Low8(h), U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), 4294967295, m3))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m3, +hp) = can_put
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +h2 = Nat.add(len, h)
  +rh = U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hp_ch : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), St.At(slot), Sp.place.comm(fp, Nv.Wds.length(vs))) : {T.Puts(m2, 0, _, Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hw16_ch : {Me.Write(m1, 0, 16, U32.add(Cd.Low8(h), Cd.Low8(len))) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(Cd.Low8(h), Cd.Low8(len)), Cd.Low8(h2), Own.low8.add(h, len)) : {Me.Write(m1, 0, 16, _) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw16)
  (m3,
    (Kq.trans(m3, m2, m1,
       Kq.local(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, Nv.Wds.length(vs), m2, Cd.Low8(h), rh, m3, hp, hi2, hsp, hvs),
       Kq.write.back(two, m1, 16, Cd.Low8(h2), m2, hw16, Sp.inv.r4(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2, hi2), {==})),
     (Own.same.mem.trans(m1, m2, m3, Own.same.mem.write(m1, 0, 16, Cd.Low8(h2), m2, hw16, {==}), Own.same.mem.put(m2, 0, St.At(slot), Cd.Low8(h), rh, m3, hp, {==})),
      ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh, m2, m3, hgs, hvs, hsp, hp, rptr, hi2),
        Sp.r5.put.ctl(m2, slot, Cd.Low8(h), rh, m3, hp, hfit, hge6, r5_2)),
       (Tz.new.fine(ru, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, ins, Qr.fine.made(ru, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, Cd.Low8(h), rh, Qo.good(n, t, is_d, h, ru, Cd.Low8(h), rh, Qo.held(n, t, is_d, h, Cd.Low8(h), rh, rptr), hq, {==}, Re.whole.hi(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh, rptr)), Qc.gives(two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, Cd.Low8(h), m2, Qr.ins.plain(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(fp), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), ins), rhp, hw16_ch))), D.one(49, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), 4294967295, U32.from_nat(Nv.Wds.length(vs)), Cd.Low8(h), rh, U32.from_nat(fp), m2, m3,
         Qr.ins.plain(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(fp), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), ins), Ch.new(two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, Cd.Low8(h), m2, rhp, hw16_ch), ({==}, {==}), hp_ch,
         Ms.inv.puts(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2, Nv.Wds.length(vs), hi2, hsp, hvs)))))))

def new.body.w16(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hf8_1: {N.fits(Nms.n32(), Q.times2(3n, h)) == True{} : Bool},
  +hf8_2: {N.fits(Nms.n32(), Q.times2(3n, Nat.add(len, h))) == True{} : Bool},
  +hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  rhp: F.At(m1, 0, 16, Cd.Low8(h)),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  can16: W.Can(m1, 0, 16, Cd.Low8(Nat.add(len, h))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), 4294967295, m3))))>:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hw16) = can16
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +h2 = Nat.add(len, h)
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hi2 = Own.inv.write.hp(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, m2, h2, hw16, hf8_1, hf8_2, (hgs, (hvs_le, hsp)), hi1)
  +r5_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Some{0}, W.other(m1, 0, 16, Cd.Low8(h2), m2, 0, 5, hw16, {==}), r5_1)
  +hr2 = Fr.room.move(m1, m2, top, W.size(m1, 0, 16, Cd.Low8(h2), m2, 0, hw16), W.other(m1, 0, 16, Cd.Low8(h2), m2, 3, 4, hw16, {==}), hr1)
  +rh = U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))
  +erh : {rh == Re.Number(n, Cd.Ptr.high(t, is_d, True{})) : U32} =
    Equal.trans(U32, rh, U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), Bool.pick(U32, is_d, 16, 0)), Re.Number(n, Cd.Ptr.high(t, is_d, True{})),
      Equal.cong(U32, U32, z => U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), z), U32.and(acc, Cd.Cell.asks(t)), Bool.pick(U32, is_d, 16, 0), hacc),
      Own.ptr.high.add(n, t, is_d, hheld))
  +rptr : Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh) =
    (%Equal.sym(U32, rh, Re.Number(n, Cd.Ptr.high(t, is_d, True{})), erh) : Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), _);
     Own.ptr.is.of(n, t, is_d, h, hheld, hf8_1))
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hlt_end = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m2, top, slot, hr2, hlt_end)
  +hge6 = Li.le([Nv.Wds.length(vs), fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  new.body.put(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, m2, pc, acc,
    (hgs, (hvs, hsp)), hfit, hge6, hw16, rhp, rptr, hi2, r5_2, ins,
    Fr.room.can(m2, top, slot, Cd.Low8(h), rh, hr2, hlt_end), hq)

def new.body.cnt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  hcnt: St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), 4294967295, m3))))>:
  (+q, (hle_pq, (hlt_q, _))) = hcnt
  +hr1 = Sp.inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +h2 = Nat.add(len, h)
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +hle_q : Li.Le(h2, Q.times2(13n, q)) =
    K.le.trans(h2, Q.times2(13n, pg), Q.times2(13n, q), hlen,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Dou.fits.times2(13n, Nms.n16(), q, fq)
  +hf8_2 = Dou.fits.times2(3n, Nms.n29(), h2, N.fits.le(Nms.n29(), h2, Q.times2(13n, q), hle_q, f29q))
  +hf8_1 = Dou.fits.times2(3n, Nms.n29(), h, N.fits.le(Nms.n29(), h, Q.times2(13n, q),
    Li.le([len, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{1n}, Li.E.v{2n}, (hle_q, Unit{}), {==}), f29q))
  +rhp = Own.hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1)
  +h16_end = Li.le([Nat.mul(Nms.n16(), Nat.double(top))], [], Li.E.k{9n}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})
  +in16 = K.p2.fst(W.In(m1, 0, St.At(8n)), W.In(m1, 0, U32.add(St.At(8n), 1)), Fr.room.in.slot(m1, top, 8n, hr1, h16_end))
  new.body.w16(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc,
    bounds, hf8_1, hf8_2, hheld, hacc, rhp, hi1, r5_1, ins,
    W.can(m1, 0, 16, Cd.Low8(h2), in16), hq)

def new.body(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    Own.P2T(Kq.Same3(m1, m3),
      Own.P2T(Own.SameMem(m1, m3),
        Own.P2T(Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, U32.add(pc, 4), 4294967295, m3))))>:
  (+hi1, r5_1) = hi5
  new.body.cnt(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, bounds, hlen, hheld, hacc, hi1, r5_1, ins,
    Own.inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1), hq)

def new.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  StepTo(ru, 2n, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, U32.add(pc, 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most):
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(ru, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, pc, acc, U32.add(pc, 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs_le, hsp)), htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      new.body(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, (hgs, (hvs, hsp)), hlen, hheld, hacc, hi1, fins(m1)(ws1)(lw), hq))

def FieldsIns(+ru: Qr.Rule, +two: U32, vals: List<&2, Nt.Wd>, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +fp: U32, +i: Nat) -> Type:
  match vals:
    case Nil{}:
      Unit
    case Con{+w, Nil{}}:
      Sigma<&2, &1, U32, e_ins => Sigma<&2, &1, U32, lo => Sigma<&2, &1, U32, hi => Sigma<&2, &1, U32, yl => Sigma<&2, &1, U32, yh =>
        Own.P2T(Re.Is(n, w, lo, hi),
          @+m1: Mm.Buffers -> Kq.Same3(m0, m1) -> Own.SameAbove6(m0, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
            Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, fp, 59, e_ins, U32.from_nat(i), lo, hi, yl, yh))>>>>>
    case Con{+w1, Con{+w2, rest}}:
      Sigma<&2, &1, U32, e_ins => Sigma<&2, &1, U32, l1 => Sigma<&2, &1, U32, h1 => Sigma<&2, &1, U32, l2 => Sigma<&2, &1, U32, h2 =>
        Own.P2T(Re.Is(n, w1, l1, h1), Own.P2T(Re.Is(n, w2, l2, h2),
          Own.P2TT(@+m1: Mm.Buffers -> Kq.Same3(m0, m1) -> Own.SameAbove6(m0, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
                 Mt.Ins(two, Qr.Rule.zo(ru), m2, pc, fp, 60, e_ins, U32.from_nat(i), l1, h1, l2, h2),
               FieldsIns(ru, two, rest, n, m0, U32.add(pc, 4), fp, 2n+i))))>>>>>

def fields.ins.move(+ru: Qr.Rule, +two: U32, vals: List<&2, Nt.Wd>, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +fp: U32, +i: Nat,
  +s3: Kq.Same3(m0, m1), +sa6: Own.SameAbove6(m0, m1), fi: FieldsIns(ru, two, vals, n, m0, pc, fp, i)) -> FieldsIns(ru, two, vals, n, m1, pc, fp, i):
  match vals fi:
    case Nil{} _:
      Unit{}
    case Con{_, Nil{}} Tuple{+e_ins, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{hr, f}}}}}}:
      (e_ins, (lo, (hi, (yl, (yh, (hr, +m2 => s32 => sa62 => f(m2)(Kq.trans(m2, m1, m0, s32, s3))(Own.same_above6.trans(m0, m1, m2, sa6, sa62))))))))
    case Con{_, Con{_, rest}} Tuple{+e_ins, Tuple{+l1, Tuple{+h1, Tuple{+l2, Tuple{+h2, Tuple{hr1, Tuple{hr2, Tuple{f, more}}}}}}}}:
      (e_ins, (l1, (h1, (l2, (h2, (hr1, (hr2, (+m2 => s32 => sa62 => f(m2)(Kq.trans(m2, m1, m0, s32, s3))(Own.same_above6.trans(m0, m1, m2, sa6, sa62)),
        fields.ins.move(ru, two, rest, n, m0, m1, U32.add(pc, 4), fp, 2n+i, s3, sa6, more)))))))))

def fields.put.join(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws_end: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +asks: U32, +ok_d: Bool, +w1: Nt.Wd, +w2: Nt.Wd, +rest: List<&2, Nt.Wd>,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +j1: Nat, +io: Sp.Streams, +most: U32,
  +hj1: L.Le(j1, 2n), +s3_1: Kq.Same3(m, m1), sm_1: Own.SameMem(m, m1),
  res2: Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(asks, acc2, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))),
      StepTo(ru, Nat.double(Own.FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, Sure.Steps(ru, j1, c, most), m1, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Own.FieldsSteps(rest)), 2n)), acc2, io, most))>) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(asks, acc2, Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))),
      StepTo(ru, Nat.double(1n+Own.FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(1n+Own.FieldsSteps(rest)), 2n)), acc2, io, most))>:
  (+acc2, (hacc_end, (+j2, (+m2, (+hj2, (+s3_2, (sm_2, (hi2, hat2)))))))) = res2
  +eacc : {Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest)) == Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)))) : Bool} =
    Equal.trans(Bool, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest)),
      Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))),
      Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)))),
      Bo.and.assoc(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)),
      Bo.and.assoc(ok_d, Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))
  +sp = Fr.Depth(cs)
  +epc = Own.u32.add.mul4(pc, Own.FieldsSteps(rest))
  +hj = Li.le([j1, j2, Own.FieldsSteps(rest)], [Li.Two{Li.E.v{0n}, Li.E.k{2n}}, Li.Two{Li.E.v{1n}, Li.E.d{Li.E.v{2n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{2n}}}, (hj1, (hj2, Unit{})), {==})
  +hat_end : Sp.InFrame(Sure.Steps(ru, Nat.add(j1, j2), c, most), m2, U32.add(pc, U32.shln(U32.from_nat(1n+Own.FieldsSteps(rest)), 2n)), sp, top, bank, two, acc2, io) =
    (%epc : Sp.InFrame(Sure.Steps(ru, Nat.add(j1, j2), c, most), m2, _, sp, top, bank, two, acc2, io);
     %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(j1, j2), c, most), Sure.Steps(ru, j2, Sure.Steps(ru, j1, c, most), most), Hsq.steps.add(ru, j1, j2, c, most)) :
       Sp.InFrame(_, m2, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Own.FieldsSteps(rest)), 2n)), sp, top, bank, two, acc2, io);
     hat2)
  (acc2,
    ((%eacc : Own.FieldsAcc(asks, acc2, _); hacc_end),
     (Nat.add(j1, j2), (m2,
       (hj,
        (Kq.trans(m2, m1, m, s3_2, s3_1),
         (Own.same.mem.trans(m, m1, m2, sm_1, sm_2),
          (hi2, hat_end))))))))

def fields.put.after1(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws1: List<&2, Nt.Wd>, +ws_end: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +asks: U32, +ok_d: Bool, +w1: Nt.Wd, +w2: Nt.Wd, +rest: List<&2, Nt.Wd>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc1: U32, +io: Sp.Streams, +most: U32,
  res1: Own.P2T({N.fits(Nms.n31(), Nv.Wds.length(ws1)) == True{} : Bool},
    StepTo0(ru, 2n, n, top, two, Nt.State{ws1, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc1, io, most)),
  go: @+j1: Nat -> @+m1: Mm.Buffers -> {N.fits(Nms.n31(), Nv.Wds.length(ws1)) == True{} : Bool} -> Kq.Same3(m, m1) -> Own.SameAbove6(m, m1) ->
    Sp.Inv5(n, top, two, Nt.State{ws1, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1) ->
    Sp.InFrame(Sure.Steps(ru, j1, c, most), m1, U32.add(pc, 4), Fr.Depth(cs), top, bank, two, acc1, io) ->
    Sigma<&2, &2, U32, acc2 =>
      K.P2(Own.FieldsAcc(asks, acc2, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))),
        StepTo(ru, Nat.double(Own.FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, Sure.Steps(ru, j1, c, most), m1, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Own.FieldsSteps(rest)), 2n)), acc2, io, most))>) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(asks, acc2, Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))),
      StepTo(ru, Nat.double(1n+Own.FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(1n+Own.FieldsSteps(rest)), 2n)), acc2, io, most))>:
  (+hws2, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (hi1, hat1)))))))) = res1
  fields.put.join(ru, n, top, two, ws_end, h, gs_rest, pg, cap, ok, vs, cs, bank, asks, ok_d, w1, w2, rest, c, m, m1, pc, j1, io, most, hj1, s3_1, sm_1,
    go(j1)(m1)(hws2)(s3_1)(sa6_1)(hi1)(hat1))

def cell.step.drop(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -A: Data, r: Own.P2T(A, StepTo0(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most))) ->
  StepTo(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most):
  (_, st) = r
  step.to0.drop(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, st)

def fields.put.step(+ru: Qr.Rule, vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +asks: U32, +ok_d: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hlen: Li.Le(Nat.add(Nv.Wds.length(vals), Nat.add(i, h)), Q.times2(13n, pg)),
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hasks: Bool.pick(Data, U32.is_eq(asks, 16), Unit, {asks == 0 : U32}),
  +hacc: Own.FieldsAcc(asks, acc, ok_d),
  +hfl: Own.FieldsFlagged(asks, vals),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fi: FieldsIns(ru, two, vals, n, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), i), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nat.add(Nv.Wds.length(vals), i)) == True{} : Bool}) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(asks, acc2, Bool.and(ok_d, Nt.Wd.all_data(vals))),
      StepTo(ru, Nat.double(Own.FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, Nat.add(i, h)), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2, Sp.Streams{gs_h, xs, qs}, most))>:
  match vals hlen hfl fi hz:
    case Nil{} _ _ _ _:
      (acc,
        ((%Equal.sym(Bool, Bool.and(ok_d, True{}), ok_d, Own.bool.and.true(ok_d)) : Own.FieldsAcc(asks, acc, _); hacc),
         (0n, (m, ({==}, (Kq.refl(m), (Own.same.mem.refl(m), (hi5, (%Equal.sym(U32, U32.add(pc, 0), pc, H.u32.add.zero(pc)) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs); hat)))))))))
    case Con{+w, Nil{}} +hl1 hfl1 Tuple{+e_ins, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{+hr, f}}}}}} +hz1:
      +fbit = Own.fields.fbit.head(U32.is_eq(asks, 16), w, Nil{}, n, lo, hi, hfl1, hr)
      +hacc2 : Own.FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w), True{}))) =
        (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(w), True{}), Nt.Wd.is_data(w), Own.bool.and.true(Nt.Wd.is_data(w))) : Own.FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, _));
         Own.fields.acc.step(asks, acc, hi, ok_d, Nt.Wd.is_data(w), hacc, fbit, hasks))
      +st = cell.step.drop(ru, n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), Sp.Streams{gs_h, xs, qs}, most,
        {N.fits(Nms.n31(), Nv.Wds.length(Nt.Wds.set(ws, Nat.add(i, h), w))) == True{} : Bool},
        cell.step(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hl1, hws, hr, hi5, hat, +m1 => +ws1 => lw => f(m)(Kq.refl(m))(Own.same_above6.refl(m))(ws1)(m1)(lw), K.and.l(Ck.Put.ok(Qr.Rule.zo(ru), Nat.add(i, h)), Ck.Puts.ok(Qr.Rule.zo(ru), h, i), hz1)))
      (U32.and(acc, hi), (hacc2, st))
    case Con{+w1, Con{+w2, +rest}} +hl2 hfl2 Tuple{+e_ins, Tuple{+l1, Tuple{+h1, Tuple{+l2, Tuple{+h2, Tuple{+hr1, Tuple{+hr2, Tuple{f, more}}}}}}}} +hz2:
      +b = Nat.add(i, h)
      +ws1 = Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2)
      +hb2 = Li.le([Nv.Wds.length(rest), b, Q.times2(13n, pg)],
        [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}, (hl2, Unit{}), {==})
      +fbit1 = Own.fields.fbit.head(U32.is_eq(asks, 16), w1, Con{w2, rest}, n, l1, h1, hfl2, hr1)
      +hfl_1 = Own.fields.fl.tail(U32.is_eq(asks, 16), w1, Con{w2, rest}, hfl2)
      +fbit2 = Own.fields.fbit.head(U32.is_eq(asks, 16), w2, rest, n, l2, h2, hfl_1, hr2)
      +hfl_rest = Own.fields.fl.tail(U32.is_eq(asks, 16), w2, rest, hfl_1)
      +hacc1 = Own.fields.acc.step(asks, acc, h1, ok_d, Nt.Wd.is_data(w1), hacc, fbit1, hasks)
      +hacc12 : Own.FieldsAcc(asks, U32.and(acc, U32.and(h1, h2)), Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2))) =
        (%Own.u32.and.assoc(acc, h1, h2) : Own.FieldsAcc(asks, _, Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)));
         Own.fields.acc.step(asks, U32.and(acc, h1), h2, Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2), hacc1, fbit2, hasks))
      +hl_rest = Li.le([Nv.Wds.length(rest), i, h, Q.times2(13n, pg)],
        [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}],
        Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}, (hl2, Unit{}), {==})
      fields.put.after1(ru, n, top, two, ws1, Nt.Mem.put(rest, ws1, 2n+b), h, gs_rest, pg, cap, ok, vs, cs, bank, asks, ok_d, w1, w2, rest,
        c, m, pc, U32.and(acc, U32.and(h1, h2)), Sp.Streams{gs_h, xs, qs}, most,
        cell_two.step(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hb2, hws, hr1, hr2, hi5, hat, +m1 => +ws1_lo => lw => f(m)(Kq.refl(m))(Own.same_above6.refl(m))(ws1_lo)(m1)(lw), Tz.puts.two(Qr.Rule.zo(ru), h, Nv.Wds.length(rest), i, hz2)),
        +j1 => +m1 => hws2 => s3_1 => sa6_1 => hi1 => hat1 =>
          fields.put.step(ru, rest, n, top, two, ws1, h, gs_rest, pg, cap, ok, vs, cs, bank, 2n+i, asks, Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)),
            Sure.Steps(ru, j1, c, most), m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2)), gs_h, xs, qs, most,
            hgs, hvs, hsp, htop, hge2, hl_rest, hws2, hasks, hacc12, hfl_rest, hi1, hat1,
            fields.ins.move(ru, two, rest, n, m, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 2n+i, s3_1, sa6_1, more), Tz.puts.move(Qr.Rule.zo(ru), h, Nv.Wds.length(rest), i, hz2)))

def cell.q0.step.of(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wx: Nt.Wd, +lx: U32, +hx: U32, +wy: Nt.Wd, +ly: U32, +hy: U32, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hge2: Li.Le(2n, h), +hlen_q: Li.Le(2n+h, Q.times2(13n, pg)),
  +htop: Li.Le(1n, top), +hvs_le: Li.Le(Nv.Wds.length(vs), top),
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  hrx: Re.Is(n, wx, lx, hx), +hry: Re.Is(n, wy, ly, hy),
  res1: Own.P2T({N.fits(Nms.n31(), Nv.Wds.length(Nt.Wds.set(ws, 1n+h, wy))) == True{} : Bool},
    StepTo0(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(ws, 1n+h, wy), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(4294967295, hy), io, most)),
  fi2: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Own.SameAbove6(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, 0, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nms.n29()), lx, hx),
  fi3: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, 8), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), 16, x2_new, Cd.Low8(2n), Re.Number(n, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{}))), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  StepTo(ru, 6n, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, U32.add(pc, 12), 4294967295, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hws1, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (+hi1, hat1)))))))) = res1
  +hacc_y : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), 16, 0) : U32} =
    (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(wy), True{}), Nt.Wd.is_data(wy), Own.bool.and.true(Nt.Wd.is_data(wy))) : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, _, 16, 0) : U32};
     Own.acc.and.step(4294967295, hy, True{}, Nt.Wd.is_data(wy), {==}, Own.wd.flagged.bit4(wy, n, ly, hy, hfy, hry)))
  +hhas_h : {Nt.Mem.has(h, pg) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(pg, Nms.n8192()), Q.times2(13n, pg), Fr.mul.times2(13n, pg)) : {Nat.is_lt(h, _) == True{} : Bool};
     K.le.lt(h, Q.times2(13n, pg), Li.le([h, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlen_q, Unit{}), {==})))
  +hne1_h = Own.ge2.ne1(h, hge2)
  +ecomm : {Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx) == Nt.Mem.put([wx, wy], ws, h) : List<&2, Nt.Wd>} = Own.wds.set.comm.succ(ws, h, wx, wy)
  +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{4n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc, 8), 4) == U32.add(pc, 12) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{12n}}}, {==})
  +c1 = Sure.Steps(ru, j1, c, most)
  +hrh = Own.hp.is.adr(n, top, two, Nt.Wds.set(ws, 1n+h, wy), h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1)
  +st2 : StepTo(ru, 2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), io, most) =
    (%ecomm : StepTo(ru, 2n, n, top, two, Nt.State{_, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), io, most);
     %epc8 : StepTo(ru, 2n, n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, _, U32.and(4294967295, hy), io, most);
     ins.store(ru, n, top, two, Nt.Wds.set(ws, 1n+h, wy), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, Nt.Wd.adr{h}, 0n, h, wx, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nms.n29()), lx, hx,
       c1, m1, U32.add(pc, 4), U32.and(4294967295, hy), Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs_le, hsp, htop, {==}, hhas_h, hne1_h, hws1, hrh,
       hrx, hi1, hat1, +m2 => +ws2 => lw2 => fi2(m1)(s3_1)(sa6_1)(ws2)(m2)(lw2), K.and.l(Ck.Put.ok(Qr.Rule.zo(ru), h), Ck.Put.ok(Qr.Rule.zo(ru), 1n+h), Tz.puts.two(Qr.Rule.zo(ru), h, 0n, 0n, hz))))
  step.trans.of(ru, 2n, 4n, j1, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, m1, U32.add(pc, 12), 4294967295, io, most, hj1, s3_1, sm_1,
    step.trans(ru, 2n, 2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
      Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
      Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
      cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), U32.add(pc, 12), 4294967295, io, most, st2,
      +c2 => +m2 => s3_2 => hi2 => hat2 =>
        %epc12 : StepTo(ru, 2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}), cs, bank, c2, m2, _, 4294967295, io, most)
        new.step(ru, n, top, two, Nt.Mem.put([wx, wy], ws, h), h, gs_rest, pg, cap, ok, vs, cs, bank, Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), 2n, x2_new,
          c2, m2, U32.add(pc, 8), U32.and(4294967295, hy), Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, hsp, hlen_q, Unit{}, hacc_y, hi2, hat2,
          +m3 => +ws3 => lw3 => fi3(m2)(Kq.trans(m2, m1, m, s3_2, s3_1))(ws3)(m3)(lw3), {==})))

def cell.q0.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wx: Nt.Wd, +lx: U32, +hx: U32, +wy: Nt.Wd, +e_ins1: U32, +ly: U32, +hy: U32, +yl1: U32, +yh1: U32, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  hrx: Re.Is(n, wx, lx, hx), +hry: Re.Is(n, wy, ly, hy),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, 4294967295, gs_h, xs, qs),
  fi1: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 59, e_ins1, 1, ly, hy, yl1, yh1),
  fi2: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Own.SameAbove6(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 55, 0, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), Nms.n29()), lx, hx),
  fi3: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, 8), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), 16, x2_new, Cd.Low8(2n), Re.Number(n, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{}))), +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, 2n) == True{} : Bool}) ->
  StepTo(ru, 6n, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, U32.add(pc, 12), 4294967295, Sp.Streams{gs_h, xs, qs}, most):
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen)
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  cell.q0.step.of(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, wx, lx, hx, wy, ly, hy, x2_new,
    c, m, pc, Sp.Streams{gs_h, xs, qs}, most, (hgs, (hvs, hsp)), hge2, hlen_q, htop, hvs_le, hfy, hrx, hry,
    cell.step(ru, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, 1n, wy, e_ins1, ly, hy, yl1, yh1, c, m, pc, 4294967295, gs_h, xs, qs, most,
      hgs, hvs_le, hsp, htop, hge2, hlen_q, hws, hry, hi5, hat, fi1, K.and.r(Ck.Put.ok(Qr.Rule.zo(ru), h), Ck.Put.ok(Qr.Rule.zo(ru), 1n+h), Tz.puts.two(Qr.Rule.zo(ru), h, 0n, 0n, hz))),
    fi2, fi3, hz)

def cell.general.step.of(+ru: Qr.Rule, +t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(Con{Nt.Wd.adr{h}, gs_rest}, 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hlen_q: Li.Le(Nat.add(Nv.Wds.length(vals), h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hnot_q0: {Own.Cell.not_q0(t) == True{} : Bool},
  res1: Sigma<&2, &2, U32, acc2 =>
    K.P2(Own.FieldsAcc(Cd.Cell.asks(t), acc2, Bool.and(True{}, Nt.Wd.all_data(vals))),
      StepTo(ru, Nat.double(Own.FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2, io, most))>,
  fnew: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(Nv.Wds.length(vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}) ->
  StepTo(ru, Nat.add(Nat.double(Own.FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+acc2, (+hacc2, st1)) = res1
  +hacc_d : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, Nt.Cell.is_data(t, vals), 16, 0) : U32} =
    (%Own.cell.is_data.of(t, vals, hnot_q0) : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, _, 16, 0) : U32}; hacc2)
  step.trans(ru, Nat.double(Own.FieldsSteps(vals)), 2n, n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2,
    U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, io, most, st1,
    +c1 => +m1 => s3_1 => hi1 => hat1 =>
      new.step(ru, n, top, two, Nt.Mem.put(vals, ws, h), h, gs_rest, pg, cap, ok, vs, cs, bank, t, Nt.Cell.is_data(t, vals), Nv.Wds.length(vals), x2_new,
        c1, m1, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), acc2, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hgs, hvs, hsp, hlen_q, hheld, hacc_d, hi1, hat1,
        +m2 => +ws2 => lw2 => fnew(m1)(s3_1)(ws2)(m2)(lw2), hq))

def cell.general.step(+ru: Qr.Rule, +t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.Regs(Con{Nt.Wd.adr{h}, gs_rest}),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(Nv.Wds.length(vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hws: {N.fits(Nms.n31(), Nv.Wds.length(ws)) == True{} : Bool},
  hheld: Re.Held(n, t),
  +hnot_q0: {Own.Cell.not_q0(t) == True{} : Bool},
  +hfl: Own.FieldsFlagged(Cd.Cell.asks(t), vals),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, 4294967295, gs_h, xs, qs),
  fi: FieldsIns(ru, two, vals, n, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 0n),
  fnew: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    Mt.Ins(two, Qr.Rule.zo(ru), m2, U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 49, 0, U32.from_nat(Nv.Wds.length(vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(Nv.Wds.length(vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))), +hq: {Qo.Cell.ok(ru, t, h) == True{} : Bool}, +hz: {Ck.Puts.ok(Qr.Rule.zo(ru), h, Nv.Wds.length(vals)) == True{} : Bool}) ->
  StepTo(ru, Nat.add(Nat.double(Own.FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(Nv.Wds.length(vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(Own.FieldsSteps(vals)), 2n)), 4), 4294967295, Sp.Streams{gs_h, xs, qs}, most):
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(Nat.add(Nv.Wds.length(vals), h), Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(Nat.add(Nv.Wds.length(vals), h), _); hlen)
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  cell.general.step.of(ru, t, vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, x2_new, c, m, pc, Sp.Streams{gs_h, xs, qs}, most,
    (hgs, (hvs, hsp)), hlen_q, hheld, hnot_q0,
    fields.put.step(ru, vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, 0n, Cd.Cell.asks(t), True{},
      c, m, pc, 4294967295, gs_h, xs, qs, most, hgs, hvs_le, hsp, htop, hge2, hlen_q, hws, Own.cell.asks.cases(t), Own.cell.asks.acc0(t), hfl, hi5, hat, fi, Tz.puts.all(Qr.Rule.zo(ru), h, Nv.Wds.length(vals), hz)),
    fnew, hq)
