import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./decode.bend as De
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./ruled_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ./control.bend as Own

# Generated from control.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def stop6.served(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32,
  +r: Md.Rest, +most: U32, +a: U32, +n: U32, +qs: Md.Bytes(),
  hk1: L.Le(k1, 1n), hs: Qr.Served(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, pc2, fp2, alt2, sp2, acc2, r, most, 6, a, n), hshut: Hsq.Shut(ru, c, Nat.add(k1, 2n), qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, qs, most))>:
  (_, (esrv, _)) = hs
  +ec = Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, 2n), c, most), Sure.Step(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hsq.steps.add(ru, k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), (hshut, ec)))

def stop6.words(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +left2: U32, +b2: Nat, +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), +r0: Ov.Reads(m2, 0, 0, 6),
  +hlive: Lv.Live(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, Sp.Rest(ts2, io)),
  h3: Sigma<&2, &2, U32, a => Ov.Reads(m2, 0, 3, a)>,
  h4: Sigma<&2, &2, U32, nv => Ov.Reads(m2, 0, 4, nv)>) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, Sp.replies(io), most))>:
  (+a, +ha) = h3
  (+nv, hn) = h4
  stop6.served(ru, c, k1, m2, pc2, fp2, alt2, sp2, acc2, Sp.Rest(ts2, io), most, a, nv, Sp.replies(io), hk1,
    Qr.over(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, left2, pc2, fp2, alt2, sp2, two, acc2, b2, Sp.Rest(ts2, io), most, 6, a, nv, g2, hlive, r0, ha, hn, Qr.asked(m2, fp2, 6, a, r0, ha, {==})),
    Hsq.shut.of(ru, c, k1, T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, ts2, io, most, hlive))

def stop6.none(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +io: Sp.Streams, +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hst: Aw.Stopped(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m2, pc2, fp2, alt2, sp2, two, acc2, Sp.grants(io), Sp.inputs(io), Sp.replies(io))) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, Sp.replies(io), most))>:
  (+left2, (+b2, (+ts2, hlive))) = hst
  stop6.words(ru, c, k1, m2, pc2, fp2, alt2, sp2, two, acc2, left2, b2, ts2, io, most, hk1, g2, r0, hlive,
    Aw.word(m2, 3, g2, {==}), Aw.word(m2, 4, g2, {==}))

def GoStep(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m2),
        K.P2(Own.Same125(m, m2),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
            Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, sp, top, bank, two, acc, io)))))>>

def TrapStep(+ru: Qr.Rule, -c: Md.Cfg, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Hsq.Stop(ru, c, k, Oc.Outcome.no_result{}, qs, most))>

def goto.wrong.exec(+ru: Qr.Rule, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  hat2: F.At(m2, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+yl, (+yh, ins)) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==}), {==}),
    Own.stop6.quiet(m3, most, r0_3))
  stop6.none(ru, c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g3, r0_3, hst)

def goto.wrong.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  hg: Own.RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = Own.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = H.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; Own.cell.fits20(g, at, n, place, gh, m2, fp, hg2))
  +hins0 = Own.block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = Own.number.k(n, arity)
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>>}
  goto.wrong.exec(ru, top, two, sp, bank, place, gh, arity, f_arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m2, pc, acc, left, b, ts, io, most, hk, g2, hat2, ne, up, hins)

def goto.wrong.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: Own.RefVal(g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.wrong.woke(ru, n, top, two, sp, bank, g, place, gh, arity, f_arity, rest, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hg, hat, ne, hb,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

def goto_one.wrong.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hfi: {N.fits(Nms.n20(), i) == True{} : Bool},
  +hg_nc: Own.NonCell(g), +hy_nc: Own.NonCell(y),
  hg: Own.RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hy: Own.RefVal(y, n, yl, yh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = Own.ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hy2 = Own.ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hy)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = Own.block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, Own.fits20.from_nat(i, hfi), hg2, hy2, hb2)
  +en = Own.number.k(n, arity)
  +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto_one.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==}), {==}),
    Own.stop6.quiet(m3, most, r0_3))
  stop6.none(ru, c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g3, r0_3, hst)

def goto_one.wrong.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hfi: {N.fits(Nms.n20(), i) == True{} : Bool},
  +hg_nc: Own.NonCell(g), +hy_nc: Own.NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: Own.RefVal(g, n, place, gh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hy: Own.RefVal(y, n, yl, yh, m, Fr.Fp(Fr.Depth(cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.wrong.woke(ru, n, top, two, sp, bank, g, y, i, place, gh, yl, yh, arity, f_arity, rest, c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hfi, hg_nc, hy_nc, hg, hy, hat, ne, hb,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

def trap.exec(+ru: Qr.Rule, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  up: Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 70, 0, 6, xl, xh, yl, yh)>>>>) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 3, xl)
  +hw1 = Lo.wrote(m2, 3, xl, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 3, xl, m3, 0, hw1))
  +m4 = Sv.Spirv.with_control(m3, 4, yl)
  +hw2 = Lo.wrote(m3, 4, yl, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 4, yl, m4, 0, hw2))
  +m5 = Sv.Spirv.with_control(m4, 0, 6)
  +hw3 = Lo.wrote(m4, 0, 6, g4, {==})
  +g5 = Lo.big.move(m4, m5, g4, W.size(m4, 0, 0, 6, m5, 0, hw3))
  +r0_5 = W.there(m4, 0, 0, 6, m5, hw3)
  +hst = Qr.ending(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m5, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    Qr.none(ru, 70, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 6, xl, xh, U32.from_nat(fp), m5,
      ins, Ch.host(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, m3, m4, m5, hw1, hw2, hw3), ({==}, {==}), {==}),
    Own.stop6.quiet(m5, most, r0_5))
  stop6.none(ru, c, k, m5, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, io, most, hk, g5, r0_5, hst)

def trap.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  wk: Spq.WokeCalm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io, most)) ->
  TrapStep(ru, c, Sp.replies(io), most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = Own.block.ins.none(Ma.Op.host{}, 0, Cd.Word32.k{6}, rest, n, m2, pc, kc, fp, {==}, hb2)
  +en = Own.number.k(n, 6)
  +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, _, xl, xh, yl, yh)>>>>; hins0) :
    Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, 6, xl, xh, yl, yh)>>>>}
  trap.exec(ru, top, two, sp, bank, c, k, m2, pc, acc, left, b, ts, io, most, hk, g2, up, hins)

def trap.step(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  TrapStep(ru, c, qs, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}
  +hba : Bl.Block(Con{ins0, Own.Out.xs(r)}, n, m, pc, kc) = (%Own.out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb)
  trap.woke(ru, n, top, two, sp, bank, Own.Out.xs(r), c, m, pc, kc, acc, Sp.Streams{gs, xs, qs}, most, hba,
    Spq.wake.calm(ru, c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), at))
