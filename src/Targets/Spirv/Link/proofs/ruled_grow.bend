import Base
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/answers.bend as An
import ../../Machine/proofs/answers_counted.bend as An2
import ../../Machine/proofs/pages.bend as Pa
import ../../Machine/proofs/arrays.bend as Aa
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ar
import ./may_slots.bend as Ms
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./decode.bend as De
import ./ruled_decode.bend as Deq
import ./ruled_decode_answers.bend as Decq
import ./ruled_decode_pages.bend as Depq
import ./ruled_decode_arrays.bend as Deaq
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./ruled_step.bend as Spq
import ./writes.bend as Wr
import ./host_step.bend as Hs
import ./ruled_host_step.bend as Hsq
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Sl0
import ./ruled_ops.bend as Qo
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./grow.bend as Own
import ./ruled_keep.bend as Kq

# Generated from grow.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

# a word that says how many pages there are is before the frames
def count.p(fl: Bool) -> Li.Le(1n+Own.Gb.pn(fl), 64n):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def count.q(fl: Bool) -> Li.Le(1n+Own.Gb.qn(fl), 64n):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

# the count of the pages that the host left there
def aged.keep(y: Bool, +fl: Bool, +two: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +r4: Ov.Reads(m, 3, 4, two), a: Own.Aged(y, m, St.At(Own.Gb.qn(fl)), m2)) -> Kq.Same3(m, m2):
  match y a:
    case False{} +e:
      %e : Kq.Same3(m, _)
      Kq.refl(m)
    case True{} Tuple{+h, +p}:
      Kq.first(two, m, Own.Gb.qn(fl), 65536, h, m2, p, r4, count.q(fl))

def gift.keep(+two: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat, +r4: Ov.Reads(m, 3, 4, two), g: Own.Gift(m, u, q, q2)) -> Kq.Same3(m, u):
  match g:
    case Inl{Tuple{+e, _}}:
      %Equal.sym(Mm.Buffers, u, m, e) : Kq.Same3(m, _)
      Kq.refl(m)
    case Inr{Tuple{+tws, Tuple{+tcs, Tuple{_, +p}}}}:
      +m1 = Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs)
      Kq.trans(u, m1, m, Kq.first(two, m1, Nms.n17(), U32.from_nat(q2), 0, u, p, Equal.trans(Maybe<&2, U32>, Me.Read(m1, 3, 4), Me.Read(m, 3, 4), Some{two}, Hs.resize.read.other(m, 1, 3, 4, U32.mul(U32.from_nat(q2), 16384), tws, tcs, {==}), r4), {==}),
        Kq.resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs, {==}, {==}))

# the program finds what it left there, and no cell is half moved that was not
def Found(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q2: Nat) -> Data:
  K.P2(Kq.Keep(m, u), Own.Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2))

def Over.all(+fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +z: U32, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Kq.Keep(m, u), Own.Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u))

def keep.of(+m: Mm.Buffers, +m2: Mm.Buffers, s: Kq.Same3(m, m2)) -> Kq.Keep(m, m2):
  (_, k) = s
  k

def StepP(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  -io: Sp.Streams, -most: U32,
  -P: Mm.Buffers -> Data) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Kq.Same3(m, m2),
        K.P2(Bf.SameBuf2(m, m2),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
            K.P2(P(m2),
              Sp.InFrame(Sure.Steps(ru, k, c, most), m2, pc2, sp, top, bank, two, acc2, io))))))>>

def step.trans.fin(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k1: Nat, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P2: Mm.Buffers -> Data,
  +hk1: L.Le(k1, b1), +s3_1: Kq.Same3(m, m1), +s2_1: Bf.SameBuf2(m, m1),
  st2: StepP(ru, b2, n, top, two, s2, vs2, cs, bank, Sure.Steps(ru, k1, c, most), m1, pc2, acc2, io, most, P2)) ->
  StepP(ru, Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (+k2, (+m2, (+hk2, (+s3_2, (+s2_2, (hi2, (hp2, hat2))))))) = st2
  +sp = Fr.Depth(cs)
  +hk = Li.le([k1, k2, b1, b2], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==})
  (Nat.add(k1, k2), (m2,
    (hk,
     (Kq.trans(m2, m1, m, s3_2, s3_1),
      (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
       (hi2,
        (hp2,
         %Equal.sym(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Hsq.steps.add(ru, k1, k2, c, most)) :
           Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc2, io);
         hat2)))))))

def step.trans(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +gs_h1: List<&2, Maybe<&2, Nat>>, +io: Sp.Streams, +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  st1: StepP(ru, b1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, Sp.Streams{gs_h1, Sp.inputs(io), Sp.replies(io)}, most, P1),
  f: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Bf.SameBuf2(m, m1) ->
     Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) -> P1(m1) ->
     Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc1, gs_h1, Sp.inputs(io), Sp.replies(io)) ->
     StepP(ru, b2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, io, most, P2)) ->
  StepP(ru, Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (+k1, (+m1, (+hk1, (+s3_1, (+s2_1, (hi1, (hp1, hat1))))))) = st1
  step.trans.fin(ru, b1, b2, n, top, two, s2, vs2, cs, bank, c, m, m1, k1, pc2, acc2, io, most, P2, hk1, s3_1, s2_1,
    f(Sure.Steps(ru, k1, c, most))(m1)(s3_1)(s2_1)(hi1)(hp1)(hat1))

def TurnCont(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, -P: Mm.Buffers -> Data, -R: Data) -> Type:
  @+m2: Mm.Buffers -> Kq.Same3(m1, m2) -> Bf.SameBuf2(m1, m2) -> Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2) -> P(m2) ->
  Spq.Advance(ru, two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2) -> R

def wake.turn.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi: Sp.Inv(n, top, two, s1, vs1, cs, bank, m),
  -P: Mm.Buffers -> Data,
  woke: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(ru, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
     StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +s2_1 = Bf.same2.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s1, vs1, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  f(m1)(ws1)(lw)((hi1, r5_1))(+m2 => s3_2 => s2_2 => hi2 => hp2 => turn =>
    (1n+k, (m2,
      (hk,
       (Kq.trans(m2, m1, m, s3_2, s3_1),
        (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
         (hi2,
          (hp2,
           %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
             Sp.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc2, io);
           Qr.going(ru, Sure.Steps(ru, k, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)))))))))

def wake.turn(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s1, vs1, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  -P: Mm.Buffers -> Data,
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(ru, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
     StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s1, vs1, cs, bank, m, hi), hsp, htop)
  wake.turn.go(ru, n, top, two, s1, vs1, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, hgs, hvs, hsp, hi, P,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Sp.inv.calm(n, top, two, s1, vs1, cs, bank, m, hi), r5, nz, hat), f)

def InsQ(+ru: Qr.Rule, +two: U32, fl: Bool, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Data:
  match fl:
    case False{}:
      Mt.Ins.pages(two, Qr.Rule.zo(ru), m, pc, fp, n, e, d, x1, x2, y1, y2)
    case True{}:
      Mt.Ins.arrays(two, Qr.Rule.zo(ru), m, pc, fp, n, e, d, x1, x2, y1, y2)

def TurnQ(+ru: Qr.Rule, fl: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +m2: Mm.Buffers) -> Type:
  match fl:
    case False{}:
      Qr.Turns.pages(ru, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp, alt, sp, acc, m2)
    case True{}:
      Qr.Turns.arrays(ru, two, pc, fp, alt, sp, acc, m, False{}, pc2, fp, alt, sp, acc, m2)

def going.q(+ru: Qr.Rule, fl: Bool, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, dry: Own.Tells(fl, m, most),
  u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: TurnQ(ru, fl, two, pc, fp, alt, sp, acc, m, pc2, m2)) -> Aw.At(Sure.Step(ru, c, most), m2, pc2, fp, alt, sp, two, acc, gs, xs, qs):
  match fl dry t:
    case False{} n t0:
      Qr.going.pages(ru, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp, alt, sp, acc, m2, b, ts, gs, xs, qs, most, u, t0, n)
    case True{} n t0:
      Qr.going.arrays(ru, c, left, two, pc, fp, alt, sp, acc, m, pc2, fp, alt, sp, acc, m2, b, ts, gs, xs, qs, most, u, t0, n)

def lt.turn.q(+ru: Qr.Rule, fl: Bool, +neg: Bool, +a: U32, +b: U32, +off: U32, +e0: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: InsQ(ru, two, fl, m, pc, fp, Ts.Test(1, neg), e0, off, a, 0, b, 0)) -> TurnQ(ru, fl, two, pc, fp, alt, sp, acc, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), m):
  match fl i:
    case False{} +i0:
      Qo.less.pages(ru, neg, U32.is_lt(a, b), a, 0, b, 0, m, two, pc, fp, alt, sp, acc, e0, off, i0, Ts.lt(a, 0, b, 0, m, neg, two, pc, fp, alt, sp, acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case True{} +i0:
      Qo.less.arrays(ru, neg, U32.is_lt(a, b), a, 0, b, 0, m, two, pc, fp, alt, sp, acc, e0, off, i0, Ts.lt(a, 0, b, 0, m, neg, two, pc, fp, alt, sp, acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

def sub.turn.q(+ru: Qr.Rule, fl: Bool, +d: U32, +x: U32, +y: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +i: InsQ(ru, two, fl, m, pc, fp, 8, 0, d, x, 0, y, 0), +hp: {T.Puts(m, 0, S.Place(fp, d), U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +pl: My.Yes(My.Puts(two, S.Place(fp, d)))) -> TurnQ(ru, fl, two, pc, fp, alt, sp, acc, m, U32.add(pc, 4), m2):
  match fl i:
    case False{} +i0:
      (Qr.fine.pages(ru, 8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, i0, ({==}, {==})), Pa.does_one(8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, U32.sub(x, y), 0, fp, m, m2, Qr.pages.plain(two, Qr.Rule.zo(ru), m, pc, fp, 8, 0, d, x, 0, y, 0, i0), V.sub(x, 0, y, 0, m)(two)(pc)(fp)(alt)(sp)(acc)(0)(d), ({==}, {==}), hp, pl))
    case True{} +i0:
      (Qr.fine.arrays(ru, 8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, i0, ({==}, {==})), Aa.does_one(8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, U32.sub(x, y), 0, fp, m, m2, Qr.arrays.plain(two, Qr.Rule.zo(ru), m, pc, fp, 8, 0, d, x, 0, y, 0, i0), V.sub(x, 0, y, 0, m)(two)(pc)(fp)(alt)(sp)(acc)(0)(d), ({==}, {==}), hp, pl))

def TurnContQ(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, -P: Mm.Buffers -> Data, -R: Data) -> Type:
  @+m2: Mm.Buffers -> Kq.Same3(m1, m2) -> Bf.SameBuf2(m1, m2) -> Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2) -> P(m2) ->
  TurnQ(ru, fl, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, pc2, m2) -> R

def wake.turn.go.q(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi: Sp.Inv(n, top, two, s1, vs1, cs, bank, m),
  -P: Mm.Buffers -> Data,
  woke: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnContQ(ru, fl, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, P,
       StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
     StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
  StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +s3_1 = Kq.low(ws1, m, m1, lw)
  +s2_1 = Bf.same2.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s1, vs1, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  f(m1)(ws1)(lw)((hi1, r5_1))(+m2 => s3_2 => s2_2 => hi2 => hp2 => turn =>
    (1n+k, (m2,
      (hk,
       (Kq.trans(m2, m1, m, s3_2, s3_1),
        (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
         (hi2,
          (hp2,
           %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) :
             Sp.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, io);
           going.q(ru, fl, Sure.Steps(ru, k, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m1, pc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, Own.tells(fl, n, top, two, s1, vs1, cs, bank, m1, most, dry, hi1), hup, turn)))))))))

def wake.turn.q(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s1, vs1, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  -P: Mm.Buffers -> Data,
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnContQ(ru, fl, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, P,
       StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
     StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
  StepP(ru, 2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P):
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s1, vs1, cs, bank, m, hi), hsp, htop)
  wake.turn.go.q(ru, fl, n, top, two, s1, vs1, s2, vs2, cs, bank, c, m, pc, acc, pc2, io, most, dry, hgs, hvs, hsp, hi, P,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Sp.inv.calm(n, top, two, s1, vs1, cs, bank, m, hi), r5, nz, hat), f)

def step.lt(+ru: Qr.Rule, +neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: U32, +b: U32, +off: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  -P: Mm.Buffers -> Data,
  hp: P(m),
  fp: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> P(m) -> P(m1),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  +e0: U32,
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), e0, off, a, 0, b, 0)) ->
  StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most, P):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(ru, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, P, +m1 => +ws1 => +lw => +hi1 => cont =>
      cont(m1)(Kq.refl(m1))(({==}, {==}))(hi1)(fp(m1)(ws1)(lw)(hp))(
        Qo.less(ru, neg, U32.is_lt(a, b), a, 0, b, 0, m1, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off,
          fins(m1)(ws1)(lw)(hi1), Ts.lt(a, 0, b, 0, m1, neg, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))

def step.lt.q(+ru: Qr.Rule, +fl: Bool, +neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: U32, +b: U32, +off: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  -P: Mm.Buffers -> Data,
  hp: P(m),
  fp: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> P(m) -> P(m1),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  +e0: U32,
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> InsQ(ru, two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), e0, off, a, 0, b, 0)) ->
  StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most, P):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn.q(ru, fl, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, Ts.Next(neg, U32.is_lt(a, b), pc, off), io, most, dry,
    hgs, hvs, hsp, htop, hi5, hat, P, +m1 => +ws1 => +lw => +hi1 => cont =>
      cont(m1)(Kq.refl(m1))(({==}, {==}))(hi1)(fp(m1)(ws1)(lw)(hp))(
        lt.turn.q(ru, fl, neg, a, b, off, e0, m1, two, pc, fp0, alt0, U32.from_nat(sp), acc, fins(m1)(ws1)(lw)(hi1))))

def step.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +off: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 61, 0, off, x1, x2, y1, y2)) ->
  StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, off), acc, io, most, m2 => Own.SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(ru, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, off), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => Own.SameSizes(m, m2), +m1 => +ws1 => +lw => hi1 => cont =>
      cont(m1)(Kq.refl(m1))(({==}, {==}))(hi1)(Own.same_sizes.low(ws1, m, m1, lw))(
        Qr.none(ru, 61, two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1, False{}, U32.add(pc, off), fp0, alt0, U32.from_nat(sp), acc, off, x1, x2, fp0, m1,
          fins(m1)(ws1)(lw), Ch.go(two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1), ({==}, {==}), ({==}, {==}))))

def step.val.scratch.put(+ru: Qr.Rule, +op: U32, +oo: Qr.Calm(op), +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +e0: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), op, e0, U32.from_nat(t), x1, x2, y1, y2),
  val: V.Value(op, x1, x2, y1, y2, m1, rl, rh),
  op_bounds: S.Plain(op),
  can: W.Can.two(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(ru, n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Put(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh, m2), R)) -> R:
  (_, (_, (+ht, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(t, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(t)), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(t)), St.At(slot), Sp.place.comm(fp, t)) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Kq.local(n, top, two, s, vs, cs, bank, t, m1, rl, rh, m2, hp, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht))(Bf.same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, t, rl, rh, m1, m2, bounds, hp, hi5))(hp)(
    Qr.one(ru, op, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, e0, U32.from_nat(t), x1, x2, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(t), rl, rh, U32.from_nat(fp), m1, m2,
      ins, val(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(e0)(U32.from_nat(t)), op_bounds, hp2,
      Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, t, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht), oo))

def step.sub.put(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +x: U32, +y: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: InsQ(ru, two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(t), x, 0, y, 0),
  can: W.Can.two(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(x, y), 0),
  -R: Data,
  cont: TurnContQ(ru, fl, n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4),
    m2 => W.Put(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(x, y), 0, m2), R)) -> R:
  (_, (_, (+ht, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(t, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(t)), U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(t)), St.At(slot), Sp.place.comm(fp, t)) : {T.Puts(m1, 0, _, U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Kq.local(n, top, two, s, vs, cs, bank, t, m1, U32.sub(x, y), 0, m2, hp, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht))(Bf.same2.put(m1, 0, St.At(slot), U32.sub(x, y), 0, m2, hp, {==}))(
    Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, t, U32.sub(x, y), 0, m1, m2, bounds, hp, hi5))(hp)(
    sub.turn.q(ru, fl, U32.from_nat(t), x, y, m1, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, m2, ins, hp2,
      Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, t, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht)))

def step.move.snoc.put(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hfit: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  rw: Re.Is(n, w, rl, rh),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), rl, rh, y1, y2),
  can: W.Can.two(m1, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(ru, n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Put(m1, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh, m2), R)) -> R:
  (+hgs, (+hvs, +hsp)) = bounds
  (+hi1, r5_1) = hi5
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(Nv.Wds.length(vs), fp)
  +hge6 = Li.le([Nv.Wds.length(vs), fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(Nv.Wds.length(vs))), St.At(slot), Sp.place.comm(fp, Nv.Wds.length(vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Kq.local(n, top, two, s, vs, cs, bank, Nv.Wds.length(vs), m1, rl, rh, m2, hp, hi1, hsp, hvs))(Bf.same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    (Sp.inv.put.snoc(n, top, two, s, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
     Sp.r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)))(hp)(
    Qr.one(ru, 6, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), rl, rh, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(Nv.Wds.length(vs)), rl, rh, U32.from_nat(fp), m1, m2,
      ins, V.move(rl, rh, y1, y2, m1)(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(0)(U32.from_nat(Nv.Wds.length(vs))), ({==}, {==}), hp2, Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, Nv.Wds.length(vs), hi1, hsp, hvs), ({==}, {==})))

def step.move.snoc.none(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), 4294967295, 4294967295, y1, y2)) ->
  StepP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => Own.SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(ru, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => Own.SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +slot = Nat.add(Nv.Wds.length(vs), fp)
      +hlt_end = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      step.move.snoc.put(ru, n, top, two, s, vs, cs, bank, Nt.Wd.none{}, 4294967295, 4294967295, y1, y2, m1, pc, acc, (hgs, (hvs, hsp)), hfit,
        Own.none.is(n), hi1, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, 4294967295, 4294967295, hr1, hlt_end),
        StepP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => Own.SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(Own.same_sizes.trans(m, m1, m2, Own.same_sizes.low(ws1, m, m1, lw), Own.same_sizes.put(m1, slot, 4294967295, 4294967295, m2, hp)))(turn)))

def step.set.p.gen.put(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +y1: U32, +y2: U32, +m1: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +pc: U32, +acc: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hle_pq: Li.Le(p2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hsz: {W.Size(m1, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.p(fl), U32.from_nat(p2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(Own.Gb.pn(fl)), U32.from_nat(p2), 0),
  -R: Data,
  cont: TurnCont(ru, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc, m2 => Own.SameSizes(m1, m2), R)) -> R:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  cont(m2)(Kq.first(two, m1, Own.Gb.pn(fl), U32.from_nat(p2), 0, m2, hp, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5)), count.p(fl)))(Bf.same2.put(m1, 0, St.At(Own.Gb.pn(fl)), U32.from_nat(p2), 0, m2, hp, {==}))(
    Own.gb.inv.put_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, m1, m2, hex, hp, hle_pq, hlt_q, hsz, hq, hw, hgs, hvs, hsp, hi5))(Own.same_sizes.put(m1, Own.Gb.pn(fl), U32.from_nat(p2), 0, m2, hp))(
    Qr.none(ru, 58, two, pc, fp, alt, U32.from_nat(sp), acc, 0, Own.Gb.p(fl), U32.from_nat(p2), 0, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, Own.Gb.p(fl), U32.from_nat(p2), 0, fp, m2,
      ins, Own.gb.ch.set(fl, two, pc, fp, alt, U32.from_nat(sp), acc, U32.from_nat(p2), 0, y1, y2, m1, m2, hp, Own.gb.p.puts(two, fl)), ({==}, {==}), ({==}, {==})))

def step.set.p.gen(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  +hle_pq: Li.Le(p2, q),
  +hcnt_q: K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m)),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.p(fl), U32.from_nat(p2), 0, y1, y2)) ->
  StepP(ru, 2n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => Own.SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hlt_q, (+hsz, hq)) = hcnt_q
  wake.turn(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => Own.SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
      +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Own.Gb.buf(fl)), W.Size(m, Own.Gb.buf(fl)), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws1, m, m1, Own.Gb.buf(fl), lw), hsz)
      +hq1 = Own.holds.low.ctl(ws1, m, m1, Own.Gb.qn(fl), U32.from_nat(q), 0, lw, Own.gb.q.ge6(fl), Own.gb.q.fits(fl), hq)
      step.set.p.gen.put(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, y1, y2, m1, hw, pc, acc, hex, hle_pq, hlt_q, hsz1, hq1, (hgs, (hvs, hsp)), hi1, fins(m1)(ws1)(lw),
        Fr.room.can(m1, top, Own.Gb.pn(fl), U32.from_nat(p2), 0, hr1, Own.gb.p.end(fl, top)),
        StepP(ru, 2n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => Own.SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hss => turn => cont(m2)(s3)(s2)(hi2)(Own.same_sizes.trans(m, m1, m2, Own.same_sizes.low(ws1, m, m1, lw), hss))(turn)))

def GrowConcrete(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
      Sigma<&2, &2, Mm.Buffers, m_e => Sigma<&2, &2, List<&2, Lo.Low>, ws_post =>
        K.P2(L.Le(k, 3n),
          K.P2(Lo.Lows(ws, m, m5),
            K.P2({Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
              K.P2(Lo.Lows(ws_post, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), m_e),
                Own.AgedEnd(Sure.Steps(ru, k, c, most), Md.Gives(most), m_e, Sl0.Count(b), U32.add(pc, 4), fp, alt, sp, two, acc, q2, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>>>>>>

def serve.grow.con.fin(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, +c0: Md.Cfg, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +io: Sp.Streams, +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5),
  hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  w4: {Me.Write(Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), 0, 4, q2) == Some{m6} : Maybe<&2, Mm.Buffers>},
  ec: {Sure.Steps(ru, k, c, most) == Sl0.Stale(Md.Gives(most), b, c0) : Md.Cfg},
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, q2), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(c0, m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>) ->
  GrowConcrete(ru, c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
  (+m_fin, (+ws2, (l2, (hcalm_f, (r4c_f, (r5_f, hat_f)))))) = hnext
  +m_res = Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs)
  +l_post = Lo.join([Lo.Low{4, q2}], ws2, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l2)
  (k, (m5, (ws, (tws, (tcs, (m_fin, (List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws2),
    (hk, (l, (hat, (l_post,
      Own.aged.end(Md.Gives(most), Sure.Steps(ru, k, c, most), c0, m_fin, b, U32.add(pc, 4), fp, alt, sp, two, acc, q2, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), ec, hcalm_f, r4c_f, r5_f, hat_f))))))))))))

def serve.grow.con.split(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +ts: List<&2, Sv.Spirv.Round>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(sz1, 16384), n, Md.Cap(most)) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Sure.Steps(ru, k, c, most) == Sl0.Stale(Md.Gives(most), b, Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most)) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  buf5: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  GrowConcrete(ru, c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
  (k6, (k7, (k8, (k9, k10)))) = hkept
  (+tws, (+tcs, +hat)) = buf5
  +sz2 = U32.mul(q2, 16384)
  +m_res = Hs.Resize(m5, b, sz2, tws, tcs)
  +g_res = Lo.big.move(m5, m_res, g5, Hs.resize.size.other(m5, b, 0, sz2, tws, tcs, hb0))
  +one_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 1), Me.Read(m5, 0, 1), Some{0}, Hs.resize.read.other(m5, b, 0, 1, sz2, tws, tcs, hb0), one5)
  +r5_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 5), Me.Read(m5, 0, 5), Some{0}, Hs.resize.read.other(m5, b, 0, 5, sz2, tws, tcs, hb0), r5_5)
  +r4_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 3, 4), Me.Read(m5, 3, 4), Some{two}, Hs.resize.read.other(m5, b, 3, 4, sz2, tws, tcs, hb3), r4_5)
  +hkept_res : Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc) =
    (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 6), Me.Read(m5, 0, 6), Some{U32.add(pc, 4)}, Hs.resize.read.other(m5, b, 0, 6, sz2, tws, tcs, hb0), k6),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 7), Me.Read(m5, 0, 7), Some{fp}, Hs.resize.read.other(m5, b, 0, 7, sz2, tws, tcs, hb0), k7),
      (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 8), Me.Read(m5, 0, 8), Some{alt}, Hs.resize.read.other(m5, b, 0, 8, sz2, tws, tcs, hb0), k8),
       (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 9), Me.Read(m5, 0, 9), Some{sp}, Hs.resize.read.other(m5, b, 0, 9, sz2, tws, tcs, hb0), k9),
        Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 10), Me.Read(m5, 0, 10), Some{acc}, Hs.resize.read.other(m5, b, 0, 10, sz2, tws, tcs, hb0), k10)))))
  +m6 = Sv.Spirv.with_control(m_res, 4, q2)
  +w4 = Lo.wrote(m_res, 4, q2, g_res, {==})
  +g6 = Lo.big.move(m_res, m6, g_res, W.size(m_res, 0, 4, q2, m6, 0, w4))
  +one6 = Ov.stays(m_res, 4, q2, m6, 1, 0, w4, {==}, one_res)
  +r4c6 = W.there(m_res, 0, 4, q2, m6, w4)
  +r5_6 = Ov.stays(m_res, 4, q2, m6, 5, 0, w4, {==}, r5_res)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m_res, 3, 4), Some{two}, W.other(m_res, 0, 4, q2, m6, 3, 4, w4, {==}), r4_res)
  +hkept6 = Hs.kept.stay4(m_res, q2, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept_res)
  +egrow : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), Md.Cap(most)) == Some{m6} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, q2, Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(sz1, 16384), n, Md.Cap(most)), eq2) :
      {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), Md.Cap(most)) == Some{Sv.Spirv.with_control(Hs.Resize(m5, b, U32.mul(_, 16384), tws, tcs), 4, _)} : Maybe<&2, Mm.Buffers>};
     Hs.grow.step.ok(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), Md.Cap(most), sz1, tws, tcs, hb, hat))
  +ec2 : {Sure.Steps(ru, k, c, most) == Sl0.Stale(Md.Gives(most), b, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(ru, k, c, most), Sl0.Stale(Md.Gives(most), b, Md.Pages(m5, b, n, Sp.Rest(ts, io), most)),
      Sl0.Stale(Md.Gives(most), b, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Sl0.Stale(Md.Gives(most), b, Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})),
        Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6},
        Equal.trans(Maybe<&2, Mm.Buffers>, Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), Md.Cap(most)), Some{m6}, Md.granted.cap(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most, hm), egrow)))
  serve.grow.con.fin(ru, c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, b, sz1, q2, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), tws, tcs, io, most, hk, l, hat, w4, ec2,
    Hs.next.at4(Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), U32.add(pc, 4), fp, alt, sp, two, acc, q2, {==}, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def serve.grow.con(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +hsz: {W.Size(m, b) == Some{sz1} : Maybe<&2, U32>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(sz1, 16384), n, Md.Cap(most)) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: Hsq.HostServed(ru, c, m, pc, fp, alt, sp, two, acc, 4, b, n, io, most)) ->
  GrowConcrete(ru, c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
  (+k, (+m5, (+ws, (+ts, ((hk, _), (ec, (+l, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +hsz5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, b), W.Size(m, b), Some{sz1}, Lo.size(ws, m, m5, b, l), hsz)
  serve.grow.con.split(ru, c, m, m5, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, io, most, hm,
    hb, hb0, hb3, eq2, nz, hk, ec, l, g5, one5, r5_5, r4_5, hkept, Hs.buf.split(Mm.Buffers.at(m5, b), sz1, hsz5))

# Behind a question for pages of the memory the word 38 says how many the arrays have, and behind one for the arrays the word 34 is not written (Counts of ../../Machine/proofs/host/rule.bend)
def arrays.small(w: Bool, +m: Mm.Buffers, +p: Nat, h: St.Counts(w, m, 2, Nms.n18(), p)) -> {U32.is_lt(Sv.Spirv.control(m, 38), 65536) == True{} : Bool}:
  match w h:
    case True{} Tuple{+q, Tuple{_, Tuple{+lq, Tuple{_, Tuple{_, Tuple{r38, _}}}}}}:
      %Equal.sym(U32, Sv.Spirv.control(m, 38), U32.from_nat(q), Lo.control(m, 38, U32.from_nat(q), r38)) : {U32.is_lt(_, 65536) == True{} : Bool}
      Own.page.small(q, lq)
    case False{} Tuple{+q, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{r38, _}}}}}}:
      %Equal.sym(U32, Sv.Spirv.control(m, 38), 0, Lo.control(m, 38, 0, r38)) : {U32.is_lt(_, 65536) == True{} : Bool}
      {==}

def mid.small(+n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, h: Own.Gb.Mid(False{}, n, top, ws, gs, pg, vs, cs, bank, m)) -> {U32.is_lt(Sv.Spirv.control(m, 38), 65536) == True{} : Bool}:
  (_, (_, (_, ((_, c), _)))) = h
  arrays.small(Re.Nums.has_host(n), m, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), c)

def put.tells(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +zo: Ck.Rule, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +v: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers,
  hp: W.Put(m1, 0, St.At(Own.Gb.qn(fl)), v, 0, m2), mid: Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m1), ins: Mt.Ins.answer(two, zo, m1, pc, fp, 58, 0, Own.Gb.q(fl), v, 0, y1, y2)) -> Qr.Tells(two, pc, fp, alt, sp, acc, m1):
  match fl hp mid ins:
    case False{} _ mid0 _:
      Qr.tells.word(two, pc, fp, alt, sp, acc, m1, mid.small(n, top, ws, gs, pg, vs, cs, bank, m1, mid0))
    case True{} hp0 _ ins0:
      Qr.tells.counted(two, pc, fp, alt, sp, acc, m1, False{}, U32.add(pc, 4), fp, alt, sp, acc, m2, An2.does_none(58, two, pc, fp, alt, sp, acc, 0, 19, v, 0, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, sp, acc, 19, v, 0, fp, m2,
        Qr.ins.counted(two, m1, pc, fp, 58, 0, 19, v, 0, y1, y2, Qr.answer.plain(two, zo, m1, pc, fp, 58, 0, 19, v, 0, y1, y2, ins0)), An2.changes_set(two, pc, fp, alt, sp, acc, 0, 19, v, 0, y1, y2, m1, m2, hp0, {==}), ({==}, {==})))

def step.host.grow.gen.put(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +k1: Nat, +k2: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 1n),
  +s3_01: Kq.Same3(m, m1), +s2_01: Bf.SameBuf2(m, m1),
  +eszo_01: {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>},
  +hsz1: {W.Size(m1, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
  +hr: Own.Ready(Re.Nums.has_host(n), m1, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hcalm1: Aw.Calm(m1, two),
  +mid1: Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hup: Aw.First(Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), m1, left, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}),
  +ins: Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
            {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +pc2 = U32.add(U32.add(pc, 4), 4)
  +at2 = Qr.going.first(ru, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), left, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc, m2, b, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), most, hup,
    ((Qr.fine.answer(ru, 58, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2, m1, ins, ({==}, {==})), put.tells(fl, n, top, two, ws, gs, pg, vs, cs, bank, Qr.Rule.zo(ru), U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(q2), y1, y2, m1, m2, hp, mid1, ins)), An.does_none(58, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2, m1, False{}, pc2, fp, alt, U32.from_nat(sp), acc, Own.Gb.q(fl), U32.from_nat(q2), 0, fp, m2,
      Qr.answer.plain(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), fp, 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2, ins), Own.gb.ch.setq(fl, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(q2), 0, y1, y2, m1, m2, hp, Own.gb.q.puts(two, fl)), ({==}, {==}))))
  +res = Own.gb.mid.setq(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, m1, m2, hp, hsz1, hr, hgs, hvs, ht_hi, hsp, hcalm1, mid1, r5_1, hlt1)
  +hi2 = K.p2.fst(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), res)
  +hpost2 = K.p2.snd(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), res)
  +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Own.Gb.obuf(fl)), W.Size(m1, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), W.puts.size(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0, m2, Own.Gb.obuf(fl), hp), eszo_01)
  +ktot = Nat.add(k1, 1n+k2)
  +ecfg : {Sure.Steps(ru, ktot, c, most) == Sure.Step(ru, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, 1n+k2), c, most), Sure.Steps(ru, 1n+k2, Sure.Steps(ru, k1, c, most), most), Sure.Step(ru, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), most),
      Hsq.steps.add(ru, k1, 1n+k2, c, most), Spq.steps.succ(ru, k2, Sure.Steps(ru, k1, c, most), most))
  (ktot, (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{5n}, (hk1, (hk2, Unit{})), {==}),
     (Kq.trans(m2, m1, m, Kq.first(two, m1, Own.Gb.qn(fl), U32.from_nat(q2), 0, m2, hp, K.p2.snd(Ov.Reads(m1, 0, 1, 0), Ov.Reads(m1, 3, 4, two), K.p2.snd(Ov.Reads(m1, 0, 0, 0), K.P2(Ov.Reads(m1, 0, 1, 0), Ov.Reads(m1, 3, 4, two)), K.p2.snd(Lo.Big(m1), K.P2(Ov.Reads(m1, 0, 0, 0), K.P2(Ov.Reads(m1, 0, 1, 0), Ov.Reads(m1, 3, 4, two))), hcalm1))), count.q(fl)), s3_01),
      (Bf.same2.trans(m, m1, m2, s2_01, Bf.same2.put(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0, m2, hp, {==})),
       (hi2, ((hpost2, eszo_02),
         %Equal.sym(Md.Cfg, Sure.Steps(ru, ktot, c, most), Sure.Step(ru, Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), most), ecfg) :
           Aw.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io));
         at2)))))))

def step.host.grow.gen.woke(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +s3_f: Kq.Same3(m, m_fin), +s2_f: Bf.SameBuf2(m, m_fin),
  +eszo_f: {W.Size(m_fin, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>},
  +hsz_f: {W.Size(m_fin, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
  +hr: Own.Ready(Re.Nums.has_host(n), m_fin, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +mid_f: Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m_fin),
  hlt_f: W.Holds(m_fin, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  woke: Hsq.Begun45(ru, Sure.Steps(ru, k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, U32.from_nat(q2), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
            {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k2, (+m1, (+ws2, (+left, (+b, (+ts, (+hk2, (+lw2, (calm1, (r4c_1, (+r5_1, hup))))))))))) = woke
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hroom_f = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m_fin, mid_f)
  +s3_01 = Kq.trans(m1, m_fin, m, Kq.low(ws2, m_fin, m1, lw2), s3_f)
  +s2_01 = Bf.same2.trans(m, m_fin, m1, s2_f, Bf.same2.low(ws2, m_fin, m1, lw2))
  +eszo_01 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Own.Gb.obuf(fl)), W.Size(m_fin, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Lo.size(ws2, m_fin, m1, Own.Gb.obuf(fl), lw2), eszo_f)
  +hst_fit = Fr.room.fits(m_fin, top, st, hroom_f, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Own.Gb.buf(fl)), W.Size(m_fin, Own.Gb.buf(fl)), Some{z}, Lo.size(ws2, m_fin, m1, Own.Gb.buf(fl), lw2), hsz_f)
  +hr1 = Own.ready.low(Re.Nums.has_host(n), ws2, m_fin, m1, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), q2, lw2, Own.gb.p.ge6(fl), Own.gb.p.fits(fl), hr)
  +mid1 = Own.gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws2, m_fin, m1, lw2, (hgs, (hvs, hsp)), mid_f)
  +hroom1 = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m1, mid1)
  +hlt1 = Own.holds.low.ctl(ws2, m_fin, m1, st, lv, 0, lw2, hge6_st, hst_fit, hlt_f)
  step.host.grow.gen.put(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, y1, y2, c, m, m1, pc, acc, k1, k2, left, b, ts, io, most,
    hk1, hk2, s3_01, s2_01, eszo_01, hsz1, hr1, hgs, hvs, ht_hi, hsp, calm1, mid1, r5_1, hlt1, hup,
    fins_q(m1)(s3_01)(r4c_1)(r5_1), Fr.room.can(m1, top, Own.Gb.qn(fl), U32.from_nat(q2), 0, hroom1, Own.gb.q.end(fl, top)))

def step.host.grow.gen.aged(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat, +io: Sp.Streams, +most: U32,
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hk1: L.Le(k1, 3n), +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  calm_f: Aw.Calm(m_fin, two), r4c_f: Ov.Reads(m_fin, 0, 4, U32.from_nat(q2)), r5_f: Ov.Reads(m_fin, 0, 5, 0),
  hat_f: Aw.Begun(Sure.Steps(ru, k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)),
  all: Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, U32.mul(U32.from_nat(q2), 16384), m, m_fin)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
            {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+s3k, (+s3c, (+s2_f, (+eszo_f, (+hsz_f, (hp_f, (+mid_f, hlt_f))))))) = all
  +s3_f : Kq.Same3(m, m_fin) = (s3c, s3k)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +hr_f = Own.ready.own(Re.Nums.has_host(n), hw, m_fin, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), q2, K.le.trans(Own.Gb.pg(fl, ws, pg), q, q2, hle_pq, hle_qq2), hlt_q2, hsz_f, hp_f)
  step.host.grow.gen.woke(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, sz2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most,
    hk1, s3_f, s2_f, eszo_f, hsz_f, hr_f, hgs, hvs, ht_hi, hsp, mid_f, hlt_f, fins_q,
    Hsq.begun45(ru, Sure.Steps(ru, k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(q2), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, calm_f, r4c_f, r5_f, hat_f))

def step.host.grow.gen.of(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hsz_le: {U32.is_le(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hp0: W.Holds(m, 0, St.At(Own.Gb.pn(fl)), U32.from_nat(Own.Gb.pg(fl, ws, pg)), 0),
  +mid: Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  gc: GrowConcrete(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Own.Gb.buf(fl), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), io, most)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
            {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k1, (+m5, (+ws1, (+tws, (+tcs, (+m_e, (+ws_p, (+hk1, (+l1, (+hat5, (+l_p, (+m_fin, (aged, (calm_f, (r4c_f, (r5_f, hat_f)))))))))))))))) = gc
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +sz1 = U32.mul(U32.from_nat(q), 16384)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +m_res = Hs.Resize(m5, Own.Gb.buf(fl), sz2, tws, tcs)
  +hroom = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  # Across l1: m -> m5
  +s3_5 = Kq.low(ws1, m, m5, l1)
  +s2_5 = Bf.same2.low(ws1, m, m5, l1)
  +eszo_5 = Lo.size(ws1, m, m5, Own.Gb.obuf(fl), l1)
  +hp5 = Own.holds.low.ctl(ws1, m, m5, Own.Gb.pn(fl), U32.from_nat(Own.Gb.pg(fl, ws, pg)), 0, l1, Own.gb.p.ge6(fl), Own.gb.p.fits(fl), hp0)
  +mid5 = Own.gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws1, m, m5, l1, (hgs, (hvs, hsp)), mid)
  +hlt5 = Own.holds.low.ctl(ws1, m, m5, st, lv, 0, l1, hge6_st, hst_fit, hlt)
  # Across Resize(m5, Own.Gb.buf(fl), sz2, tws, tcs): m5 -> m_res
  +s3_r = Kq.trans(m_res, m5, m, Kq.resize(m5, Own.Gb.buf(fl), sz2, tws, tcs, Own.gb.buf.ne3(fl), Own.gb.buf.ne0(fl)), s3_5)
  +s2_r = Bf.same2.trans(m, m5, m_res, s2_5, Own.gb.same2.resize(fl, m5, sz1, sz2, tws, tcs, hat5))
  +eszo_r = Equal.trans(Maybe<&2, U32>, W.Size(m_res, Own.Gb.obuf(fl)), W.Size(m5, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Hs.resize.size.other(m5, Own.Gb.buf(fl), Own.Gb.obuf(fl), sz2, tws, tcs, Own.gb.buf.ne_ob(fl)), eszo_5)
  +hsz_r = Hs.resize.size.same(m5, Own.Gb.buf(fl), sz2, tws, tcs)
  +hp_r = Own.holds.resize.other(m5, Own.Gb.buf(fl), 0, St.At(Own.Gb.pn(fl)), U32.from_nat(Own.Gb.pg(fl, ws, pg)), 0, sz2, tws, tcs, Own.gb.buf.ne0(fl), hp5)
  +mid_r = Own.gb.mid.resize(fl, n, top, ws, gs, pg, vs, cs, bank, m5, sz1, sz2, tws, tcs, hat5, hsz_le, mid5)
  +hlt_r = Own.holds.resize.other(m5, Own.Gb.buf(fl), 0, St.At(st), lv, 0, sz2, tws, tcs, Own.gb.buf.ne0(fl), hlt5)
  # Across l_p: m_res -> m_e
  +s3_e = Kq.trans(m_e, m_res, m, Kq.low(ws_p, m_res, m_e, l_p), s3_r)
  +s2_e = Bf.same2.trans(m, m_res, m_e, s2_r, Bf.same2.low(ws_p, m_res, m_e, l_p))
  +eszo_e = Equal.trans(Maybe<&2, U32>, W.Size(m_e, Own.Gb.obuf(fl)), W.Size(m_res, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Lo.size(ws_p, m_res, m_e, Own.Gb.obuf(fl), l_p), eszo_r)
  +hsz_e = Equal.trans(Maybe<&2, U32>, W.Size(m_e, Own.Gb.buf(fl)), W.Size(m_res, Own.Gb.buf(fl)), Some{sz2}, Lo.size(ws_p, m_res, m_e, Own.Gb.buf(fl), l_p), hsz_r)
  +hp_e = Own.holds.low.ctl(ws_p, m_res, m_e, Own.Gb.pn(fl), U32.from_nat(Own.Gb.pg(fl, ws, pg)), 0, l_p, Own.gb.p.ge6(fl), Own.gb.p.fits(fl), hp_r)
  +mid_e = Own.gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws_p, m_res, m_e, l_p, (hgs, (hvs, hsp)), mid_r)
  +hroom_e = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m_e, mid_e)
  +hlt_e = Own.holds.low.ctl(ws_p, m_res, m_e, st, lv, 0, l_p, hge6_st, hst_fit, hlt_r)
  # the word that counts the pages: m_e -> m_fin
  +aged2 = {(%Own.count.qn(fl) : Own.Aged(Md.Gives(most), m_e, _, m_fin); aged) : Own.Aged(Md.Gives(most), m_e, St.At(Own.Gb.qn(fl)), m_fin)}
  +all : Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, sz2, m, m_fin) = (keep.of(m, m_fin, Kq.trans(m_fin, m_e, m, aged.keep(Md.Gives(most), fl, U32.from_nat(Nat.double(top)), m_e, m_fin, K.p2.snd(Fr.Space(m_e, 0, Fr.Frame.end(top)), Ov.Reads(m_e, 3, 4, U32.from_nat(Nat.double(top))), hroom_e), aged2), s3_e)), Own.aged.over(Md.Gives(most), fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, sz2, m, m_e, m_fin, hgs, hvs, hsp, hst_fit,
    aged2, (Kq.code(m, m_e, s3_e), (s2_e, (eszo_e, (hsz_e, (hp_e, (mid_e, hlt_e))))))))
  step.host.grow.gen.aged(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most, hle_pq, hle_qq2, hlt_q2, hw, hk1, hgs, hvs, ht_hi, hsp, fins_q, calm_f, r4c_f, r5_f, hat_f, all)

def step.host.grow.gen(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +need: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Own.Dry(fl, n, most),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(need), Md.Cap(most)) : U32},
  +hsz: {W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(Own.Gb.pn(fl)), U32.from_nat(Own.Gb.pg(fl, ws, pg)), 0),
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Own.Gb.buf(fl), 0, U32.from_nat(need), 0),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, y1, y2)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
            {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp_i5 = Own.gb.inv5.split(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)
  +hcalm = K.p2.fst(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +sp_r5m = K.p2.snd(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +r5 = K.p2.fst(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +mid = K.p2.snd(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +hroom = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hroom, hsp, htop)
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +fq2 = Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2))
  +ediv = Own.div.mul.page(q, fq)
  +eq2_sz : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(need), Md.Cap(most)) : U32} =
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), ediv) : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, U32.from_nat(need), Md.Cap(most)) : U32}; eq2)
  step.host.grow.gen.of(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hle_pq, hle_qq2, hlt_q2, Own.mul16384.le(q, q2, hle_qq2, fq2), hw, hgs, hvs, ht_hi, hsp, hp0, mid, hlt, fins_q,
    serve.grow.con(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Own.Gb.buf(fl), U32.from_nat(need), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), Sp.Streams{gs_h, xs, qs}, most, hm,
      Own.gb.buf.lt3(fl), Own.gb.buf.ne0(fl), Own.gb.buf.ne3(fl), hsz, eq2_sz, nz,
      Hsq.host.serve(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, Own.Gb.buf(fl), 0, U32.from_nat(need), 0, gs_h, xs, qs, most, hcalm, r5, nz, hat, Own.dry.quiet(fl, n, most, dry), fins_h, Qr.asked.pages(U32.from_nat(fp), Own.Gb.buf(fl), nz, Qo.buf.asks(fl)))))

def RefVal(+ru: Qr.Rule, +two: U32, +x: Cd.Ref, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc_i: U32, +at_i: U32, +m1: Mm.Buffers) -> Data:
  +mx = Cd.Ref.mode(x, at_i)
  Sigma<&2, &2, O.Mode, px =>
    K.P2({De.Mode.m(mx) == O.Mode.number(px) : U32},
      K.P2({N.fits(Nms.n20(), U32.to_nat(De.Mode.e(mx))) == True{} : Bool},
        Qo.Arg(two, px, Qr.Rule.zo(ru), De.Mode.a(mx), De.Mode.e(mx), pc_i, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), m1, U32.from_nat(xv), 0)))>

def XArg0(+ru: Qr.Rule, +x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Re.Pool(n, x, [Cd.Word32.k{65536}, Cd.Word32.k{0}]), n, Nil{}), m1, kc) ->
  Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
  Own.SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) ->
  RefVal(ru, two, x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)

def XArg1(+ru: Qr.Rule, +x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  +pc1 = Own.pc.step(1n, pc)
  +kc1 = Own.Kc1(x, pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Re.Pool(n, x, Nil{}), n, Nil{}), m1, kc1) ->
  Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
  Own.SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) ->
  RefVal(ru, two, x, xv, top, cs, bank, pc1, at1, m1)

def step.pc(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc_a: U32, +pc_b: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  epc: {pc_a == pc_b : U32},
  st: StepP(ru, bound, n, top, two, s2, vs2, cs, bank, c, m, pc_a, acc2, io, most, P)) ->
  StepP(ru, bound, n, top, two, s2, vs2, cs, bank, c, m, pc_b, acc2, io, most, P):
  %epc : StepP(ru, bound, n, top, two, s2, vs2, cs, bank, c, m, _, acc2, io, most, P)
  st

def step.state(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +sa: Nt.State, +sb: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  es: {sa == sb : Nt.State},
  st: StepP(ru, bound, n, top, two, sa, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(ru, bound, n, top, two, sb, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  %es : StepP(ru, bound, n, top, two, _, vs2, cs, bank, c, m, pc2, acc2, io, most, P)
  st

def step.weaken(+ru: Qr.Rule, +b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  hle: Li.Le(b1, b2),
  st: StepP(ru, b1, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(ru, b2, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+k, (m2, (hk, rest))) = st
  (k, (m2, (K.le.trans(k, b1, b2, hk, hle), rest)))

def step.mapP(+ru: Qr.Rule, +bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  f: @+m2: Mm.Buffers -> P1(m2) -> P2(m2),
  st: StepP(ru, bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P1)) ->
  StepP(ru, bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (k, (+m2, (hk, (s3, (s2, (hi2, (hp1, hat2))))))) = st
  (k, (m2, (hk, (s3, (s2, (hi2, (f(m2)(hp1), hat2)))))))

def dec.ins0(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Own.GrowTail0(b, p, q, x, d, t, rc, rxs), n, m1, pc, kc),
  rx: RefVal(ru, two, x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
  match n hb rx:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}} Tuple{+px, Tuple{+hpm, Tuple{+hpe, hxa}}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +sx = Cd.Mode.size(mx)
      +a2 = U32.add(at, sx)
      +my = Cd.Ref.mode(Cd.Const(65536, 0), a2)
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +ev = De.Mode.e(mx)
      +ee : {U32.or(0, U32.or(ev, 0)) == ev : U32} =
        Equal.trans(U32, U32.or(0, U32.or(ev, 0)), U32.or(ev, 0), ev, H.u32.zero.or(U32.or(ev, 0)), H.u32.or.zero(ev))
      +hk_y = Own.mode.words.tail(x, at, [Cd.Word32.k{65536}, Cd.Word32.k{0}], Re.Nums{ps, ls, ms}, m1, kc, hk)
      +hy = Bl.const.arg(two, Cd.Word32.k{65536}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, a2, U32.or(0, U32.or(ev, 0)), pc, fp, U32.add(kc, sx),
        Bl.u32.sub.cancel.off(pc, kc, sx), hk_y)
      +hx2 : Qo.Arg(two, px, Qr.Rule.zo(ru), De.Mode.a(mx), U32.or(0, U32.or(ev, 0)), pc, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : Qo.Arg(two, px, Qr.Rule.zo(ru), De.Mode.a(mx), _, pc, fp, m1, U32.from_nat(xv), 0); hxa)
      +hfe : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(ev, 0)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; hpe)
      +ins = Deq.instr(ru, two, m1, pc, fp, Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(12n, rc), Own.inc.n(1n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, px, O.Mode.const{}, U32.from_nat(xv), 0, 65536, 0, hpm, {==}, hfe, hc, hx2, (hy, Unit{}))
      %ee : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, fp, 1, _, 44, U32.from_nat(xv), 0, 65536, 0)
      %Own.grow.far0(rc) : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, fp, 1, U32.or(0, U32.or(ev, 0)), _, U32.from_nat(xv), 0, 65536, 0)
      ins

def dec.ins1(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc1: U32, +kc1: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  hb1: Bl.Block(Own.GrowTail1(b, p, q, x, d, t, rc, rxs), n, m1, pc1, kc1),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  rx: RefVal(ru, two, x, xv, top, cs, bank, pc1, U32.add(U32.sub(kc1, pc1), 0), m1)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc1), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
  match n hb1 rx:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _} Tuple{+py, Tuple{+hym, Tuple{+hye, hya}}}:
      +at = U32.sub(kc1, pc1)
      +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
      +a2 = U32.add(at, 0)
      +my = Cd.Ref.mode(x, a2)
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +ev = De.Mode.e(my)
      +ee : {U32.or(0, U32.or(0, ev)) == ev : U32} =
        Equal.trans(U32, U32.or(0, U32.or(0, ev)), U32.or(0, ev), ev, H.u32.zero.or(U32.or(0, ev)), H.u32.zero.or(ev))
      +hx : O.Arg(O.Mode.reg{}, two, p, U32.or(0, U32.or(0, ev)), pc1, fp, m1, U32.from_nat(pv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : My.Yes(My.Loads.in(two, _)); okp), (%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : O.Two(m1, 0, _, U32.from_nat(pv), 0); hp))
      +hy2 : Qo.Arg(two, py, Qr.Rule.zo(ru), De.Mode.a(my), U32.or(0, U32.or(0, ev)), pc1, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : Qo.Arg(two, py, Qr.Rule.zo(ru), De.Mode.a(my), _, pc1, fp, m1, U32.from_nat(xv), 0); hya)
      +hfe : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(0, ev)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; hye)
      +ins = Deq.instr(ru, two, m1, pc1, fp, Ma.Op.add{}, mx, my, 0, Cd.Word32.k{U32.from_nat(t)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, py, U32.from_nat(pv), 0, U32.from_nat(xv), 0, {==}, hym, hfe, hc, (hx, Unit{}), hy2)
      %ee : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc1, fp, 7, _, U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0)
      ins

def dec.ins2(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc2: U32, +kc2: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb2: Bl.Block(Own.GrowTail2(b, p, q, d, t, rc, rxs), n, m1, pc2, kc2),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc2, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 36, lv, 0, 65536, 0):
  match n hb2:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +sp = Fr.Depth(cs)
      +fp = Fr.Fp(sp, top, bank)
      +at = U32.sub(kc2, pc2)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Const(65536, 0), U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, two, U32.from_nat(t), 0, pc2, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(My.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +hy = Bl.const.arg(two, Cd.Word32.k{65536}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, U32.add(at, 0), 0, pc2, U32.from_nat(fp), kc2,
        Equal.trans(U32, U32.add(pc2, U32.add(at, 0)), U32.add(kc2, 0), kc2, Bl.u32.sub.cancel.off(pc2, kc2, 0), H.u32.add.zero(kc2)), hk)
      +ins = Deq.instr(ru, two, m1, pc2, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(10n, rc), Own.inc.n(1n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.const{}, lv, 0, 65536, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))
      %Own.grow.far2(rc) : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc2, U32.from_nat(fp), 1, 0, _, lv, 0, 65536, 0)
      ins

def dec.ins3.arrays(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb3: Bl.Block(Own.GrowTail3(b, p, q, d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
  match n hb3:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc3, pc3)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : Aa.operand_Arg(two, O.Mode.reg{}, q, 0, pc3, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Ar.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq))
      +hy : Aa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc3, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Ar.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +ins = Deaq.decode_instr(ru, two, m1, pc3, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(9n, rc), Own.inc.n(4n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, U32.from_nat(qv), 0, lv, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))
      %Own.grow.far3(rc) : Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc3, U32.from_nat(fp), 1, 0, _, U32.from_nat(qv), 0, lv, 0)
      ins

def dec.ins3.pages(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb3: Bl.Block(Own.GrowTail3(b, p, q, d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
  match n hb3:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc3, pc3)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : Pa.operand_Arg(two, O.Mode.reg{}, q, 0, pc3, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Pg.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq))
      +hy : Pa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc3, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Pg.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +ins = Depq.decode_instr(ru, two, m1, pc3, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(9n, rc), Own.inc.n(4n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, U32.from_nat(qv), 0, lv, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))
      %Own.grow.far3(rc) : Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc3, U32.from_nat(fp), 1, 0, _, U32.from_nat(qv), 0, lv, 0)
      ins

def dec.ins3.q(+ru: Qr.Rule, +two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb3: Bl.Block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  InsQ(ru, two, fl, m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
  match fl hb3 hq hlt:
    case False{} hb30 hq0 hlt0:
      dec.ins3.pages(ru, two, n, top, cs, bank, Own.Gb.buf(False{}), Own.Gb.p(False{}), Own.Gb.q(False{}), Own.Gb.qn(False{}), qv, d, t, rc, rxs, lv, m1, pc3, kc3, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb30, hq0, hlt0)
    case True{} hb30 hq0 hlt0:
      dec.ins3.arrays(ru, two, n, top, cs, bank, Own.Gb.buf(True{}), Own.Gb.p(True{}), Own.Gb.q(True{}), Own.Gb.qn(True{}), qv, d, t, rc, rxs, lv, m1, pc3, kc3, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb30, hq0, hlt0)

def dec.ins4.arrays(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb4: Bl.Block(Own.GrowTail4(b, p, q, d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0)) ->
  Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
  match n hb4:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc4, pc4)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.reg{q}, U32.add(at, 0))
      +hx : Aa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc4, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Ar.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +hy : Aa.operand_Arg(two, O.Mode.reg{}, q, 0, pc4, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Ar.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq))
      Deaq.decode_instr(ru, two, m1, pc4, U32.from_nat(fp), Ma.Op.sub{}, mx, my, 0, Cd.Word32.k{U32.from_nat(1n+t)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.reg{}, lv, 0, U32.from_nat(qv), 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins4.pages(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb4: Bl.Block(Own.GrowTail4(b, p, q, d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0)) ->
  Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
  match n hb4:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc4, pc4)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.reg{q}, U32.add(at, 0))
      +hx : Pa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc4, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Pg.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +hy : Pa.operand_Arg(two, O.Mode.reg{}, q, 0, pc4, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Pg.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq))
      Depq.decode_instr(ru, two, m1, pc4, U32.from_nat(fp), Ma.Op.sub{}, mx, my, 0, Cd.Word32.k{U32.from_nat(1n+t)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.reg{}, lv, 0, U32.from_nat(qv), 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins4.q(+ru: Qr.Rule, +two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb4: Bl.Block(Own.GrowTail4(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(qv), 0)) ->
  InsQ(ru, two, fl, m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
  match fl hb4 hlt hq:
    case False{} hb40 hlt0 hq0:
      dec.ins4.pages(ru, two, n, top, cs, bank, Own.Gb.buf(False{}), Own.Gb.p(False{}), Own.Gb.q(False{}), Own.Gb.qn(False{}), qv, d, t, rc, rxs, lv, m1, pc4, kc4, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb40, hlt0, hq0)
    case True{} hb40 hlt0 hq0:
      dec.ins4.arrays(ru, two, n, top, cs, bank, Own.Gb.buf(True{}), Own.Gb.p(True{}), Own.Gb.q(True{}), Own.Gb.qn(True{}), qv, d, t, rc, rxs, lv, m1, pc4, kc4, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb40, hlt0, hq0)

def dec.ins5(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(Own.GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : O.Arg(O.Mode.local{}, two, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(My.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      Deq.instr(ru, two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins5.pages(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(Own.GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : Pa.operand_Arg(two, O.Mode.local{}, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(Pg.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      Depq.decode_instr(ru, two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins5.arrays(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(Own.GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : Aa.operand_Arg(two, O.Mode.local{}, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(Ar.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      Deaq.decode_instr(ru, two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins5.both(+ru: Qr.Rule, +two: U32, +n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +hb5: Bl.Block(Own.GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  +hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  K.P2(Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0)):
  (dec.ins5.pages(ru, two, n, top, cs, bank, b, p, q, d, t, rc, rxs, need_u, m1, pc5, kc5, Ms.pages.two(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), hb5, hlt1),
    dec.ins5.arrays(ru, two, n, top, cs, bank, b, p, q, d, t, rc, rxs, need_u, m1, pc5, kc5, Ms.arrays.two(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), hb5, hlt1))

def dec.ins6(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +q2_u: U32, +m1: Mm.Buffers, +pc6: U32, +kc6: U32,
  hb6: Bl.Block(Own.GrowTail6(p, q, d, t, rc, rxs), n, m1, pc6, kc6),
  r4: Ov.Reads(m1, 0, 4, q2_u), r5: Ov.Reads(m1, 0, 5, 0)) ->
  Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, pc6, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, q, q2_u, 0, De.Pack(58, 3, 1, 0), 2):
  match n hb6:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc6, pc6)
      +mx = Cd.Ref.mode(Cd.Ref.reg{2}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hy = Bl.any.arg(two, De.Pack(58, 3, 1, 0), 2, 0, q, m1, 0, pc6, fp, hc)
      Decq.decode_instr(ru, two, m1, pc6, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{q}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.const{}, q2_u, 0, De.Pack(58, 3, 1, 0), 2, {==}, {==}, {==}, hc, (({==}, (r4, r5)), Unit{}), (hy, Unit{}))

def dec.ins7.arrays(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +q_nat: Nat, +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb7: Bl.Block(Own.GrowTail7(p, q, d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(q_nat), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
  match n hb7:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc7, pc7)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : Aa.operand_Arg(two, O.Mode.reg{}, q, 0, pc7, U32.from_nat(fp), m1, q2_u, 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Ar.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, q2_u, 0); hq))
      +hy : Aa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc7, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Ar.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +ins = Deaq.decode_instr(ru, two, m1, pc7, U32.from_nat(fp), Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(5n, rc), Own.inc.n(1n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, q2_u, 0, lv, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))
      %Own.grow.far7(rc) : Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc7, U32.from_nat(fp), 129, 0, _, q2_u, 0, lv, 0)
      ins

def dec.ins7.pages(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +q_nat: Nat, +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb7: Bl.Block(Own.GrowTail7(p, q, d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(q_nat), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
  match n hb7:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc7, pc7)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : Pa.operand_Arg(two, O.Mode.reg{}, q, 0, pc7, U32.from_nat(fp), m1, q2_u, 0) =
        ((%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : My.Yes(Pg.Loads.in(two, _)); okq), (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, q2_u, 0); hq))
      +hy : Pa.operand_Arg(two, O.Mode.local{}, U32.from_nat(t), 0, pc7, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(Pg.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +ins = Depq.decode_instr(ru, two, m1, pc7, U32.from_nat(fp), Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(Own.inc.n(5n, rc), Own.inc.n(1n, rc)), 2n)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, q2_u, 0, lv, 0, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))
      %Own.grow.far7(rc) : Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc7, U32.from_nat(fp), 129, 0, _, q2_u, 0, lv, 0)
      ins

def dec.ins7.q(+ru: Qr.Rule, +two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb7: Bl.Block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(Own.Gb.qn(fl)), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  InsQ(ru, two, fl, m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
  match fl hb7 hq hlt:
    case False{} hb70 hq0 hlt0:
      dec.ins7.pages(ru, two, n, top, cs, bank, Own.Gb.p(False{}), Own.Gb.q(False{}), Own.Gb.qn(False{}), q2_u, d, t, rc, rxs, lv, m1, pc7, kc7, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb70, hq0, hlt0)
    case True{} hb70 hq0 hlt0:
      dec.ins7.arrays(ru, two, n, top, cs, bank, Own.Gb.p(True{}), Own.Gb.q(True{}), Own.Gb.qn(True{}), q2_u, d, t, rc, rxs, lv, m1, pc7, kc7, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb70, hq0, hlt0)

def dec.ins8(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +p_nat: Nat, +pv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc8: U32, +kc8: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  hb8: Bl.Block(Own.GrowTail8(p, d, t, rc, rxs), n, m1, pc8, kc8),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc8, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(d), U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p):
  match n hb8:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc8, pc8)
      +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.reg{}, two, p, 0, pc8, fp, m1, U32.from_nat(pv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : My.Yes(My.Loads.in(two, _)); okp), (%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : O.Two(m1, 0, _, U32.from_nat(pv), 0); hp))
      +hy = Bl.any.arg(two, De.Pack(6, 3, 1, 0), p, 0, U32.from_nat(d), m1, 0, pc8, fp, hc)
      Deq.instr(ru, two, m1, pc8, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.const{}, U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins9(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc9: U32, +kc9: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb9: Bl.Block(Own.GrowTail9(p, d, t, rc, rxs), n, m1, pc9, kc9),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc9, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, p, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t)):
  match n hb9:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc9, pc9)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, two, U32.from_nat(t), 0, pc9, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(My.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +hy = Bl.any.arg(two, De.Pack(58, 0, 1, 0), U32.from_nat(t), 0, p, m1, 0, pc9, U32.from_nat(fp), hc)
      Deq.instr(ru, two, m1, pc9, U32.from_nat(fp), Ma.Op.set{}, mx, my, 0, Cd.Word32.k{p}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.const{}, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t), {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def dec.ins10(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc10: U32, +kc10: U32,
  hb10: Bl.Block(Own.GrowTail10(d, rc, rxs), n, m1, pc10, kc10)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc10, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 61, 0, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0):
  match n hb10:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc10, pc10)
      +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +w3 = U32.shln(U32.sub(Own.inc.n(2n, rc), rc), 2n)
      +ha = Bl.any.arg(two, De.Pack(61, 1, 1, 0), 0, 0, w3, m1, 0, pc10, fp, hc)
      +ins = Deq.instr(ru, two, m1, pc10, fp, Ma.Op.go{}, mx, my, 0, Cd.Word32.k{w3}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.const{}, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, {==}, {==}, {==}, hc, (ha, Unit{}), (ha, Unit{}))
      %Own.grow.far10(rc) : Mt.Ins(two, Qr.Rule.zo(ru), m1, pc10, fp, 61, 0, _, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0)
      ins

def dec.ins11(+ru: Qr.Rule, +two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc11: U32, +kc11: U32,
  hb11: Bl.Block(Own.GrowTail11(d, rxs), n, m1, pc11, kc11)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc11, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(d), 4294967295, 4294967295, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11)):
  match n hb11:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, Tuple{hk, _}}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc11, pc11)
      +mx = Cd.Ref.mode(Cd.None64(), at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{4294967295}, Cd.Word32.k{4294967295}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc11, fp, kc11, Bl.u32.sub.cancel(pc11, kc11), hk)
      +hy = Bl.any.arg(two, De.Pack(6, 1, 1, 0), at, 0, U32.from_nat(d), m1, 0, pc11, fp, hc)
      Deq.instr(ru, two, m1, pc11, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{}, Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.const{}, 4294967295, 4294967295, De.Pack(6, 1, 1, 0), at, {==}, {==}, {==}, hc, (hx, Unit{}), (hy, Unit{}))

def step.add.scratch.q(+ru: Qr.Rule, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +e0: U32, +x1: U32, +y1: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e0, U32.from_nat(t), x1, 0, y1, 0)) ->
  StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(x1, y1), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(t, fp)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hne = Own.ne.below64(q_nat, t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(ru, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      +hQ1 = Own.holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.val.scratch.put(ru, 7, ({==}, {==}), n, top, two, s, vs, cs, bank, t, e0, x1, 0, y1, 0, U32.add(x1, y1), 0, m1, pc, acc, (hgs, (ht_lo, (ht_hi, hsp))), hi1,
        fins(m1)(ws1)(lw)(hi1), V.add(x1, 0, y1, 0, m1), ({==}, {==}), Fr.room.can(m1, top, slot, U32.add(x1, y1), 0, hr1, hlt_end),
        StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(Own.add.q.holds(z, m, m1, slot, U32.add(x1, y1), m2, b, q_nat, q, hfit, hfq, hne, hQ1, Own.same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def step.sub.scratch.q(+ru: Qr.Rule, +fl: Bool, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +lv: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hgs: St.Regs(St.State.regs(s)),
  +ht_lo: Li.Le(Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) ->
    W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0) ->
    InsQ(ru, two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q), 0)) ->
  StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q)), 0),
              Own.HoldsQ(z, b, q_nat, q, m2))), Own.SameSizes(m, m2))):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +st1 = Nat.add(1n+t, fp)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +ht1_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (ht_lo, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hne_st = K.lt.ne(st, st1, K.le.lt(st, st1, K.le.refl(1n+st)))
  +hne_q = Own.ne.below64(q_nat, 1n+t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn.q(ru, fl, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), io, most, dry,
    hgs, hvs, hsp, htop, hi5, hat,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), Own.HoldsQ(z, b, q_nat, q, m2))), Own.SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hlt_end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_end_t)
      +hfit_t1 = Fr.room.fits(m1, top, st1, hr1, hlt_end_t1)
      +hlt1 = Own.holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = Own.holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      +hq1 = K.p2.snd({W.Size(m1, b) == Some{z} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0), hQ1)
      step.sub.put(ru, fl, n, top, two, s, vs, cs, bank, 1n+t, lv, U32.from_nat(q), m1, pc, acc, (hgs, (ht1_lo, (ht_hi, hsp))), hi1,
        fins(m1)(ws1)(lw)(hlt1)(hq1), Fr.room.can(m1, top, st1, U32.sub(lv, U32.from_nat(q)), 0, hr1, hlt_end_t1),
        StepP(ru, 2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), Own.HoldsQ(z, b, q_nat, q, m2))), Own.SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(Own.sub.q.holds(z, m, m1, st, st1, lv, U32.sub(lv, U32.from_nat(q)), m2, b, q_nat, q, hfit_t, hfit_t1, hfq, hne_st, hne_q, hlt1, hQ1, Own.same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def step.move.snoc.num.q(+ru: Qr.Rule, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +pv: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hgs: St.Regs(St.State.regs(s)),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hpv: {N.fits(Nms.n32(), pv) == True{} : Bool},
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), U32.from_nat(pv), 0, y1, y2)) ->
  StepP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +sd = Nat.add(Nv.Wds.length(vs), fp)
  +st = Nat.add(t, fp)
  +hne_dt = Equal.trans(Bool, Nat.is_eq(st, sd), Nat.is_eq(sd, st), False{}, Q.neq.sym(st, sd),
    K.lt.ne(sd, st, K.le.lt(sd, st, Li.le([Nv.Wds.length(vs), t, fp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hdt, Unit{}), {==}))))
  +hne_q = Own.ne.below64(q_nat, Nv.Wds.length(vs), fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(ru, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_d = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+sd, Fr.Frame.end(top))}
      +hlt_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hfit_d = Fr.room.fits(m1, top, sd, hr1, hlt_d)
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_t)
      +hlt1 = Own.holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = Own.holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.move.snoc.put(ru, n, top, two, s, vs, cs, bank, Nt.Wd.num{pv}, U32.from_nat(pv), 0, y1, y2, m1, pc, acc, (hgs, (hvs, hsp)), hfit_d,
        Own.num.is(n, pv, hpv), hi1, fins(m1)(ws1)(lw)(hi1), Fr.room.can(m1, top, sd, U32.from_nat(pv), 0, hr1, hlt_d),
        StepP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(Own.move.q.holds(z, m, m1, sd, st, pv, lv, m2, b, q_nat, q, hfit_d, hfit_t, hfq, hne_dt, hne_q, hlt1, hQ1, Own.same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def exec.no(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc11: U32, +kc11: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb11: Bl.Block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m, pc11, kc11),
  hat: Sp.InFrame(c, m, pc11, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc11, 4), acc, io, most, m2 => Own.SameSizes(m, m2)):
  step.move.snoc.none(ru, n, top, two, s, vs, cs, bank, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11), c, m, pc11, acc, io, most,
    bounds, hi5, hat, +m1 => +ws1 => lw =>
      dec.ins11(ru, two, n, top, cs, bank, Nv.Wds.length(vs), rxs, m1, pc11, kc11,
        Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, pc11, kc11, Kq.low(ws1, m, m1, lw), hb11)))

def exec.yes.gen(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc8: U32, +kc8: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hle_pq: Li.Le(p2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hp_fit: {N.fits(Nms.n32(), Own.Gb.pg(fl, ws, pg)) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(p2), 0),
  hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb8: Bl.Block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, pc8, kc8),
  hat: Sp.InFrame(c, m, pc8, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(ru, 6n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), Nt.Wds.snoc(vs, Nt.Wd.num{Own.Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(U32.add(U32.add(pc8, 4), 4), 8), acc, io, most, m2 => Own.SameSizes(m, m2)):
  (_, (_, +hb9)) = hb8
  (_, (_, +hb10)) = hb9
  +pv = Own.Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +vs2 = Nt.Wds.snoc(vs, Nt.Wd.num{pv})
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 0)
  +pc10 = U32.add(pc9, 4)
  +kc10 = U32.add(kc9, 0)
  +hvs2 : Li.Le(Nv.Wds.length(vs2), top) =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, Nt.Wd.num{pv})), 1n+Nv.Wds.length(vs), Own.snoc.len(vs, Nt.Wd.num{pv})) : Li.Le(_, top);
     Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}))
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +s1 : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +s2 : Nt.State = Own.Gb.st(fl, ws, gs, pg, cap, ok, p2)
  +st8 = step.move.snoc.num.q(ru, U32.mul(U32.from_nat(q), 16384), n, top, two, s1, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.qn(fl), q, pv, t, U32.from_nat(p2), De.Pack(6, 3, 1, 0), Own.Gb.p(fl), c, m, pc8, acc, io, most,
    Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hgs, hdt, ht_hi, hsp, hp_fit, hlt, hQ, hi5, hat,
    +m1 => +ws1 => lw => hi1 =>
      dec.ins8(ru, two, n, top, cs, bank, Own.Gb.p(fl), Own.Gb.pn(fl), pv, Nv.Wds.length(vs), t, rc, rxs, m1, pc8, kc8, Own.gb.p.ep(fl), Own.gb.p.may(two, fl),
        Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc8, kc8, Kq.low(ws1, m, m1, lw), hb8),
        Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1)))
  step.trans(ru, 2n, 4n, n, top, two, s1, vs2, s2, vs2, cs, bank, c, m, pc9, acc, U32.add(pc10, 8), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1)),
    m3 => Own.SameSizes(m, m3), st8,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all)
      +hss1 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all)
      +hlt1 = K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1)
      +hQ1 = K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1)
      +hb9_1 = Kq.block(Own.GrowTail9(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc9, kc9, s3_1, hb9)
      +hb10_1 = Kq.block(Own.GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m, m1, pc10, kc10, s3_1, hb10)
      +st9 = step.set.p.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs2, cs, bank, p2, q, De.Pack(58, 0, 1, 0), U32.from_nat(t), c1, m1, hw, pc9, acc, io, most,
        hex, (hgs, (hvs2, hsp)), htop, hle_pq, (hlt_q, hQ1), hi1, hat1,
        +m2 => +ws2 => +lw2 =>
          +hr1 = Own.inv5.room(n, top, two, s1, vs2, cs, bank, m1, hi1)
          +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
          dec.ins9(ru, two, n, top, cs, bank, Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(p2), m2, pc9, kc9, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s1, vs2, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s1, vs2, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
            Kq.block(Own.GrowTail9(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc9, kc9, Kq.low(ws2, m1, m2, lw2), hb9_1),
            Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(p2), 0, lw2, hge6_t, hfit_t, hlt1)))
      step.trans(ru, 2n, 2n, n, top, two, s2, vs2, s2, vs2, cs, bank, c1, m1, pc10, acc, U32.add(pc10, 8), acc, Sp.grants(io), io, most,
        m2 => Own.SameSizes(m1, m2), m3 => Own.SameSizes(m, m3), st9,
        +c2 => +m2 => +s3_2 => _ => hi2 => hss2 => hat2 =>
          +hss02 = Own.same_sizes.trans(m, m1, m2, hss1, hss2)
          +hb10_2 = Kq.block(Own.GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m1, m2, pc10, kc10, s3_2, hb10_1)
          step.mapP(ru, 2n, n, top, two, s2, vs2, cs, bank, c2, m2, U32.add(pc10, 8), acc, io, most,
            m3 => Own.SameSizes(m2, m3), m3 => Own.SameSizes(m, m3), +m3 => hss3 => Own.same_sizes.trans(m, m2, m3, hss02, hss3),
            step.go(ru, n, top, two, s2, vs2, cs, bank, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, c2, m2, pc10, acc, io, most,
              (hgs, (hvs2, hsp)), htop, hi2, hat2,
              +m3 => +ws3 => lw3 =>
                dec.ins10(ru, two, n, top, cs, bank, Nv.Wds.length(vs), rc, rxs, m3, pc10, kc10,
                  Kq.block(Own.GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m2, m3, pc10, kc10, Kq.low(ws3, m2, m3, lw3), hb10_2))))))

def dec.ins0.x(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc: U32,
  +hb0_1: Bl.Block(Own.GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m1, pc, kc),
  hi1: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  hsa: Own.SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  hx0: XArg0(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
  (_, (hk0_1, _)) = hb0_1
  dec.ins0(ru, two, n, top, cs, bank, b, p, q_r, x, xv, Nv.Wds.length(vs), t, rc, rxs, m1, pc, kc, hb0_1,
    hx0(m1)(hk0_1)(hi1)(hsa))

def dec.ins1.x(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hb1_2: Bl.Block(Own.GrowTail1(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m2, Own.pc.step(1n, pc), Own.Kc1(x, pc, kc)),
  +hi2: Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
  hsa: Own.SameAt(m, m2, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx1: XArg1(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  Mt.Ins(two, Qr.Rule.zo(ru), m2, Own.pc.step(1n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(Own.Kc1(x, pc, kc), Own.pc.step(1n, pc)), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
  (_, (hk1_2, _)) = hb1_2
  dec.ins1(ru, two, n, top, cs, bank, b, p, q_r, p_nat, pv, x, xv, Nv.Wds.length(vs), t, rc, rxs, m2, Own.pc.step(1n, pc), Own.Kc1(x, pc, kc), ep, okp, hb1_2, fhp(m2)(hi2),
    hx1(m2)(hk1_2)(hi2)(hsa))

def exec.p01(+ru: Qr.Rule, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(Own.GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, 4n, n, top, two, s, vs, cs, bank, c, m, Own.pc.step(2n, pc), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = Nv.Wds.length(vs)
  +hb1 = Own.tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +slot_d = Nat.add(d, fp)
  +hd_top = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +hvs = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hr0 = Own.inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfx : {N.fits(Nms.n32(), xv) == True{} : Bool} = N.fits.more(Nms.n16(), Nms.n16(), xv, Wr.lt.fits.of(Nms.n16(), xv, K.lt.le(xv, Q.times2(Nms.n16(), 1n), hx_lt)))
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, Nms.n65536()), True{}, Own.u32.lt.p65536(xv, hfx), hx_lt)
  +epc1 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == Own.pc.step(1n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), True{}, elt)
  +at0 = U32.sub(kc, pc)
  +mx0 = Cd.Ref.mode(x, at0)
  +kc1 = Own.Kc1(x, pc, kc)
  +st0 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), Own.pc.step(1n, pc), acc, io, most,
    m1 => K.P2(Own.SameAt(m, m1, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1))), epc1,
    step.lt(ru, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, io, most,
      (hgs, (hvs, hsp)), htop, m1 => K.P2(Own.SameAt(m, m1, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1))), (Own.same_at.refl(m, slot_d), (hQ, Own.same_sizes.refl(m))),
      +m1 => +ws1 => +lw => hq0 =>
        (Own.same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d),
         (Own.holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, K.p2.fst(Own.HoldsQ(z, b, q_nat, q, m), Own.SameSizes(m, m), K.p2.snd(Own.SameAt(m, m, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m), Own.SameSizes(m, m)), hq0))),
          Own.same_sizes.low(ws1, m, m1, lw))),
      hi5, hat, De.Mode.e(mx0),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(ru, n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Kq.block(Own.GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Kq.low(ws1, m, m1, lw), hb0), hi1, Own.same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(ru, 2n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, Own.pc.step(1n, pc), acc, Own.pc.step(2n, pc), acc, Sp.grants(io), io, most,
    m1 => K.P2(Own.SameAt(m, m1, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1))),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
    st0,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hsa1 = K.p2.fst(Own.SameAt(m, m1, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1)), hp1_all)
      +hp1 = K.p2.snd(Own.SameAt(m, m1, slot_d), K.P2(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1)), hp1_all)
      +hQ1 = K.p2.fst(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1), hp1)
      +hss1 = K.p2.snd(Own.HoldsQ(z, b, q_nat, q, m1), Own.SameSizes(m, m1), hp1)
      +pc1 = Own.pc.step(1n, pc)
      +hb1_1 = Kq.block(Own.GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc1, kc1, s3_1, hb1)
      +at1 = U32.add(U32.sub(kc1, pc1), 0)
      step.mapP(ru, 2n, n, top, two, s, vs, cs, bank, c1, m1, Own.pc.step(2n, pc), acc, io, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m1, m2)),
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
        +m2 => +hp =>
          ((%Own.u32.add.nat(pv, xv) : K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), _, 0), Own.HoldsQ(z, b, q_nat, q, m2));
            K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m1, m2), hp)),
           Own.same_sizes.trans(m, m1, m2, hss1,
             K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m1, m2), hp))),
        step.add.scratch.q(ru, z, n, top, two, s, vs, cs, bank, b, q_nat, q, t, De.Mode.e(Cd.Ref.mode(x, at1)), U32.from_nat(pv), U32.from_nat(xv), c1, m1, pc1, acc, io, most,
          hge6_q, hq64, hfq, (hgs, (ht_lo, (ht_hi, hsp))), hQ1, hi1, hat1,
          +m2 => +ws2 => +lw2 => hi2 =>
            dec.ins1.x(ru, n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, pv, x, xv, t, rc, rxs, m, m2, pc, kc, ep, okp,
              Kq.block(Own.GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m1, m2, pc1, kc1, Kq.low(ws2, m1, m2, lw2), hb1_1), hi2,
              Own.same_at.trans(m, m1, m2, slot_d, hsa1, Own.same_at.low(ws2, m1, m2, slot_d, lw2, hge6_d, hfit_d)), fhp, hx1))))

def exec.p012(+ru: Qr.Rule, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(Own.GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, 6n, n, top, two, s, vs, cs, bank, c, m, Own.pc.step(3n, pc), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +hb1 = Own.tail.s01(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = Own.tail.s12(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +hx_lt : {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(xv, Nms.n65536(), Li.le([pv, xv, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (K.lt.le(sum, Nms.n65536(), hsum_lt), Unit{}), {==}))
  +hfsum : {N.fits(Nms.n32(), sum) == True{} : Bool} = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, Nms.n65536()), True{}, Own.u32.lt.p65536(sum, hfsum), hsum_lt)
  +pc2 = Own.pc.step(2n, pc)
  +epc3 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == Own.pc.step(3n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), True{}, elt2)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +st01 = exec.p01(ru, z, n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
    ep, okp, hge6_q, hq64, hfq, hx_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(ru, 4n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc2, acc, Own.pc.step(3n, pc), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1)),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
    st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1), hp1_all)
      +hb2_1 = Kq.block(Own.GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), Own.pc.step(3n, pc), acc, io, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)), epc3,
        step.lt(ru, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, io, most,
          (hgs, (hvs, hsp)), htop,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m2)), Own.SameSizes(m, m2)),
          hp1_all,
          +m2 => +ws2 => +lw2 => +hp0_all =>
            +hp0 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1), hp0_all)
            +hss0 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1), hp0_all)
            ((Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
              K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1), hp0)),
             Own.holdsQ.low(z, ws2, m1, m2, b, q_nat, q, lw2, hge6_q, hfq,
              K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1), hp0))),
             Own.same_sizes.trans(m, m1, m2, hss0, Own.same_sizes.low(ws2, m1, m2, lw2))),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(ru, two, n, top, cs, bank, b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
              Kq.block(Own.GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc2, kc2, Kq.low(ws2, m1, m2, lw2), hb2_1),
              Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1), hp1))))))

def HostStep(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32) -> Type:
  @+c: Md.Cfg -> @+m: Mm.Buffers -> @+pc: U32 ->
    @+hsz: {W.Size(m, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>} ->
    @hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0) ->
    @+hq: W.Holds(m, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0) ->
    @+hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m) ->
    @hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io) ->
    @fins_h: (@+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Own.Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, q)), 0)) ->
    @fins_q: (@+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(q2), 0, De.Pack(58, 3, 1, 0), 2)) ->
    StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
      m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)),
              {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}))

def exec.host.gen(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, sum) == True{} : Bool}, +hsum_lt: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool},
  +hgs: St.Regs(gs),
  +ht_lo: Li.Le(Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0),
  +hQ: Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb3: Bl.Block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, pc3, kc3),
  host: HostStep(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, z, z2, t, acc, io, most),
  hat: Sp.InFrame(c, m, pc3, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(ru, 9n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 0)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 0)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +hb4 = Own.tail.any34(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc3, kc3, hb3)
  +hb5 = Own.tail.any45(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc4, kc4, hb4)
  +hb6 = Own.tail.any56(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc5, kc5, hb5)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6_t1 = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq32 = N.fits.more(Nms.n16(), Nms.n16(), q, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q)))
  +hfsum32 = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), True{}, Own.u32.lt.nat(q, sum, hfq32, hfsum32), hlt_qsum)
  +epc4 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc4 : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), True{}, elt3)
  +hle_qsum : Li.Le(q, sum) = Li.le([q, sum], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, sum, hlt_qsum), Unit{}), {==})
  +need = Nat.sub(sum, q)
  +esub : {U32.sub(U32.from_nat(sum), U32.from_nat(q)) == U32.from_nat(need) : U32} = Own.u32.sub.nat(sum, q, hle_qsum)
  +hr0 = Own.inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_t0 = Fr.room.fits(m, top, Nat.add(t, fp), hr0, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
  +st3 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc4, acc, io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), epc4,
    step.lt.q(ru, fl, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c, m, pc3, acc, io, most, dry,
      (hgs, (hvs, hsp)), htop,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
      ((hlt, hQ), {==}),
      +m1 => +ws1 => +lw1 => +hp0_all =>
        +hp0 = K.p2.fst(K.P2(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m)), {W.Size(m, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
        ((Own.holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0,
          K.p2.fst(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m), hp0)),
         Own.holdsQ.low(z, ws1, m, m1, Own.Gb.buf(fl), Own.Gb.qn(fl), q, lw1, Own.gb.q.ge6(fl), Own.gb.q.fits(fl),
          K.p2.snd(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m), hp0))),
         Lo.size(ws1, m, m1, Own.Gb.obuf(fl), lw1)),
      hi5, hat, 0,
      +m1 => +ws1 => +lw1 => _ =>
        dec.ins3.q(ru, two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m1, pc3, kc3, Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hr0, hsp, ht_hi0),
          Kq.block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc3, kc3, Kq.low(ws1, m, m1, lw1), hb3),
          K.p2.snd({W.Size(m1, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0),
            Own.holdsQ.low(z, ws1, m, m1, Own.Gb.buf(fl), Own.Gb.qn(fl), q, lw1, Own.gb.q.ge6(fl), Own.gb.q.fits(fl), hQ)),
          Own.holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0, hlt))))
  step.trans(ru, 2n, 7n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc4, acc, pc7, acc, Sp.grants(io), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
    st3,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp1_all)
      +eszo_01 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), {W.Size(m1, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp1_all)
      +hlt1 = K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1)
      +hQ1 = K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1)
      +hb4_1 = Kq.block(Own.GrowTail4(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc4, kc4, s3_1, hb4)
      +hb5_1 = Kq.block(Own.GrowTail5(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc5, kc5, s3_1, hb5)
      +hb6_1 = Kq.block(Own.GrowTail6(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc6, kc6, s3_1, hb6)
      +st4 = step.sub.scratch.q(ru, fl, z, n, top, two, s, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.qn(fl), q, t, U32.from_nat(sum), c1, m1, pc4, acc, io, most, dry,
        Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hgs, ht_lo, ht_hi, hsp, hlt1, hQ1, hi1, hat1,
        +m2 => +ws2 => lw2 => hlt2 => hq2 =>
          dec.ins4.q(ru, two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc4, kc4, Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hr0, hsp, ht_hi0),
            Kq.block(Own.GrowTail4(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc4, kc4, Kq.low(ws2, m1, m2, lw2), hb4_1), hlt2, hq2))
      step.trans(ru, 2n, 5n, n, top, two, s, vs, s, vs, cs, bank, c1, m1, pc5, acc, pc7, acc, Sp.grants(io), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2))), Own.SameSizes(m1, m2)),
        m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
        st4,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2))), Own.SameSizes(m1, m2), hp2_all)
          +hss12 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2))), Own.SameSizes(m1, m2), hp2_all)
          +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Own.Gb.obuf(fl)), W.Size(m1, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Own.gb.same_sizes.ob(fl, m1, m2, hss12), eszo_01)
          +hlt2 = K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), hp2)
          +hp2b = K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), hp2)
          +hneed2 : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.from_nat(need), 0) =
            (%esub : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), _, 0);
             K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2), hp2b))
          +hsz2 = K.p2.fst({W.Size(m2, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0),
            K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2), hp2b))
          +hb5_2 = Kq.block(Own.GrowTail5(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc5, kc5, s3_2, hb5_1)
          +hb6_2 = Kq.block(Own.GrowTail6(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc6, kc6, s3_2, hb6_1)
          +hr2 = Own.inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t1 = Fr.room.fits(m2, top, Nat.add(1n+t, fp), hr2, (%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)))
          step.mapP(ru, 5n, n, top, two, s, vs, cs, bank, c2, m2, pc7, acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m2, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m3 => +hp3 =>
              (K.p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m2, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp3),
               Equal.trans(Maybe<&2, U32>, W.Size(m3, Own.Gb.obuf(fl)), W.Size(m2, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)),
                 K.p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m2, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp3), eszo_02)),
            host(c2)(m2)(pc5)(hsz2)(hlt2)(K.p2.snd({W.Size(m2, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0),
                K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2), hp2b)))(hi2)(hat2)(
              +m3 => +ws3 => +lw3 =>
                dec.ins5(ru, two, n, top, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(need), m3, pc5, kc5, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, 1n+t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi),
                  Kq.block(Own.GrowTail5(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc5, kc5, Kq.low(ws3, m2, m3, lw3), hb5_2),
                  Own.holds.low.ctl(ws3, m2, m3, Nat.add(1n+t, fp), U32.from_nat(need), 0, lw3, hge6_t1, hfit_t1, hneed2)))(
              +m3 => s3_3 => r4 => r5 =>
                dec.ins6(ru, two, n, top, cs, bank, Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(q2), m3, pc6, kc6,
                  Kq.block(Own.GrowTail6(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc6, kc6, s3_3, hb6_2), r4, r5)))))

def host.own(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most), +hm: {Md.Has.host(most) == True{} : Bool},
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.from_nat(q), U32.from_nat(Nat.sub(sum, q)), Md.Cap(most)) : U32},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) ->
  HostStep(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), t, acc, io, most):
  +c => +m => +pc => +hsz => hlt => _ => +hi5 => hat => fh => fq =>
    step.host.grow.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, Nat.sub(sum, q), q2, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, hm,
      hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hsz, Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hw, hi5),
      hw, hgs, hvs, ht_hi, hsp, hlt, hi5, hat, fh, fq)

def LaneServed(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, 0), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(Sure.Steps(ru, k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)))))))>>>

def lane.served.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), w4: {Me.Write(m5, 0, 4, 0) == Some{m6} : Maybe<&2, Mm.Buffers>},
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, 0), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(Sure.Steps(ru, k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>) ->
  LaneServed(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m_fin, (+ws2, (l2, h))) = hnext
  (k, (m_fin, (List.append(&2, Lo.Low, ws, Con{Lo.Low{4, 0}, ws2}), (hk, (Lo.join(ws, Con{Lo.Low{4, 0}, ws2}, m, m5, m_fin, l, (m6, ({==}, (w4, l2)))), h)))))

def lane.served(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: U32, +n: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, nz: Ov.Yes(U32.is_ne(fp, 0)), hs: Hsq.HostServed(ru, c, m, pc, fp, alt, sp, two, acc, 4, b, n, io, most)) ->
  LaneServed(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+k, (+m5, (+ws, (+ts, ((hk, _), (ec0, (+l, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +ec = {(%Own.stale.none(b, Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most), most, hm) : {Sure.Steps(ru, k, c, most) == _ : Md.Cfg}; ec0) : {Sure.Steps(ru, k, c, most) == Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most) : Md.Cfg}}
  +m6 = Sv.Spirv.with_control(m5, 4, 0)
  +w4 = Lo.wrote(m5, 4, 0, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, 0, m6, 0, w4))
  +ec2 : {Sure.Steps(ru, k, c, most) == Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(ru, k, c, most), Md.Pages(m5, b, n, Sp.Rest(ts, io), most),
      Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}),
        Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6}, Md.granted.none(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most, hm)))
  lane.served.of(ru, c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, io, most, hk, l, w4,
    Hs.next.at4(Sure.Steps(ru, k, c, most), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), U32.add(pc, 4), fp, alt, sp, two, acc, 0, ec2, g6, nz,
      Ov.stays(m5, 4, 0, m6, 1, 0, w4, {==}, one5), W.there(m5, 0, 4, 0, m6, w4), Ov.stays(m5, 4, 0, m6, 5, 0, w4, {==}, r5_5),
      Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, 0, m6, 3, 4, w4, {==}), r4_5), Hs.kept.stay4(m5, 0, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept)))

def host.lane.of(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hsz: {W.Size(m, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, hr: Own.Ready(Re.Nums.has_host(n), m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), 0n),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +mid: Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(0n)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(0n), 0, y1, y2),
  gc: LaneServed(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), 0n, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k1, (+m_fin, (+ws1, (+hk1, (+l1, (calm_f, (r4c_f, (r5_f, hat_f)))))))) = gc
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hroom = Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +mid_f = Own.gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws1, m, m_fin, l1, (hgs, (hvs, hsp)), mid)
  step.host.grow.gen.woke(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 0n, z, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most,
    hk1, Kq.low(ws1, m, m_fin, l1), Bf.same2.low(ws1, m, m_fin, l1), Lo.size(ws1, m, m_fin, Own.Gb.obuf(fl), l1),
    Equal.trans(Maybe<&2, U32>, W.Size(m_fin, Own.Gb.buf(fl)), W.Size(m, Own.Gb.buf(fl)), Some{z}, Lo.size(ws1, m, m_fin, Own.Gb.buf(fl), l1), hsz),
    Own.ready.low(Re.Nums.has_host(n), ws1, m, m_fin, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), 0n, l1, Own.gb.p.ge6(fl), Own.gb.p.fits(fl), hr), hgs, hvs, ht_hi, hsp, mid_f, Own.holds.low.ctl(ws1, m, m_fin, st, lv, 0, l1, hge6_st, hst_fit, hlt), fins_q,
    Hsq.begun45(ru, Sure.Steps(ru, k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(0n), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, calm_f, r4c_f, r5_f, hat_f))

def host.lane.at(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +z: U32, +t: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool},
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hsz: {W.Size(m, Own.Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io)),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Mt.Ins(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Own.Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, 0n)), 0),
  fins_q: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(0n)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Own.Gb.q(fl), U32.from_nat(0n), 0, De.Pack(58, 3, 1, 0), 2)) ->
  StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), 0n, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp_i5 = Own.gb.inv5.split(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)
  +sp_r5m = K.p2.snd(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +mid = K.p2.snd(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, Own.gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid), hsp, htop)
  host.lane.of(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, z, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c, m, pc, acc, io, most, hsz,
    Own.ready.lane(Re.Nums.has_host(n), hw, m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), Own.gb.inv.counts(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)), hgs, hvs, ht_hi, hsp, mid, hlt, fins_q,
    lane.served(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Own.Gb.buf(fl), U32.from_nat(Nat.sub(sum, 0n)), io, most, hm, nz,
      Hsq.host.serve(ru, c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, Own.Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, 0n)), 0, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
        K.p2.fst(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5), K.p2.fst(Ov.Reads(m, 0, 5, 0), Own.Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m), nz, hat, Md.none.quiet(Sl0.Question.of(4, Own.Gb.buf(fl)), most, hm), fins_h, Qr.asked.pages(U32.from_nat(fp), Own.Gb.buf(fl), nz, Qo.buf.asks(fl)))))

def host.lane(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +z: U32, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool},
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) ->
  HostStep(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 0n, 0n, z, z, t, acc, io, most):
  +c => +m => +pc => +hsz => hlt => _ => +hi5 => hat => fh => fq =>
    host.lane.at(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, z, t, c, m, pc, acc, io, most, hm, hw, hgs, hvs, ht_hi, hsp, hsz, hlt, hi5, hat, fh, fq)

def grow.big_x.gen(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hx_ge: {Nat.is_lt(xv, Nms.n65536()) == False{} : Bool},
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(Own.GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, 4n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => Own.SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = Nv.Wds.length(vs)
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +hb1 = Own.tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = Own.tail.s12(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = Own.tail.s211(b, p, q_r, d, t, rc, rxs, n, m, pc, kc2, hb2)
  +slot_d = Nat.add(d, fp)
  +hr0 = Own.inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hvs)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hvs_le = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, Nms.n65536()), False{}, Own.u32.lt.p65536(xv, hfx), hx_ge)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == Own.pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), U32.add(pc, 44), Own.pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), False{}, elt),
      Own.pc.jump(0n, 11n, Nms.n44(), pc, {==}))
  +st0 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), Own.pc.step(11n, pc), acc, io, most,
    m1 => Own.SameSizes(m, m1), epc11,
    step.lt(ru, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, io, most,
      (hgs, (hvs_le, hsp)), htop, m1 => Own.SameSizes(m, m1), Own.same_sizes.refl(m), +m1 => +ws1 => +lw => _ => Own.same_sizes.low(ws1, m, m1, lw),
      hi5, hat, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(ru, n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Kq.block(Own.GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Kq.low(ws1, m, m1, lw), hb0), hi1, Own.same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(ru, 2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, Own.pc.step(11n, pc), acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
    m1 => Own.SameSizes(m, m1), m2 => Own.SameSizes(m, m2), st0,
    +c1 => +m1 => s3_1 => _ => hi1 => hss1 => hat1 =>
      step.mapP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, U32.add(pc, 48), acc, io, most,
        m2 => Own.SameSizes(m1, m2), m2 => Own.SameSizes(m, m2), +m2 => hss2 => Own.same_sizes.trans(m, m1, m2, hss1, hss2),
        step.pc(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, Own.pc.step(12n, pc), U32.add(pc, 48), acc, io, most,
          m2 => Own.SameSizes(m1, m2), Own.pc.step.add(12n, pc),
          exec.no(ru, n, top, two, s, vs, cs, bank, rxs, c1, m1, Own.pc.step(11n, pc), kc11, acc, io, most,
            (hgs, (hvs, hsp)), hi1,
            Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, Own.pc.step(11n, pc), kc11, s3_1, hb11), hat1))))

def grow.big_sum.gen(+ru: Qr.Rule, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hpv_lt: {Nat.is_lt(pv, Nms.n65536()) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == False{} : Bool},
  +hgs: St.Regs(St.State.regs(s)),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: Own.HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(Own.GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, 8n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => Own.SameSizes(m, m2)):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hb1 = Own.tail.s01(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = Own.tail.s12(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = Own.tail.s211(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfsum = Own.fits32.add16(pv, xv, hpv_lt, hx_lt)
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, Nms.n65536()), False{}, Own.u32.lt.p65536(sum, hfsum), hsum_ge)
  +pc2 = Own.pc.step(2n, pc)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == Own.pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), U32.add(pc2, 36), Own.pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), False{}, elt2),
      Own.pc.jump(2n, 11n, Nms.n36(), pc, {==}))
  +st01 = exec.p01(ru, z, n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
    ep, okp, hge6_q, hq64, hfq, hx_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(ru, 4n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc2, acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1)),
    m3 => Own.SameSizes(m, m3), st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1), hp1_all)
      +hss1 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1)), Own.SameSizes(m, m1), hp1_all)
      +hb2_1 = Kq.block(Own.GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hb11_1 = Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, Own.pc.step(11n, pc), kc11, s3_1, hb11)
      +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      +st2 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), Own.pc.step(11n, pc), acc, io, most,
        m2 => Own.SameSizes(m, m2), epc11,
        step.lt(ru, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, io, most,
          (hgs, (hvs_le, hsp)), htop, m2 => Own.SameSizes(m, m2), hss1, +m2 => +ws2 => +lw2 => hss0 => Own.same_sizes.trans(m, m1, m2, hss0, Own.same_sizes.low(ws2, m1, m2, lw2)),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(ru, two, n, top, cs, bank, b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
              Kq.block(Own.GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc2, kc2, Kq.low(ws2, m1, m2, lw2), hb2_1),
              Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, b, q_nat, q, m1), hp1)))))
      step.trans(ru, 2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, Own.pc.step(11n, pc), acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
        m2 => Own.SameSizes(m, m2), m3 => Own.SameSizes(m, m3), st2,
        +c2 => +m2 => s3_2 => _ => hi2 => hss02 => hat2 =>
          step.mapP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, U32.add(pc, 48), acc, io, most,
            m3 => Own.SameSizes(m2, m3), m3 => Own.SameSizes(m, m3), +m3 => hss23 => Own.same_sizes.trans(m, m2, m3, hss02, hss23),
            step.pc(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, Own.pc.step(12n, pc), U32.add(pc, 48), acc, io, most,
              m3 => Own.SameSizes(m2, m3), Own.pc.step.add(12n, pc),
              exec.no(ru, n, top, two, s, vs, cs, bank, rxs, c2, m2, Own.pc.step(11n, pc), kc11, acc, io, most,
                (hgs, (hvs, hsp)), hi2,
                Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m1, m2, Own.pc.step(11n, pc), kc11, s3_2, hb11_1), hat2)))))

def grow.gen.cached(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Own.Dry(fl, n, most),
  +hex: Own.Gb.Extra(fl, pg),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hle_sum_q: Li.Le(Nat.add(Own.Gb.pg(fl, ws, pg), xv), q),
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, 14n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, Own.Gb.pg(fl, ws, pg))), Nt.Wds.snoc(vs, Nt.Wd.num{Own.Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => Own.SameSizes(m, m2)):
  +pv = Own.Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0)
  +hb0g = Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = Own.tail.s01(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = Own.tail.s12(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = Own.tail.s23(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = Own.tail.s37(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = Own.tail.s78(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsum_lt : {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool} =
    K.le.lt(sum, Nms.n65536(), K.le.trans(1n+sum, 1n+q, Nms.n65536(), hle_sum_q, K.lt.le(q, Nms.n65536(), hlt_q)))
  +hpv_lt : {Nat.is_lt(pv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(pv, Nms.n65536(), Li.le([pv, xv, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, Nms.n65536(), hsum_lt), Unit{}), {==}))
  +hpv_fit = N.fits.more(Nms.n16(), Nms.n16(), pv, Wr.lt.fits.of(Nms.n16(), pv, K.lt.le(pv, Q.times2(Nms.n16(), 1n), hpv_lt)))
  +hfq32 = N.fits.more(Nms.n16(), Nms.n16(), q, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q)))
  +hfsum32 = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), False{}, Own.u32.lt.nat(q, sum, hfq32, hfsum32), Own.nat.lt.no(q, sum, hle_sum_q))
  +pc3 = Own.pc.step(3n, pc)
  +epc8 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == Own.pc.step(8n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), U32.add(pc3, 20), Own.pc.step(8n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), False{}, elt3),
      Own.pc.jump(3n, 8n, Nms.n20(), pc, {==}))
  +epc_end : {U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(Own.pc.step(10n, pc), 8), Own.pc.step(12n, pc), U32.add(pc, 48), Own.pc.jump(10n, 12n, 8n, pc, {==}), Own.pc.step.add(12n, pc))
  +es_comm : {Own.Gb.st(fl, ws, gs, pg, cap, ok, sum) == Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)) : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), sum, Nat.add(xv, pv), K.add.comm(pv, xv))
  +st012 = exec.p012(ru, U32.mul(U32.from_nat(q), 16384), n, top, two, s, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Own.Gb.pn(fl), Own.Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    Own.gb.p.ep(fl), Own.gb.p.may(two, fl), Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0g, hat,
    +m1 => hi1 => Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1)
  step.state(ru, 14n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
    m3 => Own.SameSizes(m, m3), es_comm,
    step.trans(ru, 6n, 8n, n, top, two, s, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc3, acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h, xs, qs}, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1)),
      m3 => Own.SameSizes(m, m3), st012,
      +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
        +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all)
        +hb3_1 = Kq.block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc3, kc3, s3_1, hb3)
        +hb8_1 = Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(8n, pc), kc8, s3_1, hb8)
        +hr1 = Own.inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
        +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
        +st3 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), Own.pc.step(8n, pc), acc, Sp.Streams{gs_h, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), Own.SameSizes(m, m2)), epc8,
          step.lt.q(ru, fl, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c1, m1, pc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry,
            (hgs, (hvs_le, hsp)), htop,
            m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), Own.SameSizes(m, m2)),
            hp1_all,
            +m2 => +ws2 => +lw2 => +hp0_all =>
              +hp0 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp0_all)
              +hss0 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp0_all)
              ((Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp0)),
               Own.holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws2, m1, m2, Own.Gb.buf(fl), Own.Gb.qn(fl), q, lw2, Own.gb.q.ge6(fl), Own.gb.q.fits(fl),
                K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp0))),
               Own.same_sizes.trans(m, m1, m2, hss0, Own.same_sizes.low(ws2, m1, m2, lw2))),
            hi1, hat1, 0,
            +m2 => +ws2 => +lw2 => _ =>
              dec.ins3.q(ru, two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc3, kc3, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
                Kq.block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc3, kc3, Kq.low(ws2, m1, m2, lw2), hb3_1),
                K.p2.snd({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0),
                  Own.holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws2, m1, m2, Own.Gb.buf(fl), Own.Gb.qn(fl), q, lw2, Own.gb.q.ge6(fl), Own.gb.q.fits(fl), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1))),
                Own.holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                  K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1)))))
        step.trans(ru, 2n, 6n, n, top, two, s, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c1, m1, Own.pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), Own.SameSizes(m, m2)),
          m3 => Own.SameSizes(m, m3), st3,
          +c2 => +m2 => s3_2 => _ => hi2 => +hp2_all => hat2 =>
            +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), Own.SameSizes(m, m2), hp2_all)
            +hss02 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2)), Own.SameSizes(m, m2), hp2_all)
            step.mapP(ru, 6n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
              m3 => Own.SameSizes(m2, m3), m3 => Own.SameSizes(m, m3), +m3 => hss23 => Own.same_sizes.trans(m, m2, m3, hss02, hss23),
              step.pc(ru, 6n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
                m3 => Own.SameSizes(m2, m3), epc_end,
                exec.yes.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c2, m2, Own.pc.step(8n, pc), kc8, acc, Sp.Streams{gs_h, xs, qs}, most,
                  hex, hle_sum_q, hlt_q, hpv_fit, hw, hgs, hdt, ht_hi, hsp,
                  K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2), hp2),
                  K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m2), hp2),
                  hi2, Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, Own.pc.step(8n, pc), kc8, s3_2, hb8_1), hat2))))))

def grow.gen.host_ok(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Own.Dry(fl, n, most),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hex: Own.Gb.Extra(fl, pg),
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Own.Gb.pg(fl, ws, pg), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Own.Gb.pg(fl, ws, pg), xv), Nms.n65536()) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hle_sum_q2: Li.Le(Nat.add(Own.Gb.pg(fl, ws, pg), xv), q2),
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Own.Gb.pg(fl, ws, pg), xv), q)), Md.Cap(most)) : U32},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, Nms.n23(), n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, Own.Gb.pg(fl, ws, pg))), Nt.Wds.snoc(vs, Nt.Wd.num{Own.Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  +pv = Own.Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc8 = U32.add(kc7, 0)
  +hb0g = Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = Own.tail.s01(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = Own.tail.s12(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = Own.tail.s23(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = Own.tail.s37(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = Own.tail.s78(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hpv_lt : {Nat.is_lt(pv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(pv, Nms.n65536(), Li.le([pv, xv, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, Nms.n65536(), hsum_lt), Unit{}), {==}))
  +hpv_fit = N.fits.more(Nms.n16(), Nms.n16(), pv, Wr.lt.fits.of(Nms.n16(), pv, K.lt.le(pv, Q.times2(Nms.n16(), 1n), hpv_lt)))
  +hfq2 = N.fits.more(Nms.n16(), Nms.n16(), q2, Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2)))
  +hfsum = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), False{}, Own.u32.lt.nat(q2, sum, hfq2, hfsum), Own.nat.lt.no(q2, sum, hle_sum_q2))
  +pc7 = Own.pc.step(7n, pc)
  +epc8 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == Own.pc.step(8n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), False{}, elt7)
  +epc_end : {U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(Own.pc.step(10n, pc), 8), Own.pc.step(12n, pc), U32.add(pc, 48), Own.pc.jump(10n, 12n, 8n, pc, {==}), Own.pc.step.add(12n, pc))
  +es_comm : {Own.Gb.st(fl, ws, gs, pg, cap, ok, sum) == Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)) : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Own.Gb.st(fl, ws, gs, pg, cap, ok, p2), sum, Nat.add(xv, pv), K.add.comm(pv, xv))
  +st012 = exec.p012(ru, U32.mul(U32.from_nat(q), 16384), n, top, two, s, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Own.Gb.pn(fl), Own.Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    Own.gb.p.ep(fl), Own.gb.p.may(two, fl), Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi0, hsp))), hQ, hi5, hb0g, hat,
    +m1 => hi1 => Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1)
  step.state(ru, Nms.n23(), n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
    m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), es_comm,
    step.trans(ru, 6n, Nms.n17(), n, top, two, s, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, Own.pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h2, xs, qs}, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1)),
      m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), st012,
      +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
        +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all)
        +eszo_01 = Own.gb.same_sizes.ob(fl, m, m1, K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all))
        +hb3_1 = Kq.block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3_1, hb3)
        +hb7_1 = Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
        +hb8_1 = Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(8n, pc), kc8, s3_1, hb8)
        +sth = exec.host.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), t, rc, rxs, c1, m1, Own.pc.step(3n, pc), kc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hlt_q, hlt_qsum, hsum_lt, hgs, ht_lo, ht_hi, hsp, K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1), hi1, hb3_1, 
        host.own(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hm, hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hw, hgs, hvs_le, ht_hi0, hsp), hat1)
        step.trans(ru, 9n, 8n, n, top, two, s, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
          m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), sth,
          +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
            +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all)
            +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Own.Gb.obuf(fl)), W.Size(m1, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)),
              K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all), eszo_01)
            +hb7_2 = Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
            +hb8_2 = Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, Own.pc.step(8n, pc), kc8, s3_2, hb8_1)
            +hr2 = Own.inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
            +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
            +st7 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), Own.pc.step(8n, pc), acc, Sp.Streams{gs_h2, xs, qs}, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), epc8,
              step.lt.q(ru, fl, True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, Sp.Streams{gs_h2, xs, qs}, most, dry,
                (hgs, (hvs_le, hsp)), htop,
                m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
                (hp2, eszo_02),
                +m3 => +ws3 => +lw3 => +hp0_all =>
                  +hp0 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
                  +esz0 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
                  ((Own.holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp0)),
                   Own.holdsQ.low(U32.mul(U32.from_nat(q2), 16384), ws3, m2, m3, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, lw3, Own.gb.q.ge6(fl), Own.gb.q.fits(fl),
                    K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp0))),
                   Equal.trans(Maybe<&2, U32>, W.Size(m3, Own.Gb.obuf(fl)), W.Size(m2, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Lo.size(ws3, m2, m3, Own.Gb.obuf(fl), lw3), esz0)),
                hi2, hat2, 0,
                +m3 => +ws3 => +lw3 => _ =>
                  dec.ins7.q(ru, two, fl, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi0),
                    Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc7, kc7, Kq.low(ws3, m2, m3, lw3), hb7_2),
                    K.p2.snd({W.Size(m3, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0),
                      Own.holdsQ.low(U32.mul(U32.from_nat(q2), 16384), ws3, m2, m3, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, lw3, Own.gb.q.ge6(fl), Own.gb.q.fits(fl), K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp2))),
                    Own.holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                      K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp2)))))
            step.trans(ru, 2n, 6n, n, top, two, s, vs, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, Own.pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
              m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), st7,
              +c3 => +m3 => s3_3 => _ => hi3 => +hp3_all => hat3 =>
                +hp3 = K.p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp3_all)
                +eszo_03 = K.p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3)), {W.Size(m3, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp3_all)
                +hQ3 = K.p2.snd(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3), hp3)
                +hszb_3 = K.p2.fst({W.Size(m3, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0), hQ3)
                step.mapP(ru, 6n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c3, m3, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                  m4 => Own.SameSizes(m3, m4),
                  m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
                  +m4 => +hss34 =>
                    (Equal.trans(Maybe<&2, U32>, W.Size(m4, Own.Gb.buf(fl)), W.Size(m3, Own.Gb.buf(fl)), Some{U32.mul(U32.from_nat(q2), 16384)}, Own.gb.same_sizes.b(fl, m3, m4, hss34), hszb_3),
                     Equal.trans(Maybe<&2, U32>, W.Size(m4, Own.Gb.obuf(fl)), W.Size(m3, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Own.gb.same_sizes.ob(fl, m3, m4, hss34), eszo_03)),
                  step.pc(ru, 6n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c3, m3, U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                    m4 => Own.SameSizes(m3, m4), epc_end,
                    exec.yes.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q2, t, rc, rxs, c3, m3, Own.pc.step(8n, pc), kc8, acc, Sp.Streams{gs_h2, xs, qs}, most,
                      hex, hle_sum_q2, hlt_q2, hpv_fit, hw, hgs, hdt, ht_hi0, hsp,
                      K.p2.fst(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m3), hp3),
                      hQ3,
                      hi3, Kq.block(Own.GrowTail8(Own.Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, Own.pc.step(8n, pc), kc8, s3_3, hb8_2), hat3)))))))

def grow.gen.host_fail(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pv: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Own.Dry(fl, n, most),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pv, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hlt_q2_sum: {Nat.is_lt(q2, Nat.add(pv, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  host: HostStep(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pv, xv), q, q2, z, z2, t, acc, Sp.Streams{gs_h, xs, qs}, most),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(Own.Gb.pn(fl)), U32.from_nat(pv), 0),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(ru, Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2({W.Size(m2, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Own.Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc11 = U32.add(U32.add(U32.add(U32.add(kc7, 0), 0), 0), 0)
  +hb0g = Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = Own.tail.s01(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = Own.tail.s12(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = Own.tail.s23(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = Own.tail.s37(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = Own.tail.s711(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq2 = N.fits.more(Nms.n16(), Nms.n16(), q2, Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2)))
  +hfsum = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), True{}, Own.u32.lt.nat(q2, sum, hfq2, hfsum), hlt_q2_sum)
  +pc7 = Own.pc.step(7n, pc)
  +epc11 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == Own.pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), U32.add(pc7, 16), Own.pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), True{}, elt7),
      Own.pc.jump(7n, 11n, Nms.n16(), pc, {==}))
  +st012 = exec.p012(ru, z, n, top, two, s, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Own.Gb.pn(fl), Own.Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    Own.gb.p.ep(fl), Own.gb.p.may(two, fl), Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi0, hsp))), hQ, hi5, hb0g, hat,
    fhp, hx0, hx1)
  step.trans(ru, 6n, 13n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, Own.pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h2, xs, qs}, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1)),
    m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), st012,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all)
      +eszo_01 = Own.gb.same_sizes.ob(fl, m, m1, K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1)), Own.SameSizes(m, m1), hp1_all))
      +hb3_1 = Kq.block(Own.GrowTail3(Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3_1, hb3)
      +hb7_1 = Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
      +hb11_1 = Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, Own.pc.step(11n, pc), kc11, s3_1, hb11)
      +sth = exec.host.gen(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, z, z2, t, rc, rxs, c1, m1, Own.pc.step(3n, pc), kc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hlt_q, hlt_qsum, hsum_lt, hgs, ht_lo, ht_hi, hsp, K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z, Own.Gb.buf(fl), Own.Gb.qn(fl), q, m1), hp1), hi1, hb3_1, 
        host, hat1)
      step.trans(ru, 9n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
        m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), sth,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all)
          +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Own.Gb.obuf(fl)), W.Size(m1, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)),
            K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2)), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m1, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all), eszo_01)
          +hszb_2 = K.p2.fst({W.Size(m2, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0),
            K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp2))
          +hb7_2 = Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
          +hb11_2 = Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m1, m2, Own.pc.step(11n, pc), kc11, s3_2, hb11_1)
          +hr2 = Own.inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
          +st7 = step.pc(ru, 2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), Own.pc.step(11n, pc), acc, Sp.Streams{gs_h2, xs, qs}, most,
            m3 => Own.SameSizes(m2, m3), epc11,
            step.lt.q(ru, fl, True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, Sp.Streams{gs_h2, xs, qs}, most, dry,
              (hgs, (hvs_le, hsp)), htop, m3 => Own.SameSizes(m2, m3), Own.same_sizes.refl(m2), +m3 => +ws3 => +lw3 => _ => Own.same_sizes.low(ws3, m2, m3, lw3), hi2, hat2, 0,
              +m3 => +ws3 => +lw3 => _ =>
                dec.ins7.q(ru, two, fl, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi0),
                  Kq.block(Own.GrowTail7(Own.Gb.p(fl), Own.Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc7, kc7, Kq.low(ws3, m2, m3, lw3), hb7_2),
                  K.p2.snd({W.Size(m3, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q2), 0),
                    Own.holdsQ.low(z2, ws3, m2, m3, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, lw3, Own.gb.q.ge6(fl), Own.gb.q.fits(fl), K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp2))),
                  Own.holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), Own.HoldsQ(z2, Own.Gb.buf(fl), Own.Gb.qn(fl), q2, m2), hp2)))))
          step.trans(ru, 2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, Own.pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
            m3 => Own.SameSizes(m2, m3),
            m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), st7,
            +c3 => +m3 => s3_3 => _ => hi3 => hss23 => hat3 =>
              step.mapP(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                m4 => Own.SameSizes(m3, m4),
                m4 => K.P2({W.Size(m4, Own.Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
                +m4 => hss34 =>
                  +hss24 = Own.same_sizes.trans(m2, m3, m4, hss23, hss34)
                  (Equal.trans(Maybe<&2, U32>, W.Size(m4, Own.Gb.buf(fl)), W.Size(m2, Own.Gb.buf(fl)), Some{z2}, Own.gb.same_sizes.b(fl, m2, m4, hss24), hszb_2),
                   Equal.trans(Maybe<&2, U32>, W.Size(m4, Own.Gb.obuf(fl)), W.Size(m2, Own.Gb.obuf(fl)), W.Size(m, Own.Gb.obuf(fl)), Own.gb.same_sizes.ob(fl, m2, m4, hss24), eszo_02)),
                step.pc(ru, 2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, Own.pc.step(12n, pc), U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                  m4 => Own.SameSizes(m3, m4), Own.pc.step.add(12n, pc),
                  exec.no(ru, n, top, two, s, vs, cs, bank, rxs, c3, m3, Own.pc.step(11n, pc), kc11, acc, Sp.Streams{gs_h2, xs, qs}, most,
                    (hgs, (hvs, hsp)), hi3,
                    Kq.block(Own.GrowTail11(Nv.Wds.length(vs), rxs), n, m2, m3, Own.pc.step(11n, pc), kc11, s3_3, hb11_2), hat3))))))

def GrowGenResult(+ru: Qr.Rule, fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +pv = Own.Gb.pg(fl, ws, pg)
  Sigma<&2, &2, Bool, grew =>
    Sigma<&2, &2, Bool, asked =>
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h)
      K.P2(Bool.pick(Data, grew, Li.Le(Nat.add(xv, pv), Md.Max(most)), Unit),
        K.P2(Own.GrantsKept(gs_h, gs_out),
          K.P2(Own.OpenGrew(gs_h, pv, xv, most, grew),
            StepP(ru, Nms.n23(), n, top, two,
              Bool.pick(Nt.State, grew, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.State{ws, gs, pg, cap, ok}),
              Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pv}, Nt.Wd.none{})),
              cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_out, xs, qs}, most,
              m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>})))))>>

def GrowMemResult(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  GrowGenResult(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

def GrowFlatResult(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  GrowGenResult(ru, True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

def grow.gen.large(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +hx_ge: {Nat.is_lt(xv, Nms.n65536()) == False{} : Bool}) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  +pv = Own.Gb.pg(fl, ws, pg)
  +hszb = K.p2.fst({W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0), hQ)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hgt : Li.Le(1n+U32.to_nat(Md.Cap(most)), Nat.add(xv, pv)) =
    Li.le([U32.to_nat(Md.Cap(most)), xv, pv, Nms.n65536()],
      [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}},
      (K.lt.le(U32.to_nat(Md.Cap(most)), Nms.n65536(), hmost), (K.lt.not(xv, Nms.n65536(), hx_ge), Unit{})), {==})
  (False{}, (False{}, (Unit{}, (Own.grants.kept.same(Sp.grants(io)),
    (Own.open.grew.own(Sp.grants(io), pv, xv, most, Own.most.host(most, hmost), False{}, Own.open.grew.no_le(Sp.grants(io), pv, xv, Md.Cap(most), hgt)),
    step.weaken(ru, 4n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
      m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
      step.mapP(ru, 4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
        m2 => Own.SameSizes(m, m2),
        m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
        +m2 => +hss =>
          (Own.size.bound.same(m, m2, Own.Gb.buf(fl), most, Own.gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, Own.bound.own(most, Own.most.host(most, hmost), q, hqm))))), Own.gb.same_sizes.ob(fl, m, m2, hss)),
        grow.big_x.gen(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
          hfx, hx_ge, (hgs, (hvs, hsp)), hi5, Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0))))))))

def grow.gen.over(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +hx_lt: {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool}, +hsum_ge: {Nat.is_lt(Nat.add(Own.Gb.pg(fl, ws, pg), xv), Nms.n65536()) == False{} : Bool}) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  +pv = Own.Gb.pg(fl, ws, pg)
  +hszb = K.p2.fst({W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0), hQ)
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hpv_lt : {Nat.is_lt(pv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(pv, Nms.n65536(), K.le.trans(1n+pv, 1n+q, Nms.n65536(), hle_pq, K.lt.le(q, Nms.n65536(), hlt_q)))
  +hgt : Li.Le(1n+U32.to_nat(Md.Cap(most)), Nat.add(xv, pv)) =
    (%K.add.comm(pv, xv) : Li.Le(1n+U32.to_nat(Md.Cap(most)), _);
     K.le.trans(1n+U32.to_nat(Md.Cap(most)), Nms.n65536(), Nat.add(pv, xv), K.lt.le(U32.to_nat(Md.Cap(most)), Nms.n65536(), hmost), K.lt.not(Nat.add(pv, xv), Nms.n65536(), hsum_ge)))
  (False{}, (False{}, (Unit{}, (Own.grants.kept.same(Sp.grants(io)),
    (Own.open.grew.own(Sp.grants(io), pv, xv, most, Own.most.host(most, hmost), False{}, Own.open.grew.no_le(Sp.grants(io), pv, xv, Md.Cap(most), hgt)),
    step.weaken(ru, 8n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
      m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
      step.mapP(ru, 8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
        m2 => Own.SameSizes(m, m2),
        m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
        +m2 => +hss =>
          (Own.size.bound.same(m, m2, Own.Gb.buf(fl), most, Own.gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, Own.bound.own(most, Own.most.host(most, hmost), q, hqm))))), Own.gb.same_sizes.ob(fl, m, m2, hss)),
        grow.big_sum.gen(ru, U32.mul(U32.from_nat(q), 16384), n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), Own.Gb.pn(fl), Own.Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
          Own.gb.p.ep(fl), Own.gb.p.may(two, fl), Own.gb.q.ge6(fl), Own.gb.q.lt64(fl), Own.gb.q.fits(fl), hpv_lt, hx_lt, hsum_ge, hgs, hdt, ht_hi0, hsp, hQ, hi5,
          Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat,
          +m1 => hi1 => Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1))))))))

def grow.gen.dispatch(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Own.Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  decision: Own.Growth<xv, Own.Gb.pg(fl, ws, pg), q, Sp.grants(io), Md.Cap(most)>,
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), Own.Gb.buf(fl), Own.Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match decision:
    case Own.Growth.large{+hx_ge}:
      grow.gen.large(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, hle_pq, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1, hx_ge)
    case Own.Growth.overflow{+hx_lt, +hsum_ge}:
      grow.gen.over(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, hle_pq, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1, hx_lt, hsum_ge)
    case Own.Growth.cached{+hge_cached}:
      +pv = Own.Gb.pg(fl, ws, pg)
      +hszb = K.p2.fst({W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hle_sum_q = K.lt.not(q, Nat.add(pv, xv), hge_cached)
      +hle_most : Li.Le(Nat.add(xv, pv), U32.to_nat(Md.Cap(most))) =
        (%K.add.comm(pv, xv) : Li.Le(_, U32.to_nat(Md.Cap(most))); K.le.trans(Nat.add(pv, xv), q, U32.to_nat(Md.Cap(most)), hle_sum_q, hqm))
      (True{}, (False{}, ((%Md.max.host(most, Own.most.host(most, hmost)) : Li.Le(Nat.add(xv, pv), _); hle_most), (Own.grants.kept.same(Sp.grants(io)),
        (Own.open.grew.own(Sp.grants(io), pv, xv, most, Own.most.host(most, hmost), True{}, Own.open.grew.yes(Sp.grants(io), pv, xv, Md.Cap(most))),
        step.weaken(ru, 14n, Nms.n23(), n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
          m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(ru, 14n, n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
            m2 => Own.SameSizes(m, m2),
            m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (Own.size.bound.same(m, m2, Own.Gb.buf(fl), most, Own.gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, Own.bound.own(most, Own.most.host(most, hmost), q, hqm))))), Own.gb.same_sizes.ob(fl, m, m2, hss)),
            grow.gen.cached(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry,
              hex, hlt_q, hle_sum_q, hw, hgs, hdt, ht_hi0, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))
    case Own.Growth.asked{+hlt_qsum, +hsum_lt, +q2, +hle_qq2, +hq2_m, +hlt_q2, +eq2, True{}, +hlt_fail}:
      +pv = Own.Gb.pg(fl, ws, pg)
      (False{}, (True{}, (Unit{}, (Own.grants.kept.rest(Sp.grants(io)),
        (Own.open.grew.own(Sp.grants(io), pv, xv, most, Own.most.host(most, hmost), False{}, Own.open.grew.host_fail(Sp.grants(io), pv, xv, q, q2, Md.Cap(most), hmost, hqm, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2)),
        step.weaken(ru, Nms.n19(), Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
          m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(ru, Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m2 => K.P2({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hp =>
              ((q2, (K.p2.fst({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q2, Own.bound.own(most, Own.most.host(most, hmost), q2, hq2_m)))),
               K.p2.snd({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
            grow.gen.host_fail(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, pv, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, hlt_q, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, 
              host.own(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pv, xv), q, q2, t, acc, Sp.Streams{Sp.grants(io), Sp.inputs(io), Sp.replies(io)}, most, dry, Own.most.host(most, hmost), hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hw, hgs,
                Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}),
                Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==}), hsp), 
              +m1 => hi1 => Own.gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1))))))))
    case Own.Growth.asked{+hlt_qsum, +hsum_lt, +q2, +hle_qq2, +hq2_m, +hlt_q2, +eq2, False{}, +hge_ok}:
      +pv = Own.Gb.pg(fl, ws, pg)
      +hle_sum_q2 = K.lt.not(q2, Nat.add(pv, xv), hge_ok)
      +hle_most : Li.Le(Nat.add(xv, pv), U32.to_nat(Md.Cap(most))) =
        (%K.add.comm(pv, xv) : Li.Le(_, U32.to_nat(Md.Cap(most))); K.le.trans(Nat.add(pv, xv), q2, U32.to_nat(Md.Cap(most)), hle_sum_q2, hq2_m))
      (True{}, (True{}, ((%Md.max.host(most, Own.most.host(most, hmost)) : Li.Le(Nat.add(xv, pv), _); hle_most), (Own.grants.kept.rest(Sp.grants(io)),
        (Own.open.grew.own(Sp.grants(io), pv, xv, most, Own.most.host(most, hmost), True{}, Own.open.grew.yes(Sp.grants(io), pv, xv, Md.Cap(most))),
        step.mapP(ru, Nms.n23(), n, top, two, Own.Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
          m2 => K.P2({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
          m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
          +m2 => +hp =>
            ((q2, (K.p2.fst({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q2, Own.bound.own(most, Own.most.host(most, hmost), q2, hq2_m)))),
             K.p2.snd({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
          grow.gen.host_ok(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, Own.most.host(most, hmost),
            hex, hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hle_sum_q2, eq2, hw, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1)))))))

def grow.gen.own(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Own.Dry(fl, n, most),
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  hc: St.Counts(True{}, m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg)),
  hq_most: @+q: Nat -> {W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, Nms.n65536()) == True{} : Bool} -> Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+hle_pq, (+hlt_q, (+hsz, (_, hq))))) = hc
  +hqm = hq_most(q)(hsz)(hlt_q)
  grow.gen.dispatch(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, dry,
    hex, hfx, hle_pq, hlt_q, Own.growth(xv, Own.Gb.pg(fl, ws, pg), q, Sp.grants(io), Md.Cap(most), hmost, hqm), hw, hgs, hdt, ht_hi, hsp, hmost, hqm, (hsz, hq), hi5, hb, hat, hx0, hx1)

def grow.gen.lane(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool}, +some: {Nat.is_lt(0n, xv) == True{} : Bool},
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsz: {W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, hq: W.Holds(m, 0, St.At(Own.Gb.qn(fl)), U32.from_nat(0n), 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  small: Bool, +e: {Nat.is_lt(xv, Nms.n65536()) == small : Bool}) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match hq hb hat hx0 hx1 small e:
    case _ +hb0 hat0 hx00 _ False{} +e0:
      +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
      (False{}, (False{}, (Unit{}, (Own.grants.kept.same(Sp.grants(io)), (Own.open.grew.lane(Sp.grants(io), Own.Gb.pg(fl, ws, pg), xv, most, hm),
        step.weaken(ru, 4n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(ru, 4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => Own.SameSizes(m, m2), m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hss => (Own.size.bound.same(m, m2, Own.Gb.buf(fl), most, Own.gb.same_sizes.b(fl, m, m2, hss), (q, (hsz, (hlt_q, Own.bound.lane(most, hm, q))))), Own.gb.same_sizes.ob(fl, m, m2, hss)),
            grow.big_x.gen(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Own.Gb.buf(fl), Own.Gb.p(fl), Own.Gb.q(fl), x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
              hfx, e0, (hgs, (hvs, hsp)), hi5, Own.gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0), hat0, hx00))))))))
    case hq0 +hb0 hat0 hx00 hx10 True{} +e0:
      (False{}, (True{}, (Unit{}, (Own.grants.kept.rest(Sp.grants(io)), (Own.open.grew.lane(Sp.grants(io), Own.Gb.pg(fl, ws, pg), xv, most, hm),
        step.weaken(ru, Nms.n19(), Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(ru, Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m2 => K.P2({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}), m2 => K.P2(Own.SizeBound(m2, Own.Gb.buf(fl), most), {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hp => ((q, (K.p2.fst({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q, Own.bound.lane(most, hm, q)))),
              K.p2.snd({W.Size(m2, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Own.Gb.obuf(fl)) == W.Size(m, Own.Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
            grow.gen.host_fail(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 0n, 0n, 0n, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q), 16384), x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, Own.dry.none(fl, n, most, hm),
              {==}, some, e0, {==}, some, hgs, hdt, ht_hi, hsp, (hsz, hq0), hi5, hb0, hat0,
              host.lane(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, U32.mul(U32.from_nat(q), 16384), t, acc, Sp.Streams{Sp.grants(io), Sp.inputs(io), Sp.replies(io)}, most, hm, hw, hgs,
                Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}),
                Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==}), hsp),
              +m1 => hi1 => Own.shown.none(Re.Nums.has_host(n), hw, m1, Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), Own.counts.p(Re.Nums.has_host(n), m1, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), Own.gb.inv.counts(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))),
              hx00, hx10))))))))

def grow.gen.none(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool}, +some: {Nat.is_lt(0n, xv) == True{} : Bool},
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hc: Sigma<&2, &2, Nat, q => K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, K.P2({W.Size(m, Own.Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(1n+Own.Gb.pn(fl)), 0, 0)))>,
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+lt, (+sz, hq))) = hc
  grow.gen.lane(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hm, hw, some, hfx, hgs, hdt, ht_hi, hsp, lt, sz, (%Own.gb.pq(fl) : W.Holds(m, 0, St.At(_), 0, 0); hq), hi5, hb, hat, hx0, hx1, Nat.is_lt(xv, Nms.n65536()), {==})

def Look(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Sigma<&2, &1, Nat, q2 => Sigma<&2, &1, Nat, k => K.P2(K.P2(L.Le(k, 1n), Own.Grown(q, q2, most)), K.P2(Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2), Own.Seen(c, m, u, q, q2))) &
    Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most)>>>

def look.by(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +le_p: Li.Le(pg, q), +k: Nat, +hk: L.Le(k, 1n), +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +lw: Lo.Lows(ws1, m, m1), +hi1: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ1: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1), +u: Mm.Buffers,
  tk: Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most),
  g: Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), Own.Gift(m1, u, q, q2))>) -> Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, (+gr, +gi)) = g
  +f = Own.gift.found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m1, u, q, q2, most, hw, hgs, hdt, ht_hi, hsp, le_p, gr, hi1, hlt1, hQ1, gi)
  (u, (q2, (k, (((hk, gr), ((keep.of(m, u, Kq.trans(u, m1, m, gift.keep(two, m1, u, q, q2, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), gi), Kq.low(ws1, m, m1, lw))), Own.found.low(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, m1, u, q2, ws1, lw, f)), (ws1, (m1, (lw, gi))))), tk))))

def look.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +k: Nat, +hk: L.Le(k, 1n), +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +lw: Lo.Lows(ws1, m, m1), +hi1: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ1: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1), +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  h: Qr.Looked(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, b, ts, gs_h, xs, qs, most)) -> Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+u, (mo, (_, tk))) = h
  look.by(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, le_p, k, hk, m1, ws1, lw, hi1, hlt1, hQ1, u, tk,
    Own.gift.more(m1, u, Own.calm.big(m1, two, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1))), q, most, hmost, hqm, hlt_q,
      K.p2.fst({W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ1), mo))

def look.woke(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m),
  woke: Hsq.Woke5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sp.Streams{gs_h, xs, qs}, most)) -> Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +hroom = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi)
  +hfit = Fr.room.fits(m, top, Nat.add(t, fp), hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, t, hsp, ht1)))
  +ge6 = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(Fr.Depth(cs), top, bank), Unit{}), {==})
  +hQ1 = Own.holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws1, m, m1, 1, Nms.n17(), q, lw, {==}, {==}, hQ)
  look.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, k, hk, m1, ws1, lw,
    (Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi), r5_1), Own.holds.low.ctl(ws1, m, m1, Nat.add(t, fp), lv, 0, lw, ge6, hfit, hlt), hQ1, left, b, ts,
    Qr.looks(ru, Sure.Steps(ru, k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, b, ts, gs_h, xs, qs, most, hup, Own.told(m1, q, hlt_q, hQ1)))

def look(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+hi, r5) = hi5
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  look.woke(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi, hlt, hQ,
    Hsq.wake5(ru, c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), r5,
      Fr.fp.ne0(m, Fr.Depth(cs), top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), hsp, htop), hat))

def gift.lt.at(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Own.Grown(q, q2, most), sn: Own.Seen(c, m, u, q, q2),
  tk: Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3k, (+s3c, (+s2, (+sz, (+hi, (+hl, +hQ)))))) = f
  +s3 : Kq.Same3(m, u) = (s3c, s3k)
  +pc2 = Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off)
  (q2, (gr, (1n+k, (u, (hk, (s3, (s2, (hi, (((hl, hQ), sz),
    %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) : Aw.At(_, u, pc2, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs);
        tk(False{})(pc2)(U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(u)(lt.turn.q(ru, False{}, neg, U32.from_nat(q2), lv, off, 0, u, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, fins(u)(q2)(s3)(K.p2.snd({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ))(hl)))(Unit{}))))))))))

def gift.lt.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0), h: Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.lt.at(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, neg, off, fins, u, q2, k, hk, gr, sn, tk, f)

def gift.lt(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.lt.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, neg, off, fins, look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

def gift.sub.at(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Own.Grown(q, q2, most), sn: Own.Seen(c, m, u, q, q2),
  tk: Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3k, (+s3c, (+s2, (+sz, (+hi, (+hl, +hQ)))))) = f
  +s3 : Kq.Same3(m, u) = (s3c, s3k)
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +st = Nat.add(t, fp)
  +st1 = Nat.add(1n+t, fp)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht1_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hdt, Unit{}), {==})
  +hr1 = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u, hi)
  +end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, t, hsp, ht1)) : Li.Le(1n+st, Fr.Frame.end(top))}
  +end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
  +diff = U32.sub(lv, U32.from_nat(q2))
  step.sub.put(ru, False{}, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1n+t, lv, U32.from_nat(q2), u, pc, acc, (hgs, (ht1_lo, (ht_hi, hsp))), hi, fins(u)(q2)(s3)(K.p2.snd({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ))(hl),
    Fr.room.can(u, top, st1, diff, 0, hr1, end_t1), Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>,
    +m2 => +s3_2 => +s2_2 => +hi2 => +hp => turn =>
      +all = Own.sub.q.holds(U32.mul(U32.from_nat(q2), 16384), u, u, st, st1, lv, diff, m2, 1, Nms.n17(), q2, Fr.room.fits(u, top, st, hr1, end_t), Fr.room.fits(u, top, st1, hr1, end_t1), {==},
        K.lt.ne(st, st1, K.le.lt(st, st1, K.le.refl(1n+st))), Own.ne.below64(Nms.n17(), 1n+t, fp, {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank)), hl, hQ, Own.same_sizes.refl(u), hp)
      (q2, (gr, (1n+k, (m2, (hk, (Kq.trans(m2, u, m, s3_2, s3), (Bf.same2.trans(m, u, m2, s2, s2_2), (hi2,
        ((K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), diff, 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), Own.SameSizes(u, m2), all), Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(u, 2), W.Size(m, 2), Own.same_sizes.e2(u, m2, K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), diff, 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), Own.SameSizes(u, m2), all)), sz)),
        %Equal.sym(Md.Cfg, Sure.Steps(ru, 1n+k, c, most), Sure.Step(ru, Sure.Steps(ru, k, c, most), most), Spq.steps.succ(ru, k, c, most)) : Aw.At(_, m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs);
        tk(False{})(U32.add(pc, 4))(U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(m2)(turn)(Unit{})))))))))))

def gift.sub.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0), h: Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.sub.at(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, fins, u, q2, k, hk, gr, sn, tk, f)

def gift.sub(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fins: @+u: Mm.Buffers -> @+q2: Nat -> Kq.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.sub.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, fins, look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

def ask.turn(+ru: Qr.Rule, +need: U32, +u: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +ins: Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0),
  +hw1: {Me.Write(u, 0, 3, 1) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hw2: {Me.Write(m2, 0, 4, need) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw3: {Me.Write(m3, 0, 0, 4) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  Qr.Turns.pages(ru, two, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, m4):
  (Qr.fine.pages(ru, 70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, ins, ({==}, {==})), Pa.does_none(70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, 4, 1, 0, fp, m4, Qr.pages.plain(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0, ins), Pa.changes_host(two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, m2, m3, m4, hw1, hw2, hw3), ({==}, {==})))

def ask.turn.dry(+ru: Qr.Rule, +need: U32, +u: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +ins: Mt.Ins.arrays(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0),
  +hw1: {Me.Write(u, 0, 3, 1) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hw2: {Me.Write(m2, 0, 4, need) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw3: {Me.Write(m3, 0, 0, 4) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  Qr.Turns.arrays(ru, two, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, m4):
  (Qr.fine.arrays(ru, 70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, ins, ({==}, {==})), Aa.does_none(70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, 4, 1, 0, fp, m4, Qr.arrays.plain(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0, ins), Aa.changes_host(two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, m2, m3, m4, hw1, hw2, hw3), ({==}, {==})))

def ask.served(+ru: Qr.Rule, +c: Md.Cfg, +u: Mm.Buffers, +k: Nat, +hk: L.Le(k, 1n), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +need: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  tk: Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, fp, alt, sp, acc, u, gs_h, xs, qs, most), +ins: K.P2(Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0)), +r5_1: Ov.Reads(u, 0, 5, 0), h: Aw.Calm(u, two), +nz: Ov.Yes(U32.is_ne(fp, 0))) ->
  Hsq.HostServed(ru, c, u, pc, fp, alt, sp, two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most):
  (+g1, (_, (+one1, +r4_1))) = h
  +m2 = Sv.Spirv.with_control(u, 3, 1)
  +hw1 = Lo.wrote(u, 3, 1, g1, {==})
  +g2 = Lo.big.move(u, m2, g1, W.size(u, 0, 3, 1, m2, 0, hw1))
  +m3 = Sv.Spirv.with_control(m2, 4, need)
  +hw2 = Lo.wrote(m2, 4, need, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 4, need, m3, 0, hw2))
  +m4 = Sv.Spirv.with_control(m3, 0, 4)
  +hw3 = Lo.wrote(m3, 0, 4, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 0, 4, m4, 0, hw3))
  +l14 : Lo.Lows([Lo.Low{3, 1}, Lo.Low{4, need}, Lo.Low{0, 4}], u, m4) = (m2, ({==}, (hw1, (m3, ({==}, (hw2, (m4, ({==}, (hw3, {==})))))))))
  +one4 = Ov.stays(m3, 0, 4, m4, 1, 0, hw3, {==}, Ov.stays(m2, 4, need, m3, 1, 0, hw2, {==}, Ov.stays(u, 3, 1, m2, 1, 0, hw1, {==}, one1)))
  +r5_4 = Ov.stays(m3, 0, 4, m4, 5, 0, hw3, {==}, Ov.stays(m2, 4, need, m3, 5, 0, hw2, {==}, Ov.stays(u, 3, 1, m2, 5, 0, hw1, {==}, r5_1)))
  +r4_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, 4), Me.Read(u, 3, 4), Some{two}, Lo.other([Lo.Low{3, 1}, Lo.Low{4, need}, Lo.Low{0, 4}], u, m4, 3, 4, l14, {==}), r4_1)
  +r0_4 = W.there(m3, 0, 0, 4, m4, hw3)
  +r3_4 = Ov.stays(m3, 0, 4, m4, 3, 1, hw3, {==}, Ov.stays(m2, 4, need, m3, 3, 1, hw2, {==}, W.there(u, 0, 3, 1, m2, hw1)))
  +r4c_4 = Ov.stays(m3, 0, 4, m4, 4, need, hw3, {==}, W.there(m2, 0, 4, need, m3, hw2))
  Hsq.host.serve.over(ru, c, u, u, Nil{}, k, pc, fp, alt, sp, two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most, hk, {==}, m4, l14, g4, one4, r5_4, r4_4, r0_4, r3_4, r4c_4,
    tk(True{})(U32.add(pc, 4))(fp)(alt)(sp)(acc)(m4)(ask.turn(ru, need, u, two, pc, fp, alt, sp, acc, m2, m3, m4, K.p2.fst(Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0), ins), hw1, hw2, hw3))(ask.turn.dry(ru, need, u, two, pc, fp, alt, sp, acc, m2, m3, m4, K.p2.snd(Mt.Ins.pages(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), u, pc, fp, 70, 0, 4, 1, 0, need, 0), ins), hw1, hw2, hw3)), Qr.asked.pages(fp, 1, nz, {==}))

def step.from(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +bound: Nat, +t: Nat, +lv: U32, +q3: Nat, +c: Md.Cfg, +m: Mm.Buffers, +u: Mm.Buffers, +pc2: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +s3: Kq.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  st: StepP(ru, bound, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, u, pc2, acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(u, 2) : Maybe<&2, U32>}))) -> StepP(ru, bound, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, pc2, acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (+k, (+m2, (hk, (s3_2, (s2_2, (hi, ((hp, sz2), hat))))))) = st
  (k, (m2, (hk, (Kq.trans(m2, u, m, s3_2, s3), (Bf.same2.trans(m, u, m2, s2, s2_2), (hi, ((hp, Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(u, 2), W.Size(m, 2), sz2, sz)), hat)))))))

def gift.served(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +need: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +le_p: Li.Le(pg, q), fq: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2),
  +u: Mm.Buffers, +q2: Nat, gr: Own.Grown(q, q2, most), +s3: Kq.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>}, +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), hl: W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, u),
  hs: Hsq.HostServed(ru, c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most), sp: K.P2(Aw.Calm(u, two), K.P2(Ov.Reads(u, 0, 5, 0), Own.Gb.Mid(False{}, n, top, ws, gs, pg, vs, cs, bank, u))),
  g: Sigma<&2, &2, Nat, q3 => K.P2({Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q2), need, Md.Cap(most)) == U32.from_nat(q3) : U32}, K.P2(Li.Le(q2, q3), K.P2(Li.Le(q3, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q3, Nms.n65536()) == True{} : Bool})))>) -> Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+le, (_, +lt)) = gr
  (_, (_, +mid)) = sp
  (+q3, (+eg, (+le3, (+hm3, +lt3)))) = g
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +fq2 = Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), lt))
  +fq3 = Wr.lt.fits.of(Nms.n16(), q3, K.lt.le(q3, Q.times2(Nms.n16(), 1n), lt3))
  +le_p2 = K.le.trans(pg, q, q2, le_p, le)
  +eq : {U32.from_nat(q3) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.div(U32.mul(U32.from_nat(q2), 16384), 16384), need, Md.Cap(most)) : U32} =
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q2), 16384), 16384), U32.from_nat(q2), Own.div.mul.page(q2, fq2)) : {U32.from_nat(q3) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, need, Md.Cap(most)) : U32};
     Equal.sym(U32, Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q2), need, Md.Cap(most)), U32.from_nat(q3), eg))
  +nz = Fr.fp.ne0(u, Fr.Depth(cs), top, bank, Own.gb.mid.room(False{}, n, top, ws, gs, pg, vs, cs, bank, u, mid), hsp, htop)
  (q3, ((K.le.trans(q, q2, q3, le, le3), (hm3, lt3)),
    step.from(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 5n, t, lv, q3, c, m, u, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, s3, s2, sz,
      step.host.grow.gen.of(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, q3, t, lv, De.Pack(58, 3, 1, 0), 2, c, u, pc, acc, Sp.Streams{gs_h, xs, qs}, most, le_p2, le3, lt3, Own.mul16384.le(q2, q3, le3, fq3), hw, hgs, hvs, ht1, hsp,
        Own.gb.inv.holds_p(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, u, hw, hi5), mid, hl, +m1 => s3_1 => r4 => r5 => fq(m1)(Kq.trans(m1, u, m, s3_1, s3))(q3)(r4)(r5),
        serve.grow.con(ru, c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 1, need, U32.mul(U32.from_nat(q2), 16384), U32.from_nat(q3), Sp.Streams{gs_h, xs, qs}, most, hm, {==}, {==}, {==}, K.p2.fst({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ), eq, nz, hs)))))

def gift.ask.on(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +need: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fq: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2),
  +u: Mm.Buffers, +q2: Nat, +gr: Own.Grown(q, q2, most), +s3: Kq.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>}, +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), hl: W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, u),
  hs: Hsq.HostServed(ru, c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most)) -> Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  +g2 = K.p2.snd(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}), gr)
  gift.served(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, need, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, le_p, fq, u, q2, gr, s3, s2, sz, hi5, hl, hQ, hs, Own.gb.inv5.split(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, u, hi5),
    Own.grown.any(Sv.Spirv.answer(gs_h), q2, need, Md.Cap(most), hmost, K.p2.fst(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, g2), K.p2.snd(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, g2),
      Nat.is_lt(U32.to_nat(need), Nms.n65536()), {==}))

def gift.ask.at(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +need: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fh: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hr: Fr.Room(m, top), hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Own.Grown(q, q2, most), sn: Own.Seen(c, m, u, q, q2),
  tk: Qr.Takes(ru, Sure.Steps(ru, k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3k, (+s3c, (+s2, (+sz, (+hi, (+hl, +hQ)))))) = f
  +s3 : Kq.Same3(m, u) = (s3c, s3k)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  gift.ask.on(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, need, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, le_p, fq, u, q2, gr, s3, s2, sz, hi, hl, hQ,
    ask.served(ru, c, u, k, hk, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, need, gs_h, xs, qs, most, tk, fh(u)(s3)(Own.seen.hold(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, c, m, u, q, q2, need, ht_hi, hsp, hr, sn, hneed)),
      K.p2.snd(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), Ov.Reads(u, 0, 5, 0), hi), Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), Ov.Reads(u, 0, 5, 0), hi)), Fr.fp.ne0(m, Fr.Depth(cs), top, bank, hr, hsp, htop)))

def gift.ask.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +need: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fh: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hr: Fr.Room(m, top), hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), h: Look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.ask.at(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, need, hm, hmost, le_p, fh, fq, hr, hneed, u, q2, k, hk, gr, sn, tk, f)

def gift.ask(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), +need: U32, fh: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Mt.Ins.pages(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Mt.Ins.arrays(two, Qr.Rule.zo(ru), m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Kq.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> Mt.Ins.answer(two, Qr.Rule.zo(ru), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.ask.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, need, hm, hmost, le_p, fh, fq, Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5), hneed, look(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

def Res(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +bound: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Bool, grew => Sigma<&2, &2, Bool, asked => K.P2(Bool.pick(Data, grew, Li.Le(sum, U32.to_nat(Md.Cap(most))), Unit),
    StepP(ru, bound, n, top, two, Bool.pick(Nt.State, grew, Own.Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>>

def res.lift(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +b1: Nat, +b2: Nat, +bt: Nat, +hle: Li.Le(Nat.add(b1, b2), bt), +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, b1), +s3: Kq.Same3(m, m1), +s2: Bf.SameBuf2(m, m1), +sz: {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  r: Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b2, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, bt, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  +s2_ = Bool.pick(Nt.State, grew, Own.Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok})
  +vs2 = Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{}))
  +io2 : Sp.Streams = Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}
  (grew, (asked, (le, step.weaken(ru, Nat.add(b1, b2), bt, n, top, two, s2_, vs2, cs, bank, c, m, U32.add(pc, 48), acc, io2, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), hle,
    step.mapP(ru, Nat.add(b1, b2), n, top, two, s2_, vs2, cs, bank, c, m, U32.add(pc, 48), acc, io2, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}), m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
      +m2 => +h => (K.p2.fst(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, h), Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), K.p2.snd(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, h), sz)),
      step.trans.fin(ru, b1, b2, n, top, two, s2_, vs2, cs, bank, c, m, m1, k1, U32.add(pc, 48), acc, io2, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}), hk1, s3, s2, st))))))

def stage.yes(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), +le_sum: Li.Le(sum, q), hat: Aw.At(c, m, Own.pc.step(8n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hpv_lt = K.le.lt(pg, Nms.n65536(), K.le.trans(1n+pg, 1n+q, Nms.n65536(), le_p, K.lt.le(q, Nms.n65536(), hlt_q)))
  +hpv_fit = N.fits.more(Nms.n16(), Nms.n16(), pg, Wr.lt.fits.of(Nms.n16(), pg, K.lt.le(pg, Q.times2(Nms.n16(), 1n), hpv_lt)))
  +hb7 = Own.tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = Own.tail.s78(16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  +epc_end : {U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(Own.pc.step(10n, pc), 8), Own.pc.step(12n, pc), U32.add(pc, 48), Own.pc.jump(10n, 12n, 8n, pc, {==}), Own.pc.step.add(12n, pc))
  (True{}, (asked, (K.le.trans(sum, q, U32.to_nat(Md.Cap(most)), le_sum, hqm),
    step.mapP(ru, 6n, n, top, two, Own.Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => Own.SameSizes(m, m2), m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), +m2 => +ss => ((q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Own.same_sizes.e1(m, m2, ss), K.p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ)), (hlt_q, Own.bound.own(most, hm, q, hqm)))), Own.same_sizes.e2(m, m2, ss)),
      step.pc(ru, 6n, n, top, two, Own.Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(U32.add(U32.add(Own.pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => Own.SameSizes(m, m2), epc_end,
        exec.yes.gen(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c, m, Own.pc.step(8n, pc), U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, Unit{}, le_sum, hlt_q, hpv_fit, hw, hgs, hdt, ht1, hsp, hlt, hQ, hi5, hb8, hat))))))

def stage.no(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), hat: Aw.At(c, m, Own.pc.step(11n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  +hvs1 = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hb7 = Own.tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = Own.tail.s711(16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  (False{}, (asked, (Unit{}, step.weaken(ru, 2n, 6n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
    step.mapP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => Own.SameSizes(m, m2), m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), +m2 => +ss => ((q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Own.same_sizes.e1(m, m2, ss), K.p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ)), (hlt_q, Own.bound.own(most, hm, q, hqm)))), Own.same_sizes.e2(m, m2, ss)),
      step.pc(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, Own.pc.step(12n, pc), U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => Own.SameSizes(m, m2), Own.pc.step.add(12n, pc),
        exec.no(ru, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, rxs, c, m, Own.pc.step(11n, pc), U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0), 0), 0), 0), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, (hgs, (hvs1, hsp)), hi5, hb11, hat)))))))

def stage.last.at(+ru: Qr.Rule, b: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), +e: {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == b : Bool}, hat: Aw.At(c, m, Ts.Next(True{}, b, Own.pc.step(7n, pc), 16), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  match b e hat:
    case True{} _ hat0:
      stage.no(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, (%Own.pc.jump(7n, 11n, Nms.n16(), pc, {==}) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs); hat0))
    case False{} +e0 hat0:
      stage.yes(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, Own.enough(q, sum, hlt_q, hsum, e0), hat0)

def stage.last.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Own.pc.step(7n, pc), 16), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 8n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 6n, 8n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.last.at(ru, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3, hb3), {==}, hat1))

def stage.last(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), hat: Aw.At(c, m, Own.pc.step(7n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 8n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  +hb7 = Own.tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  stage.last.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, le_p, hb3,
    gift.lt(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, Own.pc.step(7n, pc), acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, True{}, 16,
      +u => +q2 => +s3 => hq => hl => dec.ins7.q(ru, two, False{}, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, Own.pc.step(7n, pc), U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), okt, Kq.block(Own.GrowTail7(16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, Own.pc.step(7n, pc), U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), s3, hb7), hq, hl),
      hi5, hlt, hQ, hat))

def stage.ask.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q3 => K.P2(Own.Grown(q, q3, most), StepP(ru, 5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(Own.pc.step(5n, pc), 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 13n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 5n, 8n, 13n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.last(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, True{}, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3, hb3), hat1))

def stage.ask(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +need: U32, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), +hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), hat: Aw.At(c, m, Own.pc.step(5n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 13n, c, m, pc, acc, gs_h, xs, qs, most):
  +hb5 = Own.tail.any45(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, Own.pc.step(4n, pc), U32.add(kc3, 0), Own.tail.any34(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, Own.pc.step(3n, pc), kc3, hb3))
  +hb6 = Own.tail.any56(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, Own.pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), hb5)
  +hroom = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, 1n+t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht_hi)
  stage.ask.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.ask(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, Own.pc.step(5n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, need,
      +u => +s3 => hn => dec.ins5.both(ru, two, n, top, cs, bank, 1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, need, u, Own.pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), okt, Kq.block(Own.GrowTail5(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, Own.pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), s3, hb5), hn),
      +u => +s3 => +q3 => r4 => r5 => dec.ins6(ru, two, n, top, cs, bank, 16, 17, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(q3), u, Own.pc.step(6n, pc), U32.add(U32.add(U32.add(kc3, 0), 0), 2), Kq.block(Own.GrowTail6(16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, Own.pc.step(6n, pc), U32.add(U32.add(U32.add(kc3, 0), 0), 2), s3, hb6), r4, r5),
      hneed, hi5, hlt, hQ, hat))

def stage.sub.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(Own.pc.step(4n, pc), 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(U32.from_nat(sum), U32.from_nat(q2)), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, (+hn1, +hQ1)), +sz), hat1))))))))) = r
  res.lift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 13n, 15n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.ask(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, U32.sub(U32.from_nat(sum), U32.from_nat(q2)), q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3, hb3), hn1, hat1))

def stage.sub(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), hat: Aw.At(c, m, Own.pc.step(4n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  +hb4 = Own.tail.any34(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, Own.pc.step(3n, pc), kc3, hb3)
  stage.sub.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.sub(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, Own.pc.step(4n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p,
      +u => +q2 => +s3 => hq => hl => dec.ins4.q(ru, two, False{}, n, top, cs, bank, q2, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, Own.pc.step(4n, pc), U32.add(kc3, 0), okt, Kq.block(Own.GrowTail4(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, Own.pc.step(4n, pc), U32.add(kc3, 0), s3, hb4), hl, hq),
      hi5, hlt, hQ, hat))

def res.more(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +b1: Nat, +b2: Nat, +hle: Li.Le(b1, b2), +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, r: Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b1, c, m, pc, acc, gs_h, xs, qs, most)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b2, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  (grew, (asked, (le, step.weaken(ru, b1, b2, n, top, two, Bool.pick(Nt.State, grew, Own.Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), hle, st))))

def stage.first.at(+ru: Qr.Rule, b: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), +e: {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == b : Bool}, hat: Aw.At(c, m, Ts.Next(False{}, b, Own.pc.step(3n, pc), 20), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  match b e hat:
    case True{} _ hat0:
      stage.sub(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, hat0)
    case False{} +e0 hat0:
      res.more(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, 15n, {==}, c, m, pc, acc, gs_h, xs, qs, most, stage.yes(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, False{}, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, Own.enough(q, sum, hlt_q, hsum, e0), (%Own.pc.jump(3n, 8n, Nms.n20(), pc, {==}) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs); hat0)))

def stage.first.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Own.Grown(q, q2, most), StepP(ru, 2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Own.pc.step(3n, pc), 20), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 17n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 15n, 17n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.first.at(ru, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3, hb3), {==}, hat1))

def stage.first(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), hat: Aw.At(c, m, Own.pc.step(3n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 17n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = Own.inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  stage.first.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.lt(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, Own.pc.step(3n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, False{}, 20,
      +u => +q2 => +s3 => hq => hl => dec.ins3.q(ru, two, False{}, n, top, cs, bank, q2, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, Own.pc.step(3n, pc), kc3, okt, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, Own.pc.step(3n, pc), kc3, s3, hb3), hq, hl),
      hi5, hlt, hQ, hat))

def stage.all.go(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hb3: Bl.Block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, Own.pc.step(3n, pc), kc3), r: StepP(ru, 6n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Own.pc.step(3n, pc), acc, Sp.Streams{gs_h, xs, qs}, most, m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1)), Own.SameSizes(m, m1)))) -> Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, Nms.n23(), c, m, pc, acc, gs_h, xs, qs, most):
  (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +ss), hat1))))))) = r
  +sz = Own.same_sizes.e2(m, m1, ss)
  res.lift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, 17n, Nms.n23(), {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.first(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(ru, k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, hqm, hlt_q, le_p, hi1, hl1, hQ1, Kq.block(Own.GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, Own.pc.step(3n, pc), kc3, s3, hb3), hat1))

def gift.result(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, r: Res(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pg, xv), Nms.n23(), c, m, pc, acc, gs_h, xs, qs, most)) ->
  GrowGenResult(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  (grew, (asked, (Own.gift.most(grew, pg, xv, most, hm, le), (Own.gift.kept(asked, gs_h), (Own.open.grew.gives(gs_h, pg, xv, most, gv, grew),
    (%K.add.comm(pg, xv) : StepP(ru, Nms.n23(), n, top, two, Bool.pick(Nt.State, grew, Own.Gb.st(False{}, ws, gs, pg, cap, ok, _), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(Own.SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})); st))))))

def grow.gift.at(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool}, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hQ: Own.HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(False{}), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc), hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  bx: Bool, +ex: {Nat.is_lt(xv, Nms.n65536()) == bx : Bool}, bs: Bool, +es: {Nat.is_lt(Nat.add(pg, xv), Nms.n65536()) == bs : Bool}) -> GrowGenResult(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match hat hx0 hx1 bx ex bs es:
    case hat0 hx00 hx10 False{} e0 _ _:
      grow.gen.large(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Unit{}, hfx, le_p, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat0, hx00, hx10, e0)
    case hat0 hx00 hx10 True{} e0 False{} e1:
      grow.gen.over(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Unit{}, hfx, le_p, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat0, hx00, hx10, e0, e1)
    case hat0 hx00 hx10 True{} _ True{} +e1:
      +sum = Nat.add(pg, xv)
      +kc1 = Own.Kc1(x, pc, kc)
      +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, Own.pc.step(1n, pc)), 0)))))
      +hb0g = Own.gb.hb0(False{}, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb)
      +hb3 = Own.tail.s23(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, Own.tail.s12(1, 16, 17, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, Own.tail.s01(1, 16, 17, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)))
      +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
      +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      gift.result(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hm, gv,
        stage.all.go(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, U32.add(kc2, 2), c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, e1, q, le_p, hqm, hlt_q, hb3,
          exec.p012(ru, U32.mul(U32.from_nat(q), 16384), n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1, 16, 17, Nms.n16(), Nms.n17(), pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
            {==}, {==}, {==}, {==}, {==}, e1, (hgs, (ht_lo, (ht1, hsp))), hQ, hi5, hb0g, hat0, +m1 => hi1 => Own.gb.inv.holds_p(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx00, hx10)))

def grow.gift(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool}, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  hc: St.Counts(True{}, m, 1, Nms.n16(), pg), hq_most: @+q: Nat -> {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, Nms.n65536()) == True{} : Bool} -> Li.Le(q, U32.to_nat(Md.Cap(most))), +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(False{}), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc), hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) -> GrowGenResult(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+le_p, (+hlt_q, (+hsz, (_, +hq))))) = hc
  grow.gift.at(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hfx, hw, hgs, hdt, ht_hi, hsp, hm, gv, hmost, le_p, hlt_q, hq_most(q)(hsz)(hlt_q), (hsz, hq), hi5, hb, hat, hx0, hx1, Nat.is_lt(xv, Nms.n65536()), {==}, Nat.is_lt(Nat.add(pg, xv), Nms.n65536()), {==})

def grow.gen.host(+ru: Qr.Rule, b: Bool, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hc: St.Counts(Re.Nums.has_host(n), m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg)),
  +sb: Own.SizeBound(m, Own.Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +e: {(Bool.not(fl) && Md.Gives(most)) == b : Bool}) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match b fl hex hc sb hb hx0 hx1 e:
    case False{} +f hex0 +hc0 +sb0 hb0 hx00 hx10 +dry:
      grow.gen.own(ru, f, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Own.dry.own(f, n, most, hw, dry), hex0, hfx, hw, hgs, hdt, ht_hi, hsp, Own.most.nat(most, hm), St.counts.mine(Re.Nums.has_host(n), hw, m, Own.Gb.buf(f), Own.Gb.pn(f), Own.Gb.pg(f, ws, pg), hc0), +q => hsz => hlt => Own.size.bound.at(m, Own.Gb.buf(f), most, hm, q, sb0, hsz, hlt), hi5, hb0, hat, hx00, hx10)
    case True{} False{} _ +hc0 +sb0 hb0 hx00 hx10 +gv:
      grow.gift(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hfx, hw, hgs, hdt, ht_hi, hsp, hm, gv, Own.most.nat(most, hm), St.counts.mine(Re.Nums.has_host(n), hw, m, 1, Nms.n16(), pg, hc0), +q => hsz => hlt => Own.size.bound.at(m, Own.Gb.buf(False{}), most, hm, q, sb0, hsz, hlt), hi5, hb0, hat, hx00, hx10)
    case True{} True{} _ _ _ _ _ _ no:
      K.ff(GrowGenResult(ru, True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most), no)

def grow.gen.by(+ru: Qr.Rule, w: Bool, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hc: St.Counts(Re.Nums.has_host(n), m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg)),
  +sb: Own.SizeBound(m, Own.Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), +e: {Re.Nums.has_host(n) == w : Bool}) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match w hb hat hx0 hx1 e:
    case True{} hb0 hat0 hx00 hx10 +e0:
      +hm = Equal.trans(Bool, Md.Has.host(most), Re.Nums.has_host(n), True{}, tie, e0)
      grow.gen.host(ru, Bool.not(fl) && Md.Gives(most), fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, e0, hgs, hdt, ht_hi, hsp, hm, hc, sb, hi5, hb0, hat0, hx00, hx10, {==})
    case False{} hb0 hat0 hx00 hx10 +e0:
      grow.gen.none(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Equal.trans(Bool, Md.Has.host(most), Re.Nums.has_host(n), False{}, tie, e0), e0, (%e0 : {Bool.or(_, Nat.is_lt(0n, xv)) == True{} : Bool}; some), hfx, hgs, hdt, ht_hi, hsp,
        Own.counts.q(Re.Nums.has_host(n), e0, m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg), hc), hi5, hb0, hat0, hx00, hx10)

def grow.gen.of(+ru: Qr.Rule, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Own.Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hc: St.Counts(Re.Nums.has_host(n), m, Own.Gb.buf(fl), Own.Gb.pn(fl), Own.Gb.pg(fl, ws, pg)),
  +sb: Own.SizeBound(m, Own.Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(Own.Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(ru, fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  grow.gen.by(ru, Re.Nums.has_host(n), fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, tie, some, hgs, hdt, ht_hi, hsp, hc, sb, hi5, hb, hat, hx0, hx1, {==})

def grow.mem(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +sb: Own.SizeBound(m, 1, most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(1, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.gen.of(ru, False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    Unit{}, hfx, tie, some, hgs, hdt, ht_hi, hsp, Own.gb.inv.counts(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), sb, hi5,
    (%Own.gb.buf.mem() : Bl.Block(Own.Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb), hat, hx0, hx1)

def grow.flat(+ru: Qr.Rule, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +sb: Own.SizeBound(m, 2, most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Own.Out.xs(Cd.Grow.put(2, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(ru, x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(ru, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.gen.of(ru, True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hpg1, hfx, tie, some, hgs, hdt, ht_hi, hsp, Own.gb.inv.counts(True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), sb, hi5,
    (%Own.gb.buf.flat() : Bl.Block(Own.Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb), hat, hx0, hx1)
