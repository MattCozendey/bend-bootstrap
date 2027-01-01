import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ./frames.bend as Fr
import ../../Machine/proofs/host/rule.bend as Qr
import ../../Machine/proofs/host/sure.bend as Sl0
import ./step.bend as Own

# Generated from step.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def Advance(+ru: Qr.Rule, +two: U32, +pc: U32, +sp: Nat, +top: Nat, +bank: Bool, +acc: U32, +m: Mm.Buffers,
  +pc2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +depth = U32.from_nat(sp)
  Qr.Turns(ru, two, pc, fp, alt, depth, acc, m, False{}, pc2, fp, alt, depth, acc2, m2)

def WokeCalm(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Own.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Own.Rest(ts, io)))))>>>>>>

def wake.idle.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Own.Streams, +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(ru, c, most) == Sl0.After(0, a, Md.Serve(0, m5, a, n, Own.Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  WokeCalm(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (Md.Ready(m5, t), (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, Ov.ready(m5, t, g5)),
      (Own.calm.ready(m5, t, two, g5, one5, r4_5),
       (Aw.kept.move(Sure.Step(ru, c, most), Sl0.Idle(Md.Shared(most), Md.Next(m5, Own.Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Own.grants(io), Own.inputs(io), Own.replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Own.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Own.grants(io), Own.inputs(io), Own.replies(io)), Ov.next(m5, ts, Own.grants(io), Own.inputs(io), Own.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))),
        Na.bits.le(t)))))))))))

def wake.idle.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Own.Streams, +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Qr.Served(ru, c, m, pc, fp, alt, sp, acc, Own.Rest(ts, io), most, 0, a, n)) ->
  WokeCalm(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, h1) = h
  (e, h2) = h1
  (k, l) = h2
  wake.idle.of(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, m5, e, k, l)

def wake.idle(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Own.Streams, +most: U32,
  +g: Lo.Big(m), +nz: Ov.Yes(U32.is_ne(fp, 0)), +st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Own.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  WokeCalm(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, +i) = h3
  (+n, j) = h4
  wake.idle.in(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4,
    Qr.over(ru, c, m, left, pc, fp, alt, sp, two, acc, b, Own.Rest(ts, io), most, 0, a, n, g, l, st, i, j, Qr.asked(m, fp, 0, a, st, i, nz)))

def wake.calm.of(+ru: Qr.Rule, up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Own.Streams, +most: U32,
  +g: Lo.Big(m), +st: Ov.Reads(m, 0, 0, 0), +one: Ov.Reads(m, 0, 1, 0), +r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Own.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  WokeCalm(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (l, h))))))))))
    case False{}:
      wake.idle(ru, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake.calm(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  WokeCalm(ru, c, m, pc, fp, alt, sp, two, acc, Own.Streams{gs, xs, qs}, most):
  (g, k1) = k
  (st, k2) = k1
  (one, r4) = k2
  (+up, h1) = h
  (+left, h2) = h1
  (+b, h3) = h2
  (+ts, h4) = h3
  (l, h5) = h4
  wake.calm.of(ru, up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, Own.Streams{gs, xs, qs}, most, g, st, one, r4, nz, l, h5)

def steps.succ(+ru: Qr.Rule, k: Nat, +c: Md.Cfg, +most: U32) -> {Sure.Steps(ru, 1n+k, c, most) == Sure.Step(ru, Sure.Steps(ru, k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(ru, p, Sure.Step(ru, c, most), most)
