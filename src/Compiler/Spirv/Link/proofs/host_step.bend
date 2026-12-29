import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hs
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw

# Host interaction steps: status 1..6 via Ma.Op.host, Aw.ending, and Ac.over
# ==========================================================================
#
# Word 5 of control is 0 at start and is never written by the machine or host,
# so Reg.answer() (= Ref.reg{2}, control words 4 and 5) always has hi = 0.

# Preserving control word 5 == 0 across Aw.wake
# ---------------------------------------------

def Woke5(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 5, 0), Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})))))>>>>>>

def idle5.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +g_r = Lo.big.move(m5, m_r, g5, Lo.size(Ov.Given(t), m5, m_r, 0, lr))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r0_r = Ov.stays(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), m_r, 0, 0,
    Lo.wrote(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), Lo.big.move(m5, Sv.Spirv.with_control(m5, 0, 0), g5, W.size(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), 0, Lo.wrote(m5, 0, 0, g5, {==}))), {==}),
    {==}, W.there(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), Lo.wrote(m5, 0, 0, g5, {==})))
  +one_r = Ov.after(m5, t, 1, 0, g5, {==}, {==}, one5)
  +r5_r = Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5)
  +r4_r = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 3, 4), Me.Read(m5, 3, 4), Some{two}, Lo.other(Ov.Given(t), m5, m_r, 3, 4, lr, {==}), r4_5)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (lall, ((g_r, (r0_r, (one_r, r4_r))), (r5_r,
      (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
        Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t))))))))))))

def idle5.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+m5, (e, (k, l))) = h
  idle5.of(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, r5, m5, e, k, l)

def idle5.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  idle5.in(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, r5,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake5.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r5, (l, h)))))))))))
    case False{}:
      idle5.at(c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4, r5, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

# LAW: waking from Aw.At preserves both Aw.Calm and control word 5 == 0
def wake5(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake5.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, st, one, r4, r5, nz, l, h5)

# Executing Ma.Op.host to Md.Serve
# --------------------------------

def HostServed(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +y1: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, List<&2, Nat>, ts =>
    K.P2(L.Le(k, 3n), K.P2({Md.Steps(k, c, most) == Md.Serve(st, m5, x1, y1, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
      K.P2(Lo.Lows(ws, m, m5), K.P2(Lo.Big(m5), K.P2(Ov.Reads(m5, 0, 1, 0), K.P2(Ov.Reads(m5, 0, 5, 0),
        K.P2(Ov.Reads(m5, 3, 4, two), Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc))))))))>>>>

def steps.add(a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Md.Steps(Nat.add(a, b), c, most) == Md.Steps(b, Md.Steps(a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, Md.Step(c, most), most)

def host.serve.over.in(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  +m5: Mm.Buffers, esrv: {Md.Step(Md.Step(Md.Steps(k1, c, most), most), most) == Md.Serve(st, m5, x1, y1, Md.Rest{ts2, gs, xs, qs}, most) : Md.Cfg},
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +l45: Lo.Lows(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most):
  +l15 = Lo.join([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m1, m4, m5, l14, l45)
  +l05 = Lo.join(ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc)), m, m1, m5, l1, l15)
  +g5 = Lo.big.move(m4, m5, g4, Lo.size(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 0, l45))
  +one5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 1, 0, l45, {==}, one4)
  +r5_5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 5, 0, l45, {==}, r5_4)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m4, 3, 4), Some{two}, Lo.other(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 3, 4, l45, {==}), r4_4)
  +ec : {Md.Steps(Nat.add(k1, 2n), c, most) == Md.Serve(st, m5, x1, y1, Md.Rest{ts2, gs, xs, qs}, most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 2n), c, most), Md.Step(Md.Step(Md.Steps(k1, c, most), most), most), Md.Serve(st, m5, x1, y1, Md.Rest{ts2, gs, xs, qs}, most),
      steps.add(k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (m5, (List.append(&2, Lo.Low, ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc))), (ts2,
    (Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}),
     (ec, (l05, (g5, (one5, (r5_5, (r4_5, hkept)))))))))))

def host.serve.over.go(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  hsrv: Ac.Served(Md.Step(Md.Steps(k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, acc, Md.Rest{ts2, gs, xs, qs}, most, st, x1, y1)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most):
  (+m5, (esrv, (hkept, l45))) = hsrv
  host.serve.over.in(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, gs, xs, qs, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, m5, esrv, hkept, l45)

def host.serve.over(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  r0_4: Ov.Reads(m4, 0, 0, st), r3_4: Ov.Reads(m4, 0, 3, x1), r4c_4: Ov.Reads(m4, 0, 4, y1),
  hst: Aw.Stopped(Md.Step(Md.Steps(k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, qs)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most):
  (+left2, (+b2, (+ts2, hlive))) = hst
  host.serve.over.go(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, gs, xs, qs, most,
    hk1, l1, m4, l14, g4, one4, r5_4, r4_4,
    Ac.over(Md.Step(Md.Steps(k1, c, most), most), m4, left2, U32.add(pc, 4), fp, alt, sp, two, acc, b2, Md.Rest{ts2, gs, xs, qs}, most, st, x1, y1, g4, hlive, r0_4, r3_4, r4c_4))

def host.serve.woke(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  woke: Woke5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most):
  (+k1, (+m1, (+ws1, (+left, (+b, (+ts, (+hk1, (+l1, ((+g1, (_, (one1, r4_1))), (r5_1, hup)))))))))) = woke
  +m2 = Sv.Spirv.with_control(m1, 3, x1)
  +hw1 = Lo.wrote(m1, 3, x1, g1, {==})
  +g2 = Lo.big.move(m1, m2, g1, W.size(m1, 0, 3, x1, m2, 0, hw1))
  +m3 = Sv.Spirv.with_control(m2, 4, y1)
  +hw2 = Lo.wrote(m2, 4, y1, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 4, y1, m3, 0, hw2))
  +m4 = Sv.Spirv.with_control(m3, 0, st)
  +hw3 = Lo.wrote(m3, 0, st, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 0, st, m4, 0, hw3))
  +l14 : Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4) = (m2, ({==}, (hw1, (m3, ({==}, (hw2, (m4, ({==}, (hw3, {==})))))))))
  +one4 = Ov.stays(m3, 0, st, m4, 1, 0, hw3, {==}, Ov.stays(m2, 4, y1, m3, 1, 0, hw2, {==}, Ov.stays(m1, 3, x1, m2, 1, 0, hw1, {==}, one1)))
  +r5_4 = Ov.stays(m3, 0, st, m4, 5, 0, hw3, {==}, Ov.stays(m2, 4, y1, m3, 5, 0, hw2, {==}, Ov.stays(m1, 3, x1, m2, 5, 0, hw1, {==}, r5_1)))
  +r4_4 = Equal.trans(Maybe<&2, U32>, Me.Read(m4, 3, 4), Me.Read(m1, 3, 4), Some{two}, Lo.other([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4, 3, 4, l14, {==}), r4_1)
  +r0_4 = W.there(m3, 0, 0, st, m4, hw3)
  +r3_4 = Ov.stays(m3, 0, st, m4, 3, x1, hw3, {==}, Ov.stays(m2, 4, y1, m3, 3, x1, hw2, {==}, W.there(m1, 0, 3, x1, m2, hw1)))
  +r4c_4 = Ov.stays(m3, 0, st, m4, 4, y1, hw3, {==}, W.there(m2, 0, 4, y1, m3, hw2))
  host.serve.over(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, r0_4, r3_4, r4c_4,
    Aw.ending(Md.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m1, U32.add(pc, 4), fp, alt, sp, acc, m4, b, ts, gs, xs, qs, most, hup,
      D.none(70, two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, True{}, U32.add(pc, 4), fp, alt, sp, acc, st, x1, x2, fp, m4,
        fins(m1)(ws1)(l1), Ch.host(two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, m2, m3, m4, hw1, hw2, hw3), ({==}, {==}))))

# LAW: Ma.Op.host advances Aw.At to Md.Serve(st, m5, x1, y1, ...) in <= 3 model steps
def host.serve(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, gs, xs, qs, most):
  host.serve.woke(c, m, pc, fp, alt, sp, two, acc, st, x1, x2, y1, y2, gs, xs, qs, most,
    wake5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most, hcalm, r5, nz, hat), fins)

# Resuming a dispatch from Md.Next (helper for statuses 1, 3, 4)
# -------------------------------------------------------------

def next.at(+c: Md.Cfg, +m: Mm.Buffers, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  ec: {c == Md.Next(m, Md.Rest{ts, gs, xs, qs}) : Md.Cfg},
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), +one: Ov.Reads(m, 0, 1, 0), r5: Ov.Reads(m, 0, 5, 0), +r4: Ov.Reads(m, 3, 4, two),
  hkept: Ov.Kept(m, pc, fp, alt, sp, acc)) ->
  Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs))))>>:
  +t = Sv.Spirv.turn(ts)
  +m2 = Md.Ready(m, t)
  +lr = Ov.ready(m, t, g)
  +g2 = Lo.big.move(m, m2, g, Lo.size(Ov.Given(t), m, m2, 0, lr))
  +w0 = Lo.wrote(m, 0, 0, g, {==})
  +g0 = Lo.big.move(m, Sv.Spirv.with_control(m, 0, 0), g, W.size(m, 0, 0, 0, Sv.Spirv.with_control(m, 0, 0), 0, w0))
  +r0 = Ov.stays(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), m2, 0, 0, Lo.wrote(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), g0, {==}), {==}, W.there(m, 0, 0, 0, Sv.Spirv.with_control(m, 0, 0), w0))
  +one2 = Ov.after(m, t, 1, 0, g, {==}, {==}, one)
  +r5_2 = Ov.after(m, t, 5, 0, g, {==}, {==}, r5)
  +r4_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Given(t), m, m2, 3, 4, lr, {==}), r4)
  +hlive = Aw.kept.move(c, Md.Next(m, Md.Rest{ts, gs, xs, qs}), Ov.Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), ec,
    Ov.next(m, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g, nz, one, r4, hkept))
  (m2, (Ov.Given(t), (lr, ((g2, (r0, (one2, r4_2))), (r5_2, (True{}, (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts), (hlive, Na.bits.le(t)))))))))))

def next.at4(+c: Md.Cfg, +m: Mm.Buffers, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  ec: {c == Md.Next(m, Md.Rest{ts, gs, xs, qs}) : Md.Cfg},
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), +one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), +r4: Ov.Reads(m, 3, 4, two),
  hkept: Ov.Kept(m, pc, fp, alt, sp, acc)) ->
  Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs)))))>>:
  +t = Sv.Spirv.turn(ts)
  +m2 = Md.Ready(m, t)
  +lr = Ov.ready(m, t, g)
  +g2 = Lo.big.move(m, m2, g, Lo.size(Ov.Given(t), m, m2, 0, lr))
  +w0 = Lo.wrote(m, 0, 0, g, {==})
  +g0 = Lo.big.move(m, Sv.Spirv.with_control(m, 0, 0), g, W.size(m, 0, 0, 0, Sv.Spirv.with_control(m, 0, 0), 0, w0))
  +r0 = Ov.stays(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), m2, 0, 0, Lo.wrote(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), g0, {==}), {==}, W.there(m, 0, 0, 0, Sv.Spirv.with_control(m, 0, 0), w0))
  +one2 = Ov.after(m, t, 1, 0, g, {==}, {==}, one)
  +r4c_2 = Ov.after(m, t, 4, ans, g, {==}, {==}, r4c)
  +r5_2 = Ov.after(m, t, 5, 0, g, {==}, {==}, r5)
  +r4_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Given(t), m, m2, 3, 4, lr, {==}), r4)
  +hlive = Aw.kept.move(c, Md.Next(m, Md.Rest{ts, gs, xs, qs}), Ov.Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), ec,
    Ov.next(m, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g, nz, one, r4, hkept))
  (m2, (Ov.Given(t), (lr, ((g2, (r0, (one2, r4_2))), (r4c_2, (r5_2, (True{}, (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts), (hlive, Na.bits.le(t))))))))))))

# Status 5 (out of memory), 6 (no result), 2 (halt), 3 (ask)
# ----------------------------------------------------------

# LAW: status 5 ends with Outcome.out_of_memory in <= 3 steps
def serve.oom(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +x1: U32, +y1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 5, x1, y1, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}} : Md.Cfg})>:
  (+k, (_, (_, (_, (hk, (ec, _)))))) = hs
  (k, (hk, ec))

# LAW: status 6 ends with Outcome.no_result in <= 3 steps
def serve.none(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +x1: U32, +y1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 6, x1, y1, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.no_result{}} : Md.Cfg})>:
  (+k, (_, (_, (_, (hk, (ec, _)))))) = hs
  (k, (hk, ec))

# LAW: status 2 with valid Spirv.said ends with Outcome.halt in <= 3 steps
def serve.halt(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +out: List<&2, Word(8n)>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 2, a, n, gs, xs, qs, most),
  fsaid: @+m5: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> Lo.Lows(ws, m, m5) -> {Sv.Spirv.said(m5, a, n) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}} : Md.Cfg})>:
  (+k, (+m5, (+ws, (+ts, (hk, (ec, (l, _))))))) = hs
  +es = fsaid(m5)(ws)(l)
  (k, (hk, Equal.trans(Md.Cfg, Md.Steps(k, c, most), Md.Halt(Sv.Spirv.said(m5, a, n), Md.Rest{ts, gs, xs, qs}),
    Md.Cfg.end{Sv.Spirv.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}}, ec,
    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Md.Cfg, o => Md.Halt(o, Md.Rest{ts, gs, xs, qs}), Sv.Spirv.said(m5, a, n), Some{out}, es))))

def serve.ask.go(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +q: List<&2, Word(8n)>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5),
  hnext: Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m5, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs}))))>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
    K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs})))))>>>:
  (+m2, (+ws2, (l2, (hcalm2, (r5_2, hat2))))) = hnext
  (k, (m2, (List.append(&2, Lo.Low, ws, ws2), (hk, (Lo.join(ws, ws2, m, m5, m2, l, l2), (hcalm2, (r5_2, hat2)))))))

# LAW: status 3 with valid Spirv.said appends the request and resumes Aw.At in <= 3 steps
def serve.ask(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +q: List<&2, Word(8n)>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 3, a, n, gs, xs, qs, most),
  fsaid: @+m5: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> Lo.Lows(ws, m, m5) -> {Sv.Spirv.said(m5, a, n) == Some{q} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs})))))>>>:
  (+k, (+m5, (+ws, (+ts, (hk, (ec, (+l, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +ec2 : {Md.Steps(k, c, most) == Md.Next(m5, Md.Rest{ts, gs, xs, Con{q, qs}}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k, c, most), Md.Ask(Sv.Spirv.said(m5, a, n), m5, Md.Rest{ts, gs, xs, qs}), Md.Next(m5, Md.Rest{ts, gs, xs, Con{q, qs}}), ec,
      Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Md.Cfg, o => Md.Ask(o, m5, Md.Rest{ts, gs, xs, qs}), Sv.Spirv.said(m5, a, n), Some{q}, fsaid(m5)(ws)(l)))
  serve.ask.go(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, q, gs, xs, qs, most, hk, l,
    next.at(Md.Steps(k, c, most), m5, ts, gs, xs, Con{q, qs}, U32.add(pc, 4), fp, alt, sp, two, acc, ec2, g5, nz, one5, r5_5, r4_5, hkept))

# Status 1 (input / response): yield and short query
# --------------------------------------------------

# LAW: status 1 with empty input list yields with reversed requests in <= 3 steps
def serve.input.yield(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, gs, Nil{}, qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}} : Md.Cfg})>:
  (+k, (_, (_, (_, (hk, (ec, _)))))) = hs
  (k, (hk, ec))

def kept.stay4(+m: Mm.Buffers, +x: U32, +m2: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32,
  +w: Hs.Wrote(m, 4, x, m2), h: Ov.Kept(m, pc, fp, alt, sp, acc)) -> Ov.Kept(m2, pc, fp, alt, sp, acc):
  (k6, (k7, (k8, (k9, k10)))) = h
  (Ov.stays(m, 4, x, m2, 6, pc, w, {==}, k6),
   (Ov.stays(m, 4, x, m2, 7, fp, w, {==}, k7),
    (Ov.stays(m, 4, x, m2, 8, alt, w, {==}, k8),
     (Ov.stays(m, 4, x, m2, 9, sp, w, {==}, k9),
      Ov.stays(m, 4, x, m2, 10, acc, w, {==}, k10)))))

def serve.input.short.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +lenx: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), w4: Hs.Wrote(m5, 4, lenx, m6),
  hnext: Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, lenx), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs)))))>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
    K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, lenx), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs))))))>>>:
  (+m2, (+ws2, (l2, (hcalm2, (r4c2, (r5_2, hat2)))))) = hnext
  +l56 : Lo.Lows([Lo.Low{4, lenx}], m5, m6) = (m6, ({==}, (w4, {==})))
  +l02 = Lo.join(ws, List.append(&2, Lo.Low, [Lo.Low{4, lenx}], ws2), m, m5, m2, l, Lo.join([Lo.Low{4, lenx}], ws2, m5, m6, m2, l56, l2))
  (k, (m2, (List.append(&2, Lo.Low, ws, List.append(&2, Lo.Low, [Lo.Low{4, lenx}], ws2)),
    (hk, (l02, (hcalm2, (r4c2, (r5_2, hat2))))))))

# LAW: status 1 when len(x) does not fit in 32 bits ends in out_of_memory in <= 3 steps
def serve.input.oom(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hno: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == False{} : Bool},
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, gs, Con{x, rest}, qs, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}} : Md.Cfg})>:
  (+k, (+m5, (+ws, (+ts, (hk, (ec, _)))))) = hs
  (k, (hk,
    Equal.trans(Md.Cfg, Md.Steps(k, c, most),
      Md.Input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m5, a, n, x, rest, ts, gs, qs),
      Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}}, ec,
      (%Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), False{}, hno) :
        {Md.Input.if(_, m5, a, n, x, rest, ts, gs, qs) == Md.Cfg.end{Sv.Spirv.Outcome.out_of_memory{}} : Md.Cfg}; {==}))))

# LAW: status 1 when len(x) fits in 32 bits and n < U32.from_nat(len(x)) writes len(x) to word 4 and keeps Con{x, rest}
def serve.input.short(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  +hfits: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == True{} : Bool},
  +hshort: {U32.is_lt(n, U32.from_nat(List.length(&2, Word(8n), x))) == True{} : Bool},
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, gs, Con{x, rest}, qs, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs))))))>>>:
  (+k, (+m5, (+ws, (+ts, (hk, (ec, (l, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +lenx = U32.from_nat(List.length(&2, Word(8n), x))
  +m6 = Sv.Spirv.with_control(m5, 4, lenx)
  +w4 = Lo.wrote(m5, 4, lenx, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, lenx, m6, 0, w4))
  +one6 = Ov.stays(m5, 4, lenx, m6, 1, 0, w4, {==}, one5)
  +r4c6 = W.there(m5, 0, 4, lenx, m6, w4)
  +r5_6 = Ov.stays(m5, 4, lenx, m6, 5, 0, w4, {==}, r5_5)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, lenx, m6, 3, 4, w4, {==}), r4_5)
  +hkept6 = kept.stay4(m5, lenx, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept)
  +ec1 : {Md.Steps(k, c, most) == Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k, c, most),
      Md.Input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m5, a, n, x, rest, ts, gs, qs),
      Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}), ec,
      (%Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), True{}, hfits) :
        {Md.Input.if(_, m5, a, n, x, rest, ts, gs, qs) == Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}) : Md.Cfg}; {==}))
  +ec2 : {Md.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k, c, most),
      Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}),
      Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}), ec1,
      (%Equal.sym(Bool, U32.is_lt(n, lenx), True{}, hshort) :
        {Md.Next.if(Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{m6}, Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(m6, 1), +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, U32.and(U32.add(lenx, 3), 4294967292)), Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, Ln.U32.div4(a), b))}, None{}))),
          Md.Rest{ts, gs, Bool.pick(Md.Bytes(), _, Con{x, rest}, rest), qs}) == Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}) : Md.Cfg}; {==}))
  serve.input.short.fin(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, lenx, gs, x, rest, qs, most, hk, l, w4,
    next.at4(Md.Steps(k, c, most), m6, ts, gs, Con{x, rest}, qs, U32.add(pc, 4), fp, alt, sp, two, acc, lenx, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

# Status 4 (grow): buffer b grows to q2 pages, word 4 = q2, all other words preserved
# -----------------------------------------------------------------------------------

def Resize(m: Mm.Buffers, b: U32, sz: U32, ws: Tr.Tree<Word(32n)>, cs: Tr.Tree<Mm.Cell>) -> Mm.Buffers:
  Mm.Buffers.with(m, b, Mm.Buffer{sz, ws, cs})

def resize.at.same(m: Mm.Buffers, +b: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>) ->
  {Mm.Buffers.at(Resize(m, b, sz, ws, cs), b) == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}:
  W.with.same(m, b, Mm.Buffer{sz, ws, cs})

def resize.at.other(m: Mm.Buffers, +b: U32, +c: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Mm.Buffers.at(Resize(m, b, sz, ws, cs), c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  W.with.other(m, b, Mm.Buffer{sz, ws, cs}, c, hne)

def resize.read.other(+m: Mm.Buffers, +b: U32, +c: U32, +j: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Me.Read(Resize(m, b, sz, ws, cs), c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.bind(&2, Mm.Buffer, U32, mb, buf => Me.Read.of(buf, j)),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), c), Mm.Buffers.at(m, c), resize.at.other(m, b, c, sz, ws, cs, hne))

def resize.size.same(+m: Mm.Buffers, +b: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>) ->
  {W.Size(Resize(m, b, sz, ws, cs), b) == Some{sz} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), b), Some{Mm.Buffer{sz, ws, cs}}, resize.at.same(m, b, sz, ws, cs))

def resize.size.other(+m: Mm.Buffers, +b: U32, +c: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {W.Size(Resize(m, b, sz, ws, cs), c) == W.Size(m, c) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), c), Mm.Buffers.at(m, c), resize.at.other(m, b, c, sz, ws, cs, hne))

def has.mono(+sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>, +j: U32,
  hle: {U32.is_le(sz1, sz2) == True{} : Bool}, +hhas: {Me.Has(Mm.Buffer{sz1, ws, cs}, j) == True{} : Bool}) ->
  {Me.Has(Mm.Buffer{sz2, ws, cs}, j) == True{} : Bool}:
  K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, sz2),
    K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, sz1), hhas),
    Q.lt.le.trans(j, sz1, sz2, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, sz1), hhas), hle))

def read.of.mono(ok: Bool, +sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>, +j: U32, +x: U32,
  hle: {U32.is_le(sz1, sz2) == True{} : Bool},
  eok: {Me.Has(Mm.Buffer{sz1, ws, cs}, j) == ok : Bool},
  h: {Bool.pick(Maybe<&2, U32>, ok, Some{U32{Mm.Buffer.word(Mm.Buffer{sz1, ws, cs}, j)}}, None{}) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read.of(Mm.Buffer{sz2, ws, cs}, j) == Some{x} : Maybe<&2, U32>}:
  match ok eok h:
    case True{} eok1 h1:
      %Equal.sym(Bool, Me.Has(Mm.Buffer{sz2, ws, cs}, j), True{}, has.mono(sz1, sz2, ws, cs, j, hle, eok1)) :
        {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(Mm.Buffer{sz2, ws, cs}, j)}}, None{}) == Some{x} : Maybe<&2, U32>}
      h1
    case False{} _ h1:
      K.none.some(U32, {Me.Read.of(Mm.Buffer{sz2, ws, cs}, j) == Some{x} : Maybe<&2, U32>}, x, h1)

def resize.read.same(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>,
  hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz1, ws, cs}} : Maybe<&2, Mm.Buffer>},
  hle: {U32.is_le(sz1, sz2) == True{} : Bool},
  hr: {Me.Read(m, b, j) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(Resize(m, b, sz2, ws, cs), b, j) == Some{x} : Maybe<&2, U32>}:
  +hr1 : {Me.Read.of(Mm.Buffer{sz1, ws, cs}, j) == Some{x} : Maybe<&2, U32>} =
    (%hat : {Maybe.bind(&2, Mm.Buffer, U32, _, buf => Me.Read.of(buf, j)) == Some{x} : Maybe<&2, U32>}; hr)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Resize(m, b, sz2, ws, cs), b), Some{Mm.Buffer{sz2, ws, cs}}, resize.at.same(m, b, sz2, ws, cs)) :
    {Maybe.bind(&2, Mm.Buffer, U32, _, buf => Me.Read.of(buf, j)) == Some{x} : Maybe<&2, U32>}
  read.of.mono(Me.Has(Mm.Buffer{sz1, ws, cs}, j), sz1, sz2, ws, cs, j, x, hle, {==}, hr1)

def grow.step.ok(+m: Mm.Buffers, +b: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +sz: U32, +ws: Tr.Tree<Word(32n)>, +cs: Tr.Tree<Mm.Cell>,
  hb: {U32.is_lt(b, 3) == True{} : Bool},
  hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}) ->
  {Sv.Spirv.grow(m, b, n, x, most) == Some{Sv.Spirv.with_control(Resize(m, b, U32.mul(Sv.Spirv.grown(x, U32.div(sz, 16384), n, most), 16384), ws, cs), 4, Sv.Spirv.grown(x, U32.div(sz, 16384), n, most))} : Maybe<&2, Mm.Buffers>}:
  %Equal.sym(Bool, U32.is_lt(b, 3), True{}, hb) :
    {Bool.pick(Maybe<&2, Mm.Buffers>, _, Maybe.map(&2, Mm.Buffer, Mm.Buffers, +buf => Sv.Spirv.with_pages(m, b, buf, Sv.Spirv.grown(x, Sv.Spirv.pages(buf), n, most)), Mm.Buffers.at(m, b)), None{}) ==
     Some{Sv.Spirv.with_control(Resize(m, b, U32.mul(Sv.Spirv.grown(x, U32.div(sz, 16384), n, most), 16384), ws, cs), 4, Sv.Spirv.grown(x, U32.div(sz, 16384), n, most))} : Maybe<&2, Mm.Buffers>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{Mm.Buffer{sz, ws, cs}}, hat) :
    {Maybe.map(&2, Mm.Buffer, Mm.Buffers, +buf => Sv.Spirv.with_pages(m, b, buf, Sv.Spirv.grown(x, Sv.Spirv.pages(buf), n, most)), _) ==
     Some{Sv.Spirv.with_control(Resize(m, b, U32.mul(Sv.Spirv.grown(x, U32.div(sz, 16384), n, most), 16384), ws, cs), 4, Sv.Spirv.grown(x, U32.div(sz, 16384), n, most))} : Maybe<&2, Mm.Buffers>}
  {==}

def buf.split(mb: Maybe<&2, Mm.Buffer>, +sz: U32, h: {Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb) == Some{sz} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Tr.Tree<Word(32n)>, ws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, cs => {mb == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}>>:
  match mb h:
    case None{} h0:
      K.none.some(U32, Sigma<&2, &2, Tr.Tree<Word(32n)>, ws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, cs => {None{} == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}>>, sz, h0)
    case Some{Mm.Buffer{+sz0, +ws, +cs}} h0:
      (ws, (cs, Equal.cong(U32, Maybe<&2, Mm.Buffer>, s => Some{Mm.Buffer{s, ws, cs}}, sz0, sz, K.some.inj(U32, sz0, sz, h0))))

def GrowRes(-c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: U32, +q2: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m_res => Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws_post =>
    K.P2(L.Le(k, 3n),
      K.P2(Lo.Lows(ws, m, m5),
        K.P2({W.Size(m_res, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>},
          K.P2(Lo.Lows(ws_post, m_res, m_fin),
            K.P2(Aw.Calm(m_fin, two),
              K.P2(Ov.Reads(m_fin, 0, 4, q2),
                K.P2(Ov.Reads(m_fin, 0, 5, 0),
                  Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs))))))))>>>

def serve.grow.fin.go(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: U32, +q2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), hsz_res: {W.Size(m_res, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>},
  w4: Hs.Wrote(m_res, 4, q2, m6),
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, q2), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs)))))>>) ->
  GrowRes(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, b, q2, gs, xs, qs, most):
  (+m_fin, (+ws2, (l2, (hcalm_f, (r4c_f, (r5_f, hat_f)))))) = hnext
  +l_post = Lo.join([Lo.Low{4, q2}], ws2, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l2)
  (m_res, (m_fin, (List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws2),
    (hk, (l, (hsz_res, (l_post, (hcalm_f, (r4c_f, (r5_f, hat_f))))))))))

def serve.grow.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), hsz_res: {W.Size(m_res, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>},
  +g_res: Lo.Big(m_res), one_res: Ov.Reads(m_res, 0, 1, 0), r5_res: Ov.Reads(m_res, 0, 5, 0), r4_res: Ov.Reads(m_res, 3, 4, two),
  hkept_res: Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc),
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most) : U32},
  +emres: {m_res == Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
  +em6: {m6 == Sv.Spirv.with_control(m_res, 4, q2) : Mm.Buffers}) ->
  GrowRes(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, b, q2, gs, xs, qs, most):
  +w4 : Hs.Wrote(m_res, 4, q2, m6) = (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : Hs.Wrote(m_res, 4, q2, _); Lo.wrote(m_res, 4, q2, g_res, {==}))
  +g6 = Lo.big.move(m_res, m6, g_res, W.size(m_res, 0, 4, q2, m6, 0, w4))
  +one6 = Ov.stays(m_res, 4, q2, m6, 1, 0, w4, {==}, one_res)
  +r4c6 = W.there(m_res, 0, 4, q2, m6, w4)
  +r5_6 = Ov.stays(m_res, 4, q2, m6, 5, 0, w4, {==}, r5_res)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m_res, 3, 4), Some{two}, W.other(m_res, 0, 4, q2, m6, 3, 4, w4, {==}), r4_res)
  +hkept6 = kept.stay4(m_res, q2, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept_res)
  +egrow : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{m6} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(Mm.Buffers, m6, Sv.Spirv.with_control(m_res, 4, q2), em6) : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{_} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{Sv.Spirv.with_control(_, 4, q2)} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(U32, q2, Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most), eq2) : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{Sv.Spirv.with_control(Resize(m5, b, U32.mul(_, 16384), tws, tcs), 4, _)} : Maybe<&2, Mm.Buffers>};
     grow.step.ok(m5, b, n, Sv.Spirv.answer(gs), most, sz1, tws, tcs, hb, hat))
  +ec2 : {Md.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k, c, most), Md.Pages(m5, b, n, Md.Rest{ts, gs, xs, qs}, most),
      Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}),
        Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most), Some{m6}, egrow))
  serve.grow.fin.go(c, m, m5, m_res, m6, ws, k, pc, fp, alt, sp, two, acc, b, q2, gs, xs, qs, most, hk, l, hsz_res, w4,
    next.at4(Md.Steps(k, c, most), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs, U32.add(pc, 4), fp, alt, sp, two, acc, q2, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def serve.grow.buf.b0(is0: Bool, +c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m_res: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +q2_le: {U32.is_le(sz1, U32.mul(q2, 16384)) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_res: Ov.Reads(m_res, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +e0: {U32.is_eq(0, b) == is0 : Bool},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most) : U32},
  +emres: {m_res == Resize(m5, b, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers},
  +em6: {m6 == Sv.Spirv.with_control(m_res, 4, q2) : Mm.Buffers}) ->
  GrowRes(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, b, q2, gs, xs, qs, most):
  match is0 e0:
    case True{} e0t:
      (+sz0, (+hsz0, hlt0)) = g5
      (k6, (k7, (k8, (k9, k10)))) = hkept
      +eb0 : {0 == b : U32} = Q.eq.of(0, b, e0t)
      +hsz_res : {W.Size(m_res, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>} =
        (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>};
         resize.size.same(m5, b, U32.mul(q2, 16384), tws, tcs))
      +esz : {sz1 == sz0 : U32} =
        K.some.inj(U32, sz1, sz0,
          Equal.trans(Maybe<&2, U32>, Some{sz1}, W.Size(m5, 0), Some{sz0},
            Equal.sym(Maybe<&2, U32>, W.Size(m5, 0), Some{sz1},
              Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
                Mm.Buffers.at(m5, 0), Some{Mm.Buffer{sz1, tws, tcs}}, (%Equal.sym(U32, 0, b, eb0) : {Mm.Buffers.at(m5, _) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}; hat))),
            hsz0))
      +g_res : Lo.Big(m_res) =
        (U32.mul(q2, 16384),
         ((%Equal.sym(U32, 0, b, eb0) : {W.Size(m_res, _) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>}; hsz_res),
          Q.lt.le.trans(16383, sz1, U32.mul(q2, 16384), (%Equal.sym(U32, sz1, sz0, esz) : Ov.Yes(U32.is_lt(16383, _)); hlt0), q2_le)))
      +hat0 : {Mm.Buffers.at(m5, 0) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>} = (%Equal.sym(U32, 0, b, eb0) : {Mm.Buffers.at(m5, _) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}; hat)
      +emres0 : {m_res == Resize(m5, 0, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers} = (%Equal.sym(U32, 0, b, eb0) : {m_res == Resize(m5, _, U32.mul(q2, 16384), tws, tcs) : Mm.Buffers}; emres)
      +one_res : Ov.Reads(m_res, 0, 1, 0) = (%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 1, 0); resize.read.same(m5, 0, 1, 0, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, one5))
      +r5_res : Ov.Reads(m_res, 0, 5, 0) = (%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 5, 0); resize.read.same(m5, 0, 5, 0, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, r5_5))
      +hkept_res : Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc) =
        ((%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 6, U32.add(pc, 4)); resize.read.same(m5, 0, 6, U32.add(pc, 4), sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k6)),
         ((%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 7, fp); resize.read.same(m5, 0, 7, fp, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k7)),
          ((%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 8, alt); resize.read.same(m5, 0, 8, alt, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k8)),
           ((%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 9, sp); resize.read.same(m5, 0, 9, sp, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k9)),
            (%Equal.sym(Mm.Buffers, m_res, Resize(m5, 0, U32.mul(q2, 16384), tws, tcs), emres0) : Ov.Reads(_, 0, 10, acc); resize.read.same(m5, 0, 10, acc, sz1, U32.mul(q2, 16384), tws, tcs, hat0, q2_le, k10))))))
      serve.grow.fin(c, m, m5, m_res, m6, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, tws, tcs, gs, xs, qs, most,
        hb, nz, hk, ec, l, hsz_res, g_res, one_res, r5_res, r4_res, hkept_res, hat, eq2, emres, em6)
    case False{} +e0f:
      (k6, (k7, (k8, (k9, k10)))) = hkept
      +hsz_res : {W.Size(m_res, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>} =
        (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, b) == Some{U32.mul(q2, 16384)} : Maybe<&2, U32>};
         resize.size.same(m5, b, U32.mul(q2, 16384), tws, tcs))
      +g_res = Lo.big.move(m5, m_res, g5, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {W.Size(_, 0) == W.Size(m5, 0) : Maybe<&2, U32>}; resize.size.other(m5, b, 0, U32.mul(q2, 16384), tws, tcs, e0f)))
      +one_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 1), Me.Read(m5, 0, 1), Some{0},
        (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 1) == Me.Read(m5, 0, 1) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 1, U32.mul(q2, 16384), tws, tcs, e0f)), one5)
      +r5_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 5), Me.Read(m5, 0, 5), Some{0},
        (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 5) == Me.Read(m5, 0, 5) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 5, U32.mul(q2, 16384), tws, tcs, e0f)), r5_5)
      +hkept_res : Ov.Kept(m_res, U32.add(pc, 4), fp, alt, sp, acc) =
        (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 6), Me.Read(m5, 0, 6), Some{U32.add(pc, 4)}, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 6) == Me.Read(m5, 0, 6) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 6, U32.mul(q2, 16384), tws, tcs, e0f)), k6),
         (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 7), Me.Read(m5, 0, 7), Some{fp}, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 7) == Me.Read(m5, 0, 7) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 7, U32.mul(q2, 16384), tws, tcs, e0f)), k7),
          (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 8), Me.Read(m5, 0, 8), Some{alt}, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 8) == Me.Read(m5, 0, 8) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 8, U32.mul(q2, 16384), tws, tcs, e0f)), k8),
           (Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 9), Me.Read(m5, 0, 9), Some{sp}, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 9) == Me.Read(m5, 0, 9) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 9, U32.mul(q2, 16384), tws, tcs, e0f)), k9),
            Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 0, 10), Me.Read(m5, 0, 10), Some{acc}, (%Equal.sym(Mm.Buffers, m_res, Resize(m5, b, U32.mul(q2, 16384), tws, tcs), emres) : {Me.Read(_, 0, 10) == Me.Read(m5, 0, 10) : Maybe<&2, U32>}; resize.read.other(m5, b, 0, 10, U32.mul(q2, 16384), tws, tcs, e0f)), k10)))))
      serve.grow.fin(c, m, m5, m_res, m6, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, tws, tcs, gs, xs, qs, most,
        hb, nz, hk, ec, l, hsz_res, g_res, one_res, r5_res, r4_res, hkept_res, hat, eq2, emres, em6)

# LAW: status 4 on buffer b in {0, 1, 2} resizes buffer b to q2 * 16384 and resumes Aw.At with word 4 == q2
def serve.grow.buf(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool},
  +q2_le: {U32.is_le(sz1, U32.mul(Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most), 16384)) == True{} : Bool},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +buf5: Sigma<&2, &2, Tr.Tree<Word(32n)>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  GrowRes(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, b, Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most), gs, xs, qs, most):
  (+tws, (+tcs, +hat)) = buf5
  +q2 = Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most)
  +sz2 = U32.mul(q2, 16384)
  +m_res = Resize(m5, b, sz2, tws, tcs)
  +m6 = Sv.Spirv.with_control(m_res, 4, q2)
  +bne3 : {U32.is_eq(3, b) == False{} : Bool} = Q.eq.sym(b, 3, False{}, Q.lt.ne(b, 3, hb))
  +r4_res = Equal.trans(Maybe<&2, U32>, Me.Read(m_res, 3, 4), Me.Read(m5, 3, 4), Some{two}, resize.read.other(m5, b, 3, 4, sz2, tws, tcs, bne3), r4_5)
  serve.grow.buf.b0(U32.is_eq(0, b), c, m, m5, m_res, m6, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, tws, tcs, gs, xs, qs, most,
    hb, q2_le, nz, hk, ec, l, g5, one5, r5_5, r4_res, hkept, hat, {==}, {==}, {==}, {==})
