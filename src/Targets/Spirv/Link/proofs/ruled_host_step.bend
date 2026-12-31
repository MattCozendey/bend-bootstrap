import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/changes.bend as Ch
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/rule.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ./step.bend as Sp
import ../../Machine/proofs/host/rule.bend as Qr

# Generated from host_step.bend by handover/tools/ruled/gen.py: the same lemmas for steps that keep the rule ru (../../Machine/proofs/host/rule.bend)

def Woke45(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)))))))>>>>>>

def idle45.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(ru, c, most) == Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke45(ru, c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +m_r = Md.Ready(m5, t)
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, m_r, l, lr)
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4c5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 4, ans, l, {==}, r4c)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (lall, (Sp.calm.ready(m5, t, two, g5, one5, r4_5),
      (Ov.after(m5, t, 4, ans, g5, {==}, {==}, r4c5),
       (Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5),
        (Aw.kept.move(Sure.Step(ru, c, most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e,
          Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t)))))))))))))

def idle45.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Qr.Served(ru, c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  Woke45(ru, c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (+m5, (e, (k, l))) = h
  idle45.of(ru, c, m, pc, fp, alt, sp, two, acc, ans, ts, io, most, a, n, g, nz, one, r4c, r5, r4, m5, e, k, l)

def idle45.at(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke45(ru, c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (+a, i) = h3
  (+n, j) = h4
  idle45.in(ru, c, m, pc, fp, alt, sp, two, acc, ans, ts, io, most, a, n, g, nz, one, r4c, r5, r4,
    Qr.over(ru, c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j))

def wake45.of(+ru: Qr.Rule, up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke45(ru, c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r4c, (r5, (l, h))))))))))))
    case False{}:
      idle45.at(ru, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, io, most, g, nz, st, one, r4c, r5, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake45(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +io: Sp.Streams, +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Sp.At(c, m, pc, fp, alt, sp, two, acc, io)) ->
  Woke45(ru, c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake45.of(ru, up, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, io, most, g, st, one, r4c, r5, r4, nz, l, h5)

def Woke5(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 5, 0), Aw.Up(Sure.Steps(ru, k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io))))))>>>>>>

def idle5.of(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  +m5: Mm.Buffers, e: {Sure.Step(ru, c, most) == Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r5_r = Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (lall, (Sp.calm.ready(m5, t, two, g5, one5, r4_5), (r5_r,
      (Aw.kept.move(Sure.Step(ru, c, most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e,
        Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t))))))))))))

def idle5.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  h: Qr.Served(ru, c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  Woke5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, (e, (k, l))) = h
  idle5.of(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, r5, m5, e, k, l)

def idle5.at(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, i) = h3
  (+n, j) = h4
  idle5.in(ru, c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, r5,
    Qr.over(ru, c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j))

def wake5.of(+ru: Qr.Rule, up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke5(ru, c, m, pc, fp, alt, sp, two, acc, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r5, (l, h)))))))))))
    case False{}:
      idle5.at(ru, c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, r5, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake5(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke5(ru, c, m, pc, fp, alt, sp, two, acc, Sp.Streams{gs, xs, qs}, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake5.of(ru, up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, Sp.Streams{gs, xs, qs}, most, g, st, one, r4, r5, nz, l, h5)

def Shut(+ru: Qr.Rule, -c: Md.Cfg, +k: Nat, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r =>
    K.P2({k == 1n+j : Nat}, K.P2({Md.Rest.reqs(r) == qs : Md.Bytes()}, {Sure.Steps(ru, j, c, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}))>>>>>

def Stop(+ru: Qr.Rule, -c: Md.Cfg, +k: Nat, -o: Oc.Outcome, -qs: Md.Bytes(), -most: U32) -> Data:
  K.P2(Shut(ru, c, k, qs, most), {Sure.Steps(ru, k, c, most) == Md.Cfg.end{o} : Md.Cfg})

def HostServed(+ru: Qr.Rule, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +y1: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(K.P2(L.Le(k, 3n), Shut(ru, c, k, Sp.replies(io), most)), K.P2({Sure.Steps(ru, k, c, most) == Md.Serve(st, m5, x1, y1, Sp.Rest(ts, io), most) : Md.Cfg},
      K.P2(Lo.Lows(ws, m, m5), K.P2(Lo.Big(m5), K.P2(Ov.Reads(m5, 0, 1, 0), K.P2(Ov.Reads(m5, 0, 5, 0),
        K.P2(Ov.Reads(m5, 3, 4, two), Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc))))))))>>>>

def steps.add(+ru: Qr.Rule, a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Sure.Steps(ru, Nat.add(a, b), c, most) == Sure.Steps(ru, b, Sure.Steps(ru, a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(ru, p, b, Sure.Step(ru, c, most), most)

def stop.after(+ru: Qr.Rule, +k1: Nat, +k2: Nat, +c: Md.Cfg, +o: Oc.Outcome, +qs: Md.Bytes(), +most: U32, h: Stop(ru, Sure.Steps(ru, k1, c, most), k2, o, qs, most)) -> Stop(ru, c, Nat.add(k1, k2), o, qs, most):
  ((+j, (+vs, (+mb, (+b, (+r, (ek, (hq, on))))))), e) = h
  ((Nat.add(k1, j), (vs, (mb, (b, (r, ((%Equal.sym(Nat, k2, 1n+j, ek) : {Nat.add(k1, _) == 1n+Nat.add(k1, j) : Nat}; K.add.succ(k1, j)),
    (hq, Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, j), c, most), Sure.Steps(ru, j, Sure.Steps(ru, k1, c, most), most), Md.Cfg.on{vs, mb, b, r}, steps.add(ru, k1, j, c, most), on)))))))),
    Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, k2), c, most), Sure.Steps(ru, k2, Sure.Steps(ru, k1, c, most), most), Md.Cfg.end{o}, steps.add(ru, k1, k2, c, most), e))

def shut.of(+ru: Qr.Rule, +c: Md.Cfg, +k1: Nat, +z: T.Kept, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  l: Lv.Live(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), z, b, Sp.Rest(ts, io))) -> Shut(ru, c, Nat.add(k1, 2n), Sp.replies(io), most):
  (+o, ec) = l
  (Nat.add(k1, 1n), (Lv.Vars(z, o), (Lv.Mem(z), (b, (Sp.Rest(ts, io), (K.add.succ(k1, 1n), ({==},
    Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, 1n), c, most), Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), Md.Cfg.on{Lv.Vars(z, o), Lv.Mem(z), b, Sp.Rest(ts, io)},
      steps.add(ru, k1, 1n, c, most), ec))))))))

def host.serve.over.in(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  +m5: Mm.Buffers, esrv: {Sure.Step(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), most) == Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most) : Md.Cfg},
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +l45: Lo.Lows(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5), hshut: Shut(ru, c, Nat.add(k1, 2n), Sp.replies(io), most)) ->
  HostServed(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  +l15 = Lo.join([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m1, m4, m5, l14, l45)
  +l05 = Lo.join(ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc)), m, m1, m5, l1, l15)
  +g5 = Lo.big.move(m4, m5, g4, Lo.size(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 0, l45))
  +one5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 1, 0, l45, {==}, one4)
  +r5_5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 5, 0, l45, {==}, r5_4)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m4, 3, 4), Some{two}, Lo.other(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 3, 4, l45, {==}), r4_4)
  +ec : {Sure.Steps(ru, Nat.add(k1, 2n), c, most) == Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(ru, Nat.add(k1, 2n), c, most), Sure.Step(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), most), Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most),
      steps.add(ru, k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (m5, (List.append(&2, Lo.Low, ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc))), (ts2,
    ((Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), hshut),
     (ec, (l05, (g5, (one5, (r5_5, (r4_5, hkept)))))))))))

def host.serve.over.go(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  hsrv: Qr.Served(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, acc, Sp.Rest(ts2, io), most, st, x1, y1),
  hshut: Shut(ru, c, Nat.add(k1, 2n), Sp.replies(io), most)) ->
  HostServed(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  (+m5, (esrv, (hkept, l45))) = hsrv
  host.serve.over.in(ru, c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, io, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, m5, esrv, hkept, l45, hshut)

def host.serve.over(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  r0_4: Ov.Reads(m4, 0, 0, st), r3_4: Ov.Reads(m4, 0, 3, x1), r4c_4: Ov.Reads(m4, 0, 4, y1),
  hst: Aw.Stopped(Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io))) ->
  HostServed(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  (+left2, (+b2, (+ts2, +hlive))) = hst
  host.serve.over.go(ru, c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, io, most,
    hk1, l1, m4, l14, g4, one4, r5_4, r4_4,
    Qr.over(ru, Sure.Step(ru, Sure.Steps(ru, k1, c, most), most), m4, left2, U32.add(pc, 4), fp, alt, sp, two, acc, b2, Sp.Rest(ts2, io), most, st, x1, y1, g4, hlive, r0_4, r3_4, r4c_4),
    shut.of(ru, c, k1, T.Kept{0, left2, U32.add(pc, 4), fp, alt, sp, two, acc, m4}, b2, ts2, io, most, hlive))

def host.serve.woke(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +io: Sp.Streams, +most: U32,
  woke: Woke5(ru, c, m, pc, fp, alt, sp, two, acc, io, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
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
  host.serve.over(ru, c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, io, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, r0_4, r3_4, r4c_4,
    Qr.ending(ru, Sure.Steps(ru, k1, c, most), left, two, pc, fp, alt, sp, acc, m1, U32.add(pc, 4), fp, alt, sp, acc, m4, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup,
      Qr.none(ru, 70, two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, True{}, U32.add(pc, 4), fp, alt, sp, acc, st, x1, x2, fp, m4,
        fins(m1)(ws1)(l1), Ch.host(two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, m2, m3, m4, hw1, hw2, hw3), ({==}, {==}), {==})))

def host.serve(+ru: Qr.Rule, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, y1, Sp.Streams{gs, xs, qs}, most):
  host.serve.woke(ru, c, m, pc, fp, alt, sp, two, acc, st, x1, x2, y1, y2, Sp.Streams{gs, xs, qs}, most,
    wake5(ru, c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most, hcalm, r5, nz, hat), fins)
