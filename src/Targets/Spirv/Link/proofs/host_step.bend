import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hs
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ./buffers.bend as Bf
import ./step.bend as Sp
import ../../../../Shared/proofs/nums.bend as Nu

# Host interaction steps: status 1..6 via Ma.Op.host, Aw.ending, and Ac.over
# ==========================================================================
#
# Word 5 of control is 0 at start and is never written by the machine or host,
# so Reg.answer() (= Ref.reg{2}, control words 4 and 5) always has hi = 0.

# Boot, grow and turn read both halves of the answer after waking.
# Preserve the answer as well as the high zero word.
def Woke45(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.Up(Sure.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)))))))>>>>>>

def idle45.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(c, most) == Sure.After(0, a, Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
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
        (Aw.kept.move(Sure.Step(c, most), Sure.Idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))), Na.bits.le(t)))))))))))))

def idle45.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (+m5, (e, (k, l))) = h
  idle45.of(c, m, pc, fp, alt, sp, two, acc, ans, ts, io, most, a, n, g, nz, one, r4c, r5, r4, m5, e, k, l)

def idle45.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (+a, i) = h3
  (+n, j) = h4
  idle45.in(c, m, pc, fp, alt, sp, two, acc, ans, ts, io, most, a, n, g, nz, one, r4c, r5, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j))

def wake45.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r4c, (r5, (l, h))))))))))))
    case False{}:
      idle45.at(c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, io, most, g, nz, st, one, r4c, r5, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake45(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +io: Sp.Streams, +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Sp.At(c, m, pc, fp, alt, sp, two, acc, io)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake45.of(up, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, io, most, g, st, one, r4c, r5, r4, nz, l, h5)

# as Woke45, right after the host has served: no step is needed, and no turn of the dispatch was taken yet
def Begun45(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.First(Sure.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io)))))))>>>>>>

def begun45(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +io: Sp.Streams, +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  h: Aw.Begun(c, m, pc, fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io))) ->
  Begun45(c, m, pc, fp, alt, sp, two, acc, ans, io, most):
  (+left, (+b, (+ts, u))) = h
  (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, (k, (r4c, (r5, u)))))))))))

# Preserving control word 5 == 0 across Aw.wake
# ---------------------------------------------

def Woke5(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 5, 0), Aw.Up(Sure.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io))))))>>>>>>

def idle5.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  +m5: Mm.Buffers, e: {Sure.Step(c, most) == Sure.After(0, a, Md.Serve(0, m5, a, n, Sp.Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, io, most):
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
      (Aw.kept.move(Sure.Step(c, most), Sure.Idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Sp.Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io)), Ov.next(m5, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))), Na.bits.le(t))))))))))))

def idle5.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Sp.Rest(ts, io), most, 0, a, n)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, (e, (k, l))) = h
  idle5.of(c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, r5, m5, e, k, l)

def idle5.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, i) = h3
  (+n, j) = h4
  idle5.in(c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, r5,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Sp.Rest(ts, io), most, 0, a, n, g, l, st, i, j))

def wake5.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Sp.Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r5, (l, h)))))))))))
    case False{}:
      idle5.at(c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, r5, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

# LAW: waking from Aw.At preserves both Aw.Calm and control word 5 == 0
def wake5(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke5(c, m, pc, fp, alt, sp, two, acc, Sp.Streams{gs, xs, qs}, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake5.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, Sp.Streams{gs, xs, qs}, most, g, st, one, r4, r5, nz, l, h5)

# Executing Ma.Op.host to Md.Serve
# --------------------------------

# after k steps the host has stopped, and before the last one the machine ran and had made no request more than qs
def Shut(-c: Md.Cfg, +k: Nat, -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, r =>
    K.P2({k == 1n+j : Nat}, K.P2({Md.Rest.reqs(r) == qs : Md.Bytes()}, {Sure.Steps(j, c, most) == Md.Cfg.on{vs, mb, b, r} : Md.Cfg}))>>>>>

def Stop(-c: Md.Cfg, +k: Nat, -o: Oc.Outcome, -qs: Md.Bytes(), -most: U32) -> Data:
  K.P2(Shut(c, k, qs, most), {Sure.Steps(k, c, most) == Md.Cfg.end{o} : Md.Cfg})

def HostServed(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +y1: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(K.P2(L.Le(k, 3n), Shut(c, k, Sp.replies(io), most)), K.P2({Sure.Steps(k, c, most) == Sure.After(st, x1, Md.Serve(st, m5, x1, y1, Sp.Rest(ts, io), most), most) : Md.Cfg},
      K.P2(Lo.Lows(ws, m, m5), K.P2(Lo.Big(m5), K.P2(Ov.Reads(m5, 0, 1, 0), K.P2(Ov.Reads(m5, 0, 5, 0),
        K.P2(Ov.Reads(m5, 3, 4, two), Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc))))))))>>>>

def steps.add(a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Sure.Steps(Nat.add(a, b), c, most) == Sure.Steps(b, Sure.Steps(a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, Sure.Step(c, most), most)

# such an end after k1 steps more
def stop.after(+k1: Nat, +k2: Nat, +c: Md.Cfg, +o: Oc.Outcome, +qs: Md.Bytes(), +most: U32, h: Stop(Sure.Steps(k1, c, most), k2, o, qs, most)) -> Stop(c, Nat.add(k1, k2), o, qs, most):
  ((+j, (+vs, (+mb, (+b, (+r, (ek, (hq, on))))))), e) = h
  ((Nat.add(k1, j), (vs, (mb, (b, (r, ((%Equal.sym(Nat, k2, 1n+j, ek) : {Nat.add(k1, _) == 1n+Nat.add(k1, j) : Nat}; K.add.succ(k1, j)),
    (hq, Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, j), c, most), Sure.Steps(j, Sure.Steps(k1, c, most), most), Md.Cfg.on{vs, mb, b, r}, steps.add(k1, j, c, most), on)))))))),
    Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Md.Cfg.end{o}, steps.add(k1, k2, c, most), e))

# the last step after k1 and one more
def shut.of(+c: Md.Cfg, +k1: Nat, +z: T.Kept, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  l: Lv.Live(Sure.Step(Sure.Steps(k1, c, most), most), z, b, Sp.Rest(ts, io))) -> Shut(c, Nat.add(k1, 2n), Sp.replies(io), most):
  (+o, ec) = l
  (Nat.add(k1, 1n), (Lv.Vars(z, o), (Lv.Mem(z), (b, (Sp.Rest(ts, io), (K.add.succ(k1, 1n), ({==},
    Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, 1n), c, most), Sure.Step(Sure.Steps(k1, c, most), most), Md.Cfg.on{Lv.Vars(z, o), Lv.Mem(z), b, Sp.Rest(ts, io)},
      steps.add(k1, 1n, c, most), ec))))))))

def host.serve.over.in(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  +m5: Mm.Buffers, esrv: {Sure.Step(Sure.Step(Sure.Steps(k1, c, most), most), most) == Sure.After(st, x1, Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most), most) : Md.Cfg},
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  +l45: Lo.Lows(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5), hshut: Shut(c, Nat.add(k1, 2n), Sp.replies(io), most)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  +l15 = Lo.join([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m1, m4, m5, l14, l45)
  +l05 = Lo.join(ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc)), m, m1, m5, l1, l15)
  +g5 = Lo.big.move(m4, m5, g4, Lo.size(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 0, l45))
  +one5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 1, 0, l45, {==}, one4)
  +r5_5 = Ov.low(m4, m5, U32.add(pc, 4), fp, alt, sp, acc, 5, 0, l45, {==}, r5_4)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m4, 3, 4), Some{two}, Lo.other(Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc), m4, m5, 3, 4, l45, {==}), r4_4)
  +ec : {Sure.Steps(Nat.add(k1, 2n), c, most) == Sure.After(st, x1, Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, 2n), c, most), Sure.Step(Sure.Step(Sure.Steps(k1, c, most), most), most), Sure.After(st, x1, Md.Serve(st, m5, x1, y1, Sp.Rest(ts2, io), most), most),
      steps.add(k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (m5, (List.append(&2, Lo.Low, ws1, List.append(&2, Lo.Low, [Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], Ov.Keeps(U32.add(pc, 4), fp, alt, sp, acc))), (ts2,
    ((Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), hshut),
     (ec, (l05, (g5, (one5, (r5_5, (r4_5, hkept)))))))))))

def host.serve.over.go(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +ts2: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  hsrv: Ac.Served(Sure.Step(Sure.Steps(k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, acc, Sp.Rest(ts2, io), most, st, x1, y1),
  hshut: Shut(c, Nat.add(k1, 2n), Sp.replies(io), most)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  (+m5, (esrv, (hkept, l45))) = hsrv
  host.serve.over.in(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, io, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, m5, esrv, hkept, l45, hshut)

def host.serve.over(+c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +k1: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +st: U32, +x1: U32, +y1: U32,
  +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 1n), l1: Lo.Lows(ws1, m, m1),
  +m4: Mm.Buffers, l14: Lo.Lows([Lo.Low{3, x1}, Lo.Low{4, y1}, Lo.Low{0, st}], m1, m4),
  +g4: Lo.Big(m4), one4: Ov.Reads(m4, 0, 1, 0), r5_4: Ov.Reads(m4, 0, 5, 0), r4_4: Ov.Reads(m4, 3, 4, two),
  r0_4: Ov.Reads(m4, 0, 0, st), r3_4: Ov.Reads(m4, 0, 3, x1), r4c_4: Ov.Reads(m4, 0, 4, y1),
  hst: Aw.Stopped(Sure.Step(Sure.Steps(k1, c, most), most), m4, U32.add(pc, 4), fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io))) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
  (+left2, (+b2, (+ts2, +hlive))) = hst
  host.serve.over.go(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, ts2, io, most,
    hk1, l1, m4, l14, g4, one4, r5_4, r4_4,
    Ac.over(Sure.Step(Sure.Steps(k1, c, most), most), m4, left2, U32.add(pc, 4), fp, alt, sp, two, acc, b2, Sp.Rest(ts2, io), most, st, x1, y1, g4, hlive, r0_4, r3_4, r4c_4),
    shut.of(c, k1, T.Kept{0, left2, U32.add(pc, 4), fp, alt, sp, two, acc, m4}, b2, ts2, io, most, hlive))

# the turn that asks for the status st with x1 in the word 3 is no question for pages of the memory, or the host gives only what the program asks for
def quiet.status(+m: Mm.Buffers, +st: U32, +x1: U32, +most: U32, r0: Ov.Reads(m, 0, 0, st), r3: Ov.Reads(m, 0, 3, x1), h: {(Sure.Question.of(st, x1) && Md.Gives(most)) == False{} : Bool}) -> {(Sure.Question(m) && Md.Gives(most)) == False{} : Bool}:
  %Equal.sym(U32, Sv.Spirv.control(m, 0), st, Lo.control(m, 0, st, r0)) : {(Sure.Question.of(_, Sv.Spirv.control(m, 3)) && Md.Gives(most)) == False{} : Bool}
  %Equal.sym(U32, Sv.Spirv.control(m, 3), x1, Lo.control(m, 3, x1, r3)) : {(Sure.Question.of(st, _) && Md.Gives(most)) == False{} : Bool}
  h

def host.serve.woke(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +io: Sp.Streams, +most: U32,
  woke: Woke5(c, m, pc, fp, alt, sp, two, acc, io, most),
  hn: {(Sure.Question.of(st, x1) && Md.Gives(most)) == False{} : Bool},
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, io, most):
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
  host.serve.over(c, m, m1, ws1, k1, pc, fp, alt, sp, two, acc, st, x1, y1, io, most, hk1, l1, m4, l14, g4, one4, r5_4, r4_4, r0_4, r3_4, r4c_4,
    Aw.ending(Sure.Steps(k1, c, most), left, two, pc, fp, alt, sp, acc, m1, U32.add(pc, 4), fp, alt, sp, acc, m4, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup,
      D.none(70, two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, True{}, U32.add(pc, 4), fp, alt, sp, acc, st, x1, x2, fp, m4,
        fins(m1)(ws1)(l1), Ch.host(two, pc, fp, alt, sp, acc, 0, st, x1, x2, y1, y2, m1, m2, m3, m4, hw1, hw2, hw3), ({==}, {==})),
      quiet.status(m4, st, x1, most, r0_4, r3_4, hn)))

# LAW: Ma.Op.host advances Aw.At to Md.Serve(st, m5, x1, y1, ...) in <= 3 model steps
def host.serve(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +st: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hcalm: Aw.Calm(m, two), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  hat: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs),
  hn: {(Sure.Question.of(st, x1) && Md.Gives(most)) == False{} : Bool},
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, fp, 70, 0, st, x1, x2, y1, y2)) ->
  HostServed(c, m, pc, fp, alt, sp, two, acc, st, x1, y1, Sp.Streams{gs, xs, qs}, most):
  host.serve.woke(c, m, pc, fp, alt, sp, two, acc, st, x1, x2, y1, y2, Sp.Streams{gs, xs, qs}, most,
    wake5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most, hcalm, r5, nz, hat), hn, fins)

# Resuming a dispatch from Md.Next (helper for statuses 1, 3, 4)
# -------------------------------------------------------------

def next.at(+c: Md.Cfg, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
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
  (m2, (Ov.Given(t), (lr, ((g2, (r0, (one2, r4_2))), (r5_2, (True{}, (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts), (hlive, Na.bits.le(t)))))))))))

def next.at4(+c: Md.Cfg, +m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  ec: {c == Md.Next(m, Md.Rest{ts, gs, xs, qs}) : Md.Cfg},
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), +one: Ov.Reads(m, 0, 1, 0), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), +r4: Ov.Reads(m, 3, 4, two),
  hkept: Ov.Kept(m, pc, fp, alt, sp, acc)) ->
  Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.Begun(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs)))))>>:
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
  +hlive = Aw.fresh.move(c, Md.Next(m, Md.Rest{ts, gs, xs, qs}), Ov.Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), ec,
    Ov.next.fresh(m, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g, nz, one, r4, hkept))
  (m2, (Ov.Given(t), (lr, ((g2, (r0, (one2, r4_2))), (r4c_2, (r5_2, (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts), (hlive, Na.bits.le(t)))))))))))

# Status 5 (out of memory), 6 (no result), 2 (halt), 3 (ask)
# ----------------------------------------------------------

# LAW: status 5 ends with Outcome.out_of_memory in <= 3 steps
def serve.oom(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +x1: U32, +y1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 5, x1, y1, Sp.Streams{gs, xs, qs}, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Stop(c, k, Oc.Outcome.out_of_memory{}, qs, most))>:
  (+k, (_, (_, (_, ((hk, sh), (ec, _)))))) = hs
  (k, (hk, (sh, ec)))

# LAW: status 6 ends with Outcome.no_result in <= 3 steps
def serve.none(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +x1: U32, +y1: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 6, x1, y1, Sp.Streams{gs, xs, qs}, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Stop(c, k, Oc.Outcome.no_result{}, qs, most))>:
  (+k, (_, (_, (_, ((hk, sh), (ec, _)))))) = hs
  (k, (hk, (sh, ec)))

# LAW: status 2 with valid Spirv.said ends with Outcome.halt in <= 3 steps
def serve.halt(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +out: List<&2, Word(8n)>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 2, a, n, Sp.Streams{gs, xs, qs}, most),
  fsaid: @+m5: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> Lo.Lows(ws, m, m5) -> {Sv.Spirv.said(m5, a, n) == Some{out} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Stop(c, k, Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}, qs, most))>:
  (+k, (+m5, (+ws, (+ts, ((hk, sh), (ec, (l, _))))))) = hs
  +es = fsaid(m5)(ws)(l)
  (k, (hk, (sh, Equal.trans(Md.Cfg, Sure.Steps(k, c, most), Md.Halt(Sv.Spirv.said(m5, a, n), Md.Rest{ts, gs, xs, qs}),
    Md.Cfg.end{Oc.Outcome.halt{List.reverse(&2, List<&2, Word(8n)>, qs), out}}, ec,
    Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Md.Cfg, o => Md.Halt(o, Md.Rest{ts, gs, xs, qs}), Sv.Spirv.said(m5, a, n), Some{out}, es)))))

# in k steps the program asks q: j steps after c it runs without the request, one step later the host makes it and starts a dispatch with the
# buffers ms, and in the r steps that are left the cells stay as they are
def Posed(-c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +q: List<&2, Word(8n)>, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, j => Sigma<&2, &2, Nat, r => Sigma<&2, &2, Mm.Buffers, ms => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts => Sigma<&2, &2, List<&2, U32>, vs => Sigma<&2, &2, Mm.Buffers, mb => Sigma<&2, &2, Nat, b => Sigma<&2, &2, Md.Rest, s =>
    K.P2({k == Nat.add(1n+j, r) : Nat}, K.P2({Md.Rest.reqs(s) == Sp.replies(io) : Md.Bytes()}, K.P2({Sure.Steps(j, c, most) == Md.Cfg.on{vs, mb, b, s} : Md.Cfg},
      K.P2({Sure.Steps(1n+j, c, most) == Md.Next(ms, Md.Rest{ts, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}}) : Md.Cfg}, {Mm.Buffers.at(m2, 1) == Mm.Buffers.at(ms, 1) : Maybe<&2, Mm.Buffer>}))))>>>>>>>>

def posed.after(+k1: Nat, +k2: Nat, +c: Md.Cfg, +m2: Mm.Buffers, +q: List<&2, Word(8n)>, +io: Sp.Streams, +most: U32, h: Posed(Sure.Steps(k1, c, most), k2, m2, q, io, most)) -> Posed(c, Nat.add(k1, k2), m2, q, io, most):
  (+j, (+r, (+ms, (+ts, (+vs, (+mb, (+b, (+s, (ek, (hq, (on, (en, hm)))))))))))) = h
  (Nat.add(k1, j), (r, (ms, (ts, (vs, (mb, (b, (s, (
    (%Equal.sym(Nat, k2, Nat.add(1n+j, r), ek) : {Nat.add(k1, _) == 1n+Nat.add(Nat.add(k1, j), r) : Nat};
      Equal.trans(Nat, Nat.add(k1, 1n+Nat.add(j, r)), 1n+Nat.add(k1, Nat.add(j, r)), 1n+Nat.add(Nat.add(k1, j), r), K.add.succ(k1, Nat.add(j, r)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(k1, Nat.add(j, r)), Nat.add(Nat.add(k1, j), r), Equal.sym(Nat, Nat.add(Nat.add(k1, j), r), Nat.add(k1, Nat.add(j, r)), K.add.assoc(k1, j, r))))),
    (hq, (Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, j), c, most), Sure.Steps(j, Sure.Steps(k1, c, most), most), Md.Cfg.on{vs, mb, b, s}, steps.add(k1, j, c, most), on),
      ((%K.add.succ(k1, j) : {Sure.Steps(_, c, most) == Md.Next(ms, Md.Rest{ts, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}}) : Md.Cfg};
        Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, 1n+j), c, most), Sure.Steps(1n+j, Sure.Steps(k1, c, most), most), Md.Next(ms, Md.Rest{ts, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}}), steps.add(k1, 1n+j, c, most), en)), hm))))))))))))

def posed.more(+k: Nat, +n: Nat, +c: Md.Cfg, +m1: Mm.Buffers, +m2: Mm.Buffers, +q: List<&2, Word(8n)>, +io: Sp.Streams, +most: U32, same: Bf.Same(m1, m2, 1), h: Posed(c, k, m1, q, io, most)) -> Posed(c, Nat.add(k, n), m2, q, io, most):
  (+j, (+r, (+ms, (+ts, (+vs, (+mb, (+b, (+s, (ek, (hq, (on, (en, hm)))))))))))) = h
  (j, (Nat.add(r, n), (ms, (ts, (vs, (mb, (b, (s, (
    (%Equal.sym(Nat, k, Nat.add(1n+j, r), ek) : {Nat.add(_, n) == Nat.add(1n+j, Nat.add(r, n)) : Nat}; K.add.assoc(1n+j, r, n)),
    (hq, (on, (en, Bf.trans(1, m2, m1, ms, same, hm)))))))))))))

def posed.at(+c: Md.Cfg, +k: Nat, +m5: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +q: List<&2, Word(8n)>, +io: Sp.Streams, +most: U32, h: Shut(c, k, Sp.replies(io), most),
  +e: {Sure.Steps(k, c, most) == Md.Next(m5, Md.Rest{ts, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}}) : Md.Cfg}) -> Posed(c, k, m5, q, io, most):
  (+j, (+vs, (+mb, (+b, (+r, (+ek, (hq, on))))))) = h
  (j, (0n, (m5, (ts, (vs, (mb, (b, (r, ((%Equal.sym(Nat, Nat.add(1n+j, 0n), 1n+j, K.add.zero(1n+j)) : {k == _ : Nat}; ek), (hq, (on,
    ((%ek : {Sure.Steps(_, c, most) == Md.Next(m5, Md.Rest{ts, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}}) : Md.Cfg}; e), {==}))))))))))))

def serve.ask.go(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +q: List<&2, Word(8n)>, +io: Sp.Streams, +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), hp: Posed(c, k, m5, q, io, most),
  hnext: Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m5, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.At(Sure.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}))))>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
    K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      K.P2(Posed(c, k0, m2, q, io, most), Aw.At(Sure.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, Sp.grants(io), Sp.inputs(io), Con{q, Sp.replies(io)}))))))>>>:
  (+m2, (+ws2, (+l2, (hcalm2, (r5_2, hat2))))) = hnext
  (k, (m2, (List.append(&2, Lo.Low, ws, ws2), (hk, (Lo.join(ws, ws2, m, m5, m2, l, l2), (hcalm2, (r5_2, ((%K.add.zero(k) : Posed(c, _, m2, q, io, most); posed.more(k, 0n, c, m5, m2, q, io, most, Bf.low(ws2, m5, m2, 1, {==}, l2), hp)), hat2))))))))

# LAW: status 3 with valid Spirv.said appends the request and resumes Aw.At in <= 3 steps
def serve.ask(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +q: List<&2, Word(8n)>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 3, a, n, Sp.Streams{gs, xs, qs}, most),
  fsaid: @+m5: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> Lo.Lows(ws, m, m5) -> {Sv.Spirv.said(m5, a, n) == Some{q} : Maybe<&2, List<&2, Word(8n)>>}) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 5, 0),
      K.P2(Posed(c, k, m2, q, Sp.Streams{gs, xs, qs}, most), Aw.At(Sure.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, xs, Con{q, qs}))))))>>>:
  (+k, (+m5, (+ws, (+ts, ((hk, hsh), (ec, (+l, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +ec2 : {Sure.Steps(k, c, most) == Md.Next(m5, Md.Rest{ts, gs, xs, Con{q, qs}}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most), Md.Ask(Sv.Spirv.said(m5, a, n), m5, Md.Rest{ts, gs, xs, qs}), Md.Next(m5, Md.Rest{ts, gs, xs, Con{q, qs}}), ec,
      Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Md.Cfg, o => Md.Ask(o, m5, Md.Rest{ts, gs, xs, qs}), Sv.Spirv.said(m5, a, n), Some{q}, fsaid(m5)(ws)(l)))
  serve.ask.go(c, m, m5, ws, k, pc, fp, alt, sp, two, acc, q, Sp.Streams{gs, xs, qs}, most, hk, l, posed.at(c, k, m5, ts, q, Sp.Streams{gs, xs, qs}, most, hsh, ec2),
    next.at(Sure.Steps(k, c, most), m5, ts, gs, xs, Con{q, qs}, U32.add(pc, 4), fp, alt, sp, two, acc, ec2, g5, nz, one5, r5_5, r4_5, hkept))

# Status 1 (input / response): yield and short query
# --------------------------------------------------

# LAW: status 1 with empty input list yields with reversed requests in <= 3 steps
def serve.input.yield(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +qs: Md.Bytes(), +most: U32,
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, Sp.Streams{gs, Nil{}, qs}, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Sure.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.yield{List.reverse(&2, List<&2, Word(8n)>, qs)}} : Md.Cfg})>:
  (+k, (_, (_, (_, ((hk, _), (ec, _)))))) = hs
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
      Aw.Begun(Sure.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs)))))>>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws0 =>
    K.P2(L.Le(k0, 3n), K.P2(Lo.Lows(ws0, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, lenx), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.Begun(Sure.Steps(k0, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs))))))>>>:
  (+m2, (+ws2, (l2, (hcalm2, (r4c2, (r5_2, hat2)))))) = hnext
  +l56 : Lo.Lows([Lo.Low{4, lenx}], m5, m6) = (m6, ({==}, (w4, {==})))
  +l02 = Lo.join(ws, List.append(&2, Lo.Low, [Lo.Low{4, lenx}], ws2), m, m5, m2, l, Lo.join([Lo.Low{4, lenx}], ws2, m5, m6, m2, l56, l2))
  (k, (m2, (List.append(&2, Lo.Low, ws, List.append(&2, Lo.Low, [Lo.Low{4, lenx}], ws2)),
    (hk, (l02, (hcalm2, (r4c2, (r5_2, hat2))))))))

# LAW: status 1 when len(x) does not fit in 32 bits ends in out_of_memory in <= 3 steps
def serve.input.oom(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hno: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == False{} : Bool},
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, Sp.Streams{gs, Con{x, rest}, qs}, most)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), Stop(c, k, Oc.Outcome.out_of_memory{}, qs, most))>:
  (+k, (+m5, (+ws, (+ts, ((hk, sh), (ec, _)))))) = hs
  (k, (hk, (sh,
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most),
      Md.Input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m5, a, n, x, rest, ts, gs, qs),
      Md.Cfg.end{Oc.Outcome.out_of_memory{}}, ec,
      (%Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), False{}, hno) :
        {Md.Input.if(_, m5, a, n, x, rest, ts, gs, qs) == Md.Cfg.end{Oc.Outcome.out_of_memory{}} : Md.Cfg}; {==})))))

# LAW: status 1 when len(x) fits in 32 bits and n < U32.from_nat(len(x)) writes len(x) to word 4 and keeps Con{x, rest}
def serve.input.short(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +a: U32, +n: U32, +gs: List<&2, Maybe<&2, Nat>>, +x: List<&2, Word(8n)>, +rest: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  +hfits: {Sv.Spirv.input.fits(List.length(&2, Word(8n), x)) == True{} : Bool},
  +hshort: {U32.is_lt(n, U32.from_nat(List.length(&2, Word(8n), x))) == True{} : Bool},
  hs: HostServed(c, m, pc, fp, alt, sp, two, acc, 1, a, n, Sp.Streams{gs, Con{x, rest}, qs}, most)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, U32.from_nat(List.length(&2, Word(8n), x))), K.P2(Ov.Reads(m2, 0, 5, 0),
      Aw.Begun(Sure.Steps(k, c, most), m2, U32.add(pc, 4), fp, alt, sp, two, acc, gs, Con{x, rest}, qs))))))>>>:
  (+k, (+m5, (+ws, (+ts, ((hk, _), (ec, (l, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +lenx = U32.from_nat(List.length(&2, Word(8n), x))
  +m6 = Sv.Spirv.with_control(m5, 4, lenx)
  +w4 = Lo.wrote(m5, 4, lenx, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, lenx, m6, 0, w4))
  +one6 = Ov.stays(m5, 4, lenx, m6, 1, 0, w4, {==}, one5)
  +r4c6 = W.there(m5, 0, 4, lenx, m6, w4)
  +r5_6 = Ov.stays(m5, 4, lenx, m6, 5, 0, w4, {==}, r5_5)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, lenx, m6, 3, 4, w4, {==}), r4_5)
  +hkept6 = kept.stay4(m5, lenx, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept)
  +ec1 : {Sure.Steps(k, c, most) == Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most),
      Md.Input.if(Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), m5, a, n, x, rest, ts, gs, qs),
      Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}), ec,
      (%Equal.sym(Bool, Sv.Spirv.input.fits(List.length(&2, Word(8n), x)), True{}, hfits) :
        {Md.Input.if(_, m5, a, n, x, rest, ts, gs, qs) == Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}) : Md.Cfg}; {==}))
  +ec2 : {Sure.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most),
      Md.Next.if(Sv.Spirv.put(m5, a, n, x), Md.Rest{ts, gs, Bool.pick(Md.Bytes(), Sv.Spirv.is_short(x, n), Con{x, rest}, rest), qs}),
      Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}), ec1,
      (%Equal.sym(Bool, U32.is_lt(n, lenx), True{}, hshort) :
        {Md.Next.if(Bool.pick(Maybe<&2, Mm.Buffers>, _, Some{m6}, Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(m6, 1), +b => Bool.pick(Maybe<&2, Mm.Buffers>, Sv.Spirv.has(b, a, lenx), Some{Mm.Buffers.with(m6, 1, Sv.Spirv.write(x, Ln.U32.div4(a), b))}, None{}))),
          Md.Rest{ts, gs, Bool.pick(Md.Bytes(), _, Con{x, rest}, rest), qs}) == Md.Next(m6, Md.Rest{ts, gs, Con{x, rest}, qs}) : Md.Cfg}; {==}))
  serve.input.short.fin(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, lenx, gs, x, rest, qs, most, hk, l, w4,
    next.at4(Sure.Steps(k, c, most), m6, ts, gs, Con{x, rest}, qs, U32.add(pc, 4), fp, alt, sp, two, acc, lenx, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

# Status 4 (grow): buffer b grows to q2 pages, word 4 = q2, all other words preserved
# -----------------------------------------------------------------------------------

def Resize(m: Mm.Buffers, b: U32, sz: U32, ws: Tr.Tree<Word(Nu.n32())>, cs: Tr.Tree<Mm.Cell>) -> Mm.Buffers:
  Mm.Buffers.with(m, b, Mm.Buffer{sz, ws, cs})

def resize.at.same(m: Mm.Buffers, +b: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>) ->
  {Mm.Buffers.at(Resize(m, b, sz, ws, cs), b) == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}:
  W.with.same(m, b, Mm.Buffer{sz, ws, cs})

def resize.at.other(m: Mm.Buffers, +b: U32, +c: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Mm.Buffers.at(Resize(m, b, sz, ws, cs), c) == Mm.Buffers.at(m, c) : Maybe<&2, Mm.Buffer>}:
  W.with.other(m, b, Mm.Buffer{sz, ws, cs}, c, hne)

def words.resize(b2: Bool, +m: Mm.Buffers, +b: U32, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nu.n32())>, +tcs: Tr.Tree<Mm.Cell>, +k: U32, +e: {U32.is_eq(k, b) == b2 : Bool},
  +hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}) -> Bf.SameWords(m, Resize(m, b, sz2, tws, tcs), k):
  match b2 e:
    case True{} +e1:
      %Equal.sym(U32, k, b, Q.eq.of(k, b, e1)) : Bf.SameWords(m, Resize(m, b, sz2, tws, tcs), _)
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Resize(m, b, sz2, tws, tcs), b), Some{Mm.Buffer{sz2, tws, tcs}}, resize.at.same(m, b, sz2, tws, tcs)) :
        {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(Nu.n32())>, buf => Bf.Buf.words(buf), _) == Bf.BufWords(m, b) : Maybe<&2, Tr.Tree<Word(Nu.n32())>>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{Mm.Buffer{sz1, tws, tcs}}, hat) :
        {Some{tws} == Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(Nu.n32())>, buf => Bf.Buf.words(buf), _) : Maybe<&2, Tr.Tree<Word(Nu.n32())>>}
      {==}
    case False{} +e0:
      Bf.words.of.at(m, Resize(m, b, sz2, tws, tcs), k, resize.at.other(m, b, k, sz2, tws, tcs, e0))

def same2.resize(+m: Mm.Buffers, +b: U32, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nu.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}) -> Bf.SameBuf2(m, Resize(m, b, sz2, tws, tcs)):
  (words.resize(U32.is_eq(2, b), m, b, sz1, sz2, tws, tcs, 2, {==}, hat), words.resize(U32.is_eq(1, b), m, b, sz1, sz2, tws, tcs, 1, {==}, hat))

def resize.read.other(+m: Mm.Buffers, +b: U32, +c: U32, +j: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {Me.Read(Resize(m, b, sz, ws, cs), c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.bind(&2, Mm.Buffer, U32, mb, buf => Me.Read.of(buf, j)),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), c), Mm.Buffers.at(m, c), resize.at.other(m, b, c, sz, ws, cs, hne))

def resize.size.same(+m: Mm.Buffers, +b: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>) ->
  {W.Size(Resize(m, b, sz, ws, cs), b) == Some{sz} : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), b), Some{Mm.Buffer{sz, ws, cs}}, resize.at.same(m, b, sz, ws, cs))

def resize.size.other(+m: Mm.Buffers, +b: U32, +c: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>,
  hne: {U32.is_eq(c, b) == False{} : Bool}) ->
  {W.Size(Resize(m, b, sz, ws, cs), c) == W.Size(m, c) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.map(&2, Mm.Buffer, U32, buf => Mm.Buffer.size(buf), mb),
    Mm.Buffers.at(Resize(m, b, sz, ws, cs), c), Mm.Buffers.at(m, c), resize.at.other(m, b, c, sz, ws, cs, hne))

def has.mono(+sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>, +j: U32,
  hle: {U32.is_le(sz1, sz2) == True{} : Bool}, +hhas: {Me.Has(Mm.Buffer{sz1, ws, cs}, j) == True{} : Bool}) ->
  {Me.Has(Mm.Buffer{sz2, ws, cs}, j) == True{} : Bool}:
  K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, sz2),
    K.and.l(U32.is_lt(j, 1073741824), U32.is_lt(j, sz1), hhas),
    Q.lt.le.trans(j, sz1, sz2, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, sz1), hhas), hle))

def read.of.mono(ok: Bool, +sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>, +j: U32, +x: U32,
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

def resize.read.same(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +sz1: U32, +sz2: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>,
  hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz1, ws, cs}} : Maybe<&2, Mm.Buffer>},
  hle: {U32.is_le(sz1, sz2) == True{} : Bool},
  hr: {Me.Read(m, b, j) == Some{x} : Maybe<&2, U32>}) ->
  {Me.Read(Resize(m, b, sz2, ws, cs), b, j) == Some{x} : Maybe<&2, U32>}:
  +hr1 : {Me.Read.of(Mm.Buffer{sz1, ws, cs}, j) == Some{x} : Maybe<&2, U32>} =
    (%hat : {Maybe.bind(&2, Mm.Buffer, U32, _, buf => Me.Read.of(buf, j)) == Some{x} : Maybe<&2, U32>}; hr)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Resize(m, b, sz2, ws, cs), b), Some{Mm.Buffer{sz2, ws, cs}}, resize.at.same(m, b, sz2, ws, cs)) :
    {Maybe.bind(&2, Mm.Buffer, U32, _, buf => Me.Read.of(buf, j)) == Some{x} : Maybe<&2, U32>}
  read.of.mono(Me.Has(Mm.Buffer{sz1, ws, cs}, j), sz1, sz2, ws, cs, j, x, hle, {==}, hr1)

def grow.step.ok(+m: Mm.Buffers, +b: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +sz: U32, +ws: Tr.Tree<Word(Nu.n32())>, +cs: Tr.Tree<Mm.Cell>,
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
  Sigma<&2, &2, Tr.Tree<Word(Nu.n32())>, ws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, cs => {mb == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}>>:
  match mb h:
    case None{} h0:
      K.none.some(U32, Sigma<&2, &2, Tr.Tree<Word(Nu.n32())>, ws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, cs => {None{} == Some{Mm.Buffer{sz, ws, cs}} : Maybe<&2, Mm.Buffer>}>>, sz, h0)
    case Some{Mm.Buffer{+sz0, +ws, +cs}} h0:
      (ws, (cs, Equal.cong(U32, Maybe<&2, Mm.Buffer>, s => Some{Mm.Buffer{s, ws, cs}}, sz0, sz, K.some.inj(U32, sz0, sz, h0))))

