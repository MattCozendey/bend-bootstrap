import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/awake.bend as Aw
import ./may_slots.bend as Ms
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ./control.bend as Ct

# The jump that says that the machine may do the function in bulk
# ===============================================================
#
# Program.code of ../../Build/group.bend puts four words in front of the code of two functions of the collector: a jump over themselves with the bit 128, whose first number says
# which function it is. For one lane they are a jump and no more, so the code after them runs as if they were not there.

# k: the number of the function
def Words(+k: Nat) -> List<&2, U32>:
  [189, U32.from_nat(k), 0, 4]

def Is(+k: Nat, +m: Mm.Buffers, +pc: U32) -> Data:
  De.Code(Words(k), m, pc)

# The operands: two locals, which are there
# -----------------------------------------

def slot.two(+m: Mm.Buffers, +i: Nat,
  h0: Sigma<&2, &2, U32, x => {Me.Read(m, 0, St.At(i)) == Some{x} : Maybe<&2, U32>}>, h1: Sigma<&2, &2, U32, x => {Me.Read(m, 0, U32.add(St.At(i), 1)) == Some{x} : Maybe<&2, U32>}>) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Two(m, 0, St.At(i), l, h)>>:
  (+l, e0) = h0
  (+h, e1) = h1
  (l, (h, (e0, e1)))

def slot(+m: Mm.Buffers, +top: Nat, +i: Nat, +hr: Fr.Room(m, top), +hlt: Li.Le(1n+i, Fr.Frame.end(top))) -> Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Two(m, 0, St.At(i), l, h)>>:
  +in = Fr.room.in.slot(m, top, i, hr, hlt)
  slot.two(m, i, Rf.read.in(m, 0, St.At(i), K.p2.fst(W.In(m, 0, St.At(i)), W.In(m, 0, U32.add(St.At(i), 1)), in)), Rf.read.in(m, 0, U32.add(St.At(i), 1), K.p2.snd(W.In(m, 0, St.At(i)), W.In(m, 0, U32.add(St.At(i), 1)), in)))

def local.of(+m: Mm.Buffers, +i: Nat, +fp: Nat, +pc: U32, +ok: My.Yes(My.Loads(St.At(Nat.add(i, fp)))), h: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Two(m, 0, St.At(Nat.add(i, fp)), l, h)>>) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, U32.from_nat(fp), m, l, h)>>:
  (+l, (+h, two)) = h
  (l, (h, ((%St.at.place(i, fp) : My.Yes(My.Loads(_)); ok), (%St.at.place(i, fp) : O.Two(m, 0, _, l, h); two))))

def local(+m: Mm.Buffers, +i: Nat, +sp: Nat, +top: Nat, +bank: Bool, +pc: U32, +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, Nms.n16()), +hi: Li.Le(1n+i, top)) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, U32.from_nat(Fr.Fp(sp, top, bank)), m, l, h)>>:
  +fp = Fr.Fp(sp, top, bank)
  local.of(m, i, fp, pc, Ms.local.loads(m, top, sp, bank, i, hr, hsp, hi),
    slot(m, top, Nat.add(i, fp), hr, (%K.add.comm(fp, i) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, i, hsp, hi))))

# The jump
# --------

def does(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(189, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, d), fp, alt, sp, acc, d, x1, x2, fp, 0, m):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(189, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def Is.two(+m: Mm.Buffers, +pc: U32, h: F.At(m, 3, U32.add(U32.add(pc, 1), 1), 0)) -> F.At(m, 3, U32.add(pc, 2), 0):
  (%Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, {==}) : F.At(m, 3, _, 0); h)

def Is.three(+m: Mm.Buffers, +pc: U32, h: F.At(m, 3, U32.add(U32.add(U32.add(pc, 1), 1), 1), 4)) -> F.At(m, 3, U32.add(pc, 3), 4):
  (%Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==}) : F.At(m, 3, _, 4); h)

def ins(+k: Nat, +m: Mm.Buffers, +pc: U32, +fp: U32, h: Is(k, m, pc),
  hx: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, U32.from_nat(k), 0, pc, fp, m, l, h)>>, hy: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.local{}, 0, 0, pc, fp, m, l, h)>>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m, pc, fp, 189, 0, 4, xl, xh, yl, yh)>>>>:
  (h0, (h1, (h2, (h3, _)))) = h
  (+xl, (+xh, ax)) = hx
  (+yl, (+yh, ay)) = hy
  (xl, (xh, (yl, (yh, (189, (U32.from_nat(k), (0, (O.Mode.local{}, (O.Mode.local{},
    ((h0, (h1, (Is.two(m, pc, h2), Is.three(m, pc, h3)))), (({==}, ({==}, ({==}, {==}))), (ax, ay))))))))))))

def runs(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +j: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hj: L.Le(j, 1n), +s3: Bl.Same3(m, m2), +s125: Ct.Same125(m, m2), hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Sure.Steps(j, c, most), m2, left, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Sp.Rest(ts, io)),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 189, 0, 4, xl, xh, yl, yh)>>>>) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 4), c, m, acc, io, most):
  (+xl, (+xh, (+yl, (+yh, i)))) = hins
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +at2 = Aw.going(Sure.Steps(j, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m2, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, up,
    D.none(189, two, pc, fp, alt, U32.from_nat(sp), acc, 0, 4, xl, xh, yl, yh, m2, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 4, xl, xh, fp, m2,
      i, does(two, pc, fp, alt, U32.from_nat(sp), acc, 0, 4, xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+j, (m2, (hj, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Sure.Steps(1n+j, c, most), Sure.Step(Sure.Steps(j, c, most), most), Sp.steps.succ(j, c, most)) :
      Sp.At(_, m2, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, io);
    at2))))))

def room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

def woke(+k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hk: Li.Le(1n+k, top), +htop: Li.Le(1n, top),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), h: Is(k, m, pc),
  wk: Ex.WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 4), c, m, acc, io, most):
  (+hgs, (+hvs, +hsp)) = bounds
  (+j, (+m2, (+ws, (+left, (+b, (+ts, (+hj, (+lw, (calm2, (+er5, up)))))))))) = wk
  +sp = Fr.Depth(cs)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hr = room(n, top, two, s, vs, cs, bank, m2, hi2)
  runs(n, top, two, s, vs, cs, bank, c, j, m, m2, pc, acc, left, b, ts, io, most, hj, s3, Ct.same125.low(ws, m, m2, lw, er5), hi2, up,
    ins(k, m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), Bl.code.same3(Words(k), m, m2, pc, s3, h), local(m2, k, sp, top, bank, pc, hr, hsp, hk), local(m2, 0n, sp, top, bank, pc, hr, hsp, htop)))

# LAW: for one lane the jump goes over itself, in at most two steps
def step(+k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: Li.Le(1n+k, top), +htop: Li.Le(1n, top), +hgs: Li.Le(Nv.Wds.length(St.State.regs(s)), 8n), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m), h: Is(k, m, pc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs, xs, qs)) ->
  Ct.GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, 4), c, m, acc, Sp.Streams{gs, xs, qs}, most):
  (calm, (hr, _)) = hi
  +sp = Fr.Depth(cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  woke(k, n, top, two, s, vs, cs, bank, c, m, pc, acc, Sp.Streams{gs, xs, qs}, most, hk, htop, (hgs, (hvs, hsp)), hi, h,
    Ex.wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.Streams{gs, xs, qs}, most, calm, nz, at))
