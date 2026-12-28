import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl

# One-step L8 execution engine and end-to-end `move`
# ==================================================
#
# Combines Aw.wake, Lows preservation, instruction decoding, Machine/proofs/does,
# and Aw.going into a single reusable step for Native instructions.

# Waking up while preserving Aw.Calm
# ----------------------------------

def WokeCalm(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
    K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}))))>>>>>>

def calm.ready(+m5: Mm.Buffers, +t: Nat, +two: U32, +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r4: Ov.Reads(m5, 3, 4, two)) ->
  Aw.Calm(Md.Ready(m5, t), two):
  +m6 = Sv.Spirv.with_control(m5, 0, 0)
  +w1 = Lo.wrote(m5, 0, 0, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 0, 0, m6, 0, w1))
  +m7 = Md.Ready(m5, t)
  +w2 = Lo.wrote(m6, 2, U32.from_nat(t), g6, {==})
  +g7 = Lo.big.move(m6, m7, g6, W.size(m6, 0, 2, U32.from_nat(t), m7, 0, w2))
  +r0_6 = W.there(m5, 0, 0, 0, m6, w1)
  +r0_7 = Ov.stays(m6, 2, U32.from_nat(t), m7, 0, 0, w2, {==}, r0_6)
  +r1_6 = Ov.stays(m5, 0, 0, m6, 1, 0, w1, {==}, one5)
  +r1_7 = Ov.stays(m6, 2, U32.from_nat(t), m7, 1, 0, w2, {==}, r1_6)
  +r4_6 = Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 0, 0, m6, 3, 4, w1, {==}), r4)
  +r4_7 = Equal.trans(Maybe<&2, U32>, Me.Read(m7, 3, 4), Me.Read(m6, 3, 4), Some{two}, W.other(m6, 0, 2, U32.from_nat(t), m7, 3, 4, w2, {==}), r4_6)
  (g7, (r0_7, (r1_7, r4_7)))

def wake.idle.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (Md.Ready(m5, t), (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, Ov.ready(m5, t, g5)),
      (calm.ready(m5, t, two, g5, one5, r4_5),
       (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
          Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)),
        Na.bits.le(t)))))))))))

def wake.idle.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+m5, h1) = h
  (e, h2) = h1
  (k, l) = h2
  wake.idle.of(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, m5, e, k, l)

def wake.idle(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  wake.idle.in(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake.calm.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), +st: Ov.Reads(m, 0, 0, 0), +one: Ov.Reads(m, 0, 1, 0), +r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (l, h))))))))))
    case False{}:
      wake.idle(c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

# LAW: waking up from a Calm At state gives a Calm Up state in at most 1 step
def wake.calm(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (g, k1) = k
  (st, k2) = k1
  (one, r4) = k2
  (+up, h1) = h
  (+left, h2) = h1
  (+b, h3) = h2
  (+ts, h4) = h3
  (l, h5) = h4
  wake.calm.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, st, one, r4, nz, l, h5)

# Machine state invariant (Inv)
# -----------------------------

def Inv(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Aw.Calm(m, two),
    K.P2(Fr.Room(m, top),
      K.P2(St.Is(n, s, m),
        K.P2(St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
          Fr.Calls(cs, n, top, m)))))

# LAW: Lows (plus Calm on m2) preserves Inv
def inv.low(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  calm2: Aw.Calm(m2, two), hi: Inv(n, top, two, s, vs, cs, bank, m)) ->
  Inv(n, top, two, s, vs, cs, bank, m2):
  (_, h1) = hi
  (+hr, h2) = h1
  (his, h3) = h2
  (hloc, hcalls) = h3
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, St.State.regs(s))], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hf = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  (calm2,
   (Fr.room.low(ws, m, m2, top, l, hr),
    (St.is.low(ws, n, s, m, m2, l, hgs_f, his),
     (St.words.low.ctl(vs, ws, n, m, m2, fp, l, h6f, hf, hloc),
      Fr.calls.low(cs, n, top, ws, m, m2, l, hr, hsp16, hcalls)))))

# LAW: writing a new local at d = len(vs) updates Inv with Nt.Wds.snoc(vs, w)
def inv.put.snoc(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh), hi: Inv(n, top, two, s, vs, cs, bank, m)) ->
  Inv(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m2):
  (calm, h1) = hi
  (+hr, h2) = h1
  (his, h3) = h2
  (hloc, hcalls) = h3
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, List.length(&2, Nt.Wd, vs)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  (St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
   (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
    (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
     (St.words.put.snoc(vs, m, 0, rl, rh, m2, n, w, fp, p, hk, rw, hloc),
      Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls)))))

# Universal single-turn step for any value-producing op appending to `vs`
# -----------------------------------------------------------------------

def SnocStep(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m3),
        K.P2(Inv(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m3),
          Aw.At(Md.Steps(k, c, most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs))))>>

def steps.succ(k: Nat, +c: Md.Cfg, +most: U32) -> {Md.Steps(1n+k, c, most) == Md.Step(Md.Steps(k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(p, Md.Step(c, most), most)

def place.comm(+fp: Nat, +d: Nat) -> {S.Place(U32.from_nat(fp), U32.from_nat(d)) == St.At(Nat.add(d, fp)) : U32}:
  %K.add.comm(fp, d) : {S.Place(U32.from_nat(fp), U32.from_nat(d)) == St.At(_) : U32}
  Equal.sym(U32, St.At(Nat.add(fp, d)), S.Place(U32.from_nat(fp), U32.from_nat(d)), St.at.place(fp, d))

def snoc.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +rl: U32, +rh: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi2: Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  rw: Re.Is(n, w, rl, rh),
  can: W.Can.two(m2, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh),
  turn: @+m3: Mm.Buffers -> {T.Puts(m2, 0, S.Place(U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Nt.Wd, vs))), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>} ->
    S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m3)) ->
  SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most):
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hp2 = {(%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), St.At(Nat.add(List.length(&2, Nt.Wd, vs), fp)), place.comm(fp, List.length(&2, Nt.Wd, vs))) :
    {T.Puts(m2, 0, _, rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp) :
    {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}}
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up, turn(m3)(hp2))
  (1n+k, (m3,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m2, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), fp)), rl, rh, m3, hp, {==}), s3_1),
      (inv.put.snoc(n, top, two, s, vs, cs, bank, w, rl, rh, m2, m3, hgs, hvs, hsp, hp, rw, hi2),
       %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), steps.succ(k, c, most)) :
         Aw.At(_, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
       at3)))))

def Turn1(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +d: U32, +rl: U32, +rh: U32, +m2: Mm.Buffers) -> Type:
  @+m3: Mm.Buffers -> {T.Puts(m2, 0, S.Place(fp, d), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>} ->
    S.Turns(two, pc, fp, alt, sp, acc, m2, False{}, U32.add(pc, 4), fp, alt, sp, acc, m3)

def snoc.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m2: Mm.Buffers, hi2: Inv(n, top, two, s, vs, cs, bank, m2)) -> Fr.Room(m2, top):
  (_, h1) = hi2
  (hr, _) = h1
  hr

def snoc.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Inv(n, top, two, s, vs, cs, bank, m),
  wk: WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most),
  body: @+m2: Mm.Buffers -> @+s3: Bl.Same3(m, m2) ->
    @+hi2: Inv(n, top, two, s, vs, cs, bank, m2) ->
    (@+rl: U32 -> @+rh: U32 -> Re.Is(n, w, rl, rh) ->
      Turn1(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, m2) ->
      SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most)) ->
    SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most)) ->
  SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most):
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, up) = wk8
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Bl.same3.low(ws, m, m2, lw)
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hi2 = inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs_le, hsp, calm2, hi)
  +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top))}
  body(m2)(s3_1)(hi2)(+rl => +rh => rw => turn =>
    snoc.put(n, top, two, s, vs, cs, bank, w, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, rl, rh, hk, s3_1, hgs, hvs, hsp, hi2, up, rw,
      Fr.room.can(m2, top, Nat.add(List.length(&2, Nt.Wd, vs), fp), rl, rh, snoc.room(n, top, two, s, vs, cs, bank, m2, hi2), hlt_end), turn))

# L8 Step 4: end-to-end `move` from a local
# -----------------------------------------

def move.local.got(-R: Type, n: Re.Nums, +top: Nat, +two: U32, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +hc2: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.local{i}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(Ma.Op.move{}), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, vs))}, Nil{}), n, Nil{}), m2, pc),
  got: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => K.P2(Re.Is(n, w, xl, xh), O.Arg(O.Mode.local{}, U32.from_nat(i), 0, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2, xl, xh))>>,
  go: @+rl: U32 -> @+rh: U32 -> Re.Is(n, w, rl, rh) ->
    Turn1(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, m2) -> R) -> R:
  match n got:
    case Re.Nums{+ps, +ls} Tuple{+xl, Tuple{+xh, Tuple{rw, hx}}}:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = U32.from_nat(Fr.Fp(sp, top, bank))
      +alt = U32.from_nat(Fr.Alt(sp, top, bank))
      +d : Cd.Word32 = Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, vs))}
      +mx = Cd.Ref.mode(Cd.Ref.local{i}, U32.sub(kc, pc))
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))
      +w0 = De.Pack(Ma.Op.number(Ma.Op.move{}), 0, 1, 0)
      +w1 = U32.from_nat(i)
      +w2 : U32 = 0
      +w3 = U32.from_nat(List.length(&2, Nt.Wd, vs))
      +hy = Bl.any.arg(w0, w1, w2, w3, m2, 0, pc, fp, hc2)
      +ins = De.instr(m2, pc, fp, Ma.Op.move{}, mx, my, 0, d, Nil{}, Re.Nums{ps, ls}, O.Mode.local{}, O.Mode.const{}, xl, xh, w0, w1, {==}, {==}, {==}, hc2, hx, hy)
      go(xl)(xh)(rw)(+m3 => +hw =>
        D.one(6, two, pc, fp, alt, U32.from_nat(sp), acc, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), xl, xh, w0, w1, m2, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), xl, xh, fp, m2, m3,
          ins, V.move(xl, xh, w0, w1, m2)(two)(pc)(fp)(alt)(U32.from_nat(sp))(acc)(0)(U32.from_nat(List.length(&2, Nt.Wd, vs))), ({==}, {==}), hw))

def move.local.body(-R: Type, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +eg: {List.get(&2, Nt.Wd, vs, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +s3: Bl.Same3(m, m2),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.local{i}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(Ma.Op.move{}), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, vs))}, Nil{}), n, Nil{}), m, pc),
  hi2: Inv(n, top, two, s, vs, cs, bank, m2),
  go: @+rl: U32 -> @+rh: U32 -> Re.Is(n, w, rl, rh) ->
    Turn1(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, m2) -> R) -> R:
  (_, hi2_1) = hi2
  (_, hi2_2) = hi2_1
  (_, hi2_3) = hi2_2
  (hloc2, _) = hi2_3
  +sp = List.length(&2, Fr.Saved, cs)
  +hc2 = Bl.code.same3(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.local{i}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(Ma.Op.move{}), 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, vs))}, Nil{}), n, Nil{}), m, m2, pc, s3, hc)
  move.local.got(R, n, top, two, vs, cs, bank, i, w, m2, pc, kc, acc, hc2, Bl.local.arg(vs, i, n, m2, Fr.Fp(sp, top, bank), w, 0, pc, hloc2, eg), go)

# LAW: Give(move, Ref.local{i}, Ref.any{}, len(vs), rest) executes in <= 2 model steps,
# appending vs[i] to the current frame while preserving Inv and buffer 3.
def move.local(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +eg: {List.get(&2, Nt.Wd, vs, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Wd, vs))}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most):
  (calm, h1) = hi
  (hr, _) = h1
  (+hc, _) = hb
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  snoc.woke(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most, hgs, hvs, hsp, hi,
    wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at),
    +m2 => +s3 => +hi2 => go => move.local.body(SnocStep(n, top, two, s, vs, cs, bank, w, c, m, pc, acc, gs, xs, qs, most), n, top, two, s, vs, cs, bank, i, w, m, m2, pc, kc, acc, eg, s3, hc, hi2, go))
