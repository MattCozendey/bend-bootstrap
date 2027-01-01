import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Na
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ../../../../Shared/proofs/nums.bend as Nu

# One-step L8 execution engine and end-to-end `move`
# ==================================================
#
# Combines Aw.wake, Lows preservation, instruction decoding, Machine/proofs/does,
# and Aw.going into a single reusable step for Native instructions.

# Streams consumed by the host during a run
# ------------------------------------------------

type Streams is Data:
  Streams{grants: List<&2, Maybe<&2, Nat>>, inputs: Md.Bytes(), replies: Md.Bytes()}

def grants(r: Streams) -> List<&2, Maybe<&2, Nat>>:
  match r:
    case Streams{gs, _, _}: gs

def inputs(r: Streams) -> Md.Bytes():
  match r:
    case Streams{_, xs, _}: xs

def replies(r: Streams) -> Md.Bytes():
  match r:
    case Streams{_, _, qs}: qs

def Rest(ts: List<&2, Sv.Spirv.Round>, +io: Streams) -> Md.Rest:
  Md.Rest{ts, grants(io), inputs(io), replies(io)}

def At(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -io: Streams) -> Data:
  Aw.At(c, m, pc, fp, alt, sp, two, acc, grants(io), inputs(io), replies(io))

def InFrame(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +sp: Nat, +top: Nat, +bank: Bool, +two: U32, +acc: U32, -io: Streams) -> Data:
  At(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, io)

# One instruction which leaves both frame pointers and the stack depth intact.
def Advance(+two: U32, +pc: U32, +sp: Nat, +top: Nat, +bank: Bool, +acc: U32, +m: Mm.Buffers,
  +pc2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +depth = U32.from_nat(sp)
  S.Turns(two, pc, fp, alt, depth, acc, m, False{}, pc2, fp, alt, depth, acc2, m2)

# Waking up while preserving Aw.Calm
# ----------------------------------

def WokeCalm(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -io: Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws => Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Sv.Spirv.Round>, ts =>
    K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two), Aw.Up(Sure.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Rest(ts, io)))))>>>>>>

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
  +ts: List<&2, Sv.Spirv.Round>, +io: Streams, +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Sure.Step(c, most) == Sure.After(0, a, Md.Serve(0, m5, a, n, Rest(ts, io), most), most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, io, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  (1n, (Md.Ready(m5, t), (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Sv.Spirv.Round, ts),
    ({==}, (Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, Ov.ready(m5, t, g5)),
      (calm.ready(m5, t, two, g5, one5, r4_5),
       (Aw.kept.move(Sure.Step(c, most), Sure.Idle(Md.Shared(most), Md.Next(m5, Rest(ts, io))), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, grants(io), inputs(io), replies(io)), e, Ac.idle(Md.Shared(most), Md.Next(m5, Rest(ts, io)), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, grants(io), inputs(io), replies(io)), Ov.next(m5, ts, grants(io), inputs(io), replies(io), pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k))),
        Na.bits.le(t)))))))))))

def wake.idle.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Sv.Spirv.Round>, +io: Streams, +most: U32, +a: U32, +n: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Rest(ts, io), most, 0, a, n)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m5, h1) = h
  (e, h2) = h1
  (k, l) = h2
  wake.idle.of(c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4, m5, e, k, l)

def wake.idle(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Streams, +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Rest(ts, io)),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+a, i) = h3
  (+n, j) = h4
  wake.idle.in(c, m, pc, fp, alt, sp, two, acc, ts, io, most, a, n, g, nz, one, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Rest(ts, io), most, 0, a, n, g, l, st, i, j))

def wake.calm.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Streams, +most: U32,
  +g: Lo.Big(m), +st: Ov.Reads(m, 0, 0, 0), +one: Ov.Reads(m, 0, 1, 0), +r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Rest(ts, io)),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, io, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (l, h))))))))))
    case False{}:
      wake.idle(c, m, pc, fp, alt, sp, two, acc, left, b, ts, io, most, g, nz, st, one, r4, l, Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

# LAW: waking up from a Calm At state gives a Calm Up state in at most 1 step
def wake.calm(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)), h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  WokeCalm(c, m, pc, fp, alt, sp, two, acc, Streams{gs, xs, qs}, most):
  (g, k1) = k
  (st, k2) = k1
  (one, r4) = k2
  (+up, h1) = h
  (+left, h2) = h1
  (+b, h3) = h2
  (+ts, h4) = h3
  (l, h5) = h4
  wake.calm.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, Streams{gs, xs, qs}, most, g, st, one, r4, nz, l, h5)

# Machine state invariant (Inv)
# -----------------------------

# Space available for registers, local slots and frames.
def Limits(-gs: List<&2, Nt.Wd>, -slots: Nat, -depth: Nat, -top: Nat) -> Data:
  K.P2(St.Regs(gs), K.P2(Li.Le(slots, top), Li.Le(depth, Nu.n16())))

# A temporary at offset d must be beyond every live local and inside this frame.
def ScratchBounds(-gs: List<&2, Nt.Wd>, -vs: List<&2, Nt.Wd>, -cs: List<&2, Fr.Saved>, -d: Nat, -top: Nat) -> Data:
  K.P2(St.Regs(gs),
    K.P2(Li.Le(Nv.Wds.length(vs), d), K.P2(Li.Le(1n+d, top), Li.Le(1n+Fr.Depth(cs), Nu.n16()))))

def Inv(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Aw.Calm(m, two),
    K.P2(Fr.Room(m, top),
      K.P2(St.Is(n, s, m),
        K.P2(St.Words(vs, n, m, 0, Fr.Fp(Fr.Depth(cs), top, bank)),
          Fr.Calls(cs, n, top, m)))))

def Inv5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0))

# the size of the frames as the code has it
def inv.r4(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, h: Inv(n, top, two, s, vs, cs, bank, m)) -> Ov.Reads(m, 3, 4, two):
  ((_, (_, (_, r4))), _) = h
  r4

# Writes beyond the live locals preserve the machine state and word 5.
def r5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nu.n31(), k) == True{} : Bool}, +hge: Li.Le(6n, k), r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  +ne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, ne2)), r5)

def inv.put.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +bounds: ScratchBounds(St.State.regs(s), vs, cs, d, top),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh, m2),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m)) ->
  Inv5(n, top, two, s, vs, cs, bank, m2):
  (+hgs, (+hvs_d, (+hd_top, +hsp))) = bounds
  ((calm, (+hr, (his, (hloc, hcalls)))), r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{Nu.n64()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{Nu.n20()}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([Nv.Wds.length(St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}, Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (St.regs.le(St.State.regs(s), hgs), (hge64, Unit{})), {==})
  +hvs_k = Li.le([Nv.Wds.length(vs), d, fp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hvs_d, Unit{}), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.v{0n}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  ((St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
    (Fr.room.put(m, 0, {==}, St.At(k), rl, rh, m2, top, p, hr),
     (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
      (St.words.put.above(vs, m, 0, k, rl, rh, m2, n, fp, p, hk, hvs_k, hloc),
       Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls))))),
   r5.put.ctl(m, k, rl, rh, m2, p, hk, hge6, r5))

def inv.calm(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Inv(n, top, two, s, vs, cs, bank, m)) -> Aw.Calm(m, two):
  (calm, _) = hi
  calm

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

# LAW: Lows (plus Calm on m2) preserves Inv
def inv.low(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(ws, m, m2),
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  calm2: Aw.Calm(m2, two), hi: Inv(n, top, two, s, vs, cs, bank, m)) ->
  Inv(n, top, two, s, vs, cs, bank, m2):
  (_, h1) = hi
  (+hr, h2) = h1
  (his, h3) = h2
  (hloc, hcalls) = h3
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hgs_f = N.fits.le(Nu.n31(), Nat.add(Nv.Wds.length(St.State.regs(s)), 8n), Nu.n32(),
    Li.le([Nv.Wds.length(St.State.regs(s))], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nu.n32()}, (St.regs.le(St.State.regs(s), hgs), Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nu.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nu.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nu.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nu.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hf = N.fits.le(Nu.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.v{0n}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  (calm2,
   (Fr.room.low(ws, m, m2, top, l, hr),
    (St.is.low(ws, n, s, m, m2, l, hgs_f, his),
     (St.words.low.ctl(vs, ws, n, m, m2, fp, l, h6f, hf, hloc),
      Fr.calls.low(cs, n, top, ws, m, m2, l, hr, hsp16, hcalls)))))

# LAW: writing a new local at d = len(vs) updates Inv with Nt.Wds.snoc(vs, w)
def inv.put.snoc(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: St.Regs(St.State.regs(s)),
  +hvs: Li.Le(1n+Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nu.n16()),
  +p: W.Put(m, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh), hi: Inv(n, top, two, s, vs, cs, bank, m)) ->
  Inv(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m2):
  (calm, h1) = hi
  (+hr, h2) = h1
  (his, h3) = h2
  (hloc, hcalls) = h3
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(Nv.Wds.length(vs), fp)
  +hlt_end = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([Nv.Wds.length(vs), fp], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.k{Nu.n64()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{Nu.n64()}, Li.E.v{0n}}], Li.E.k{Nu.n20()}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([Nv.Wds.length(St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}, Li.Two{Li.E.k{Nu.n64()}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (St.regs.le(St.State.regs(s), hgs), (hge64, Unit{})), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, Nv.Wds.length(vs)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nu.n16()}}], Li.E.v{0n}, Li.E.k{Nu.n16()}, (hsp, Unit{}), {==})
  (St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
   (Fr.room.put(m, 0, {==}, St.At(k), rl, rh, m2, top, p, hr),
    (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
     (St.words.put.snoc(vs, m, 0, rl, rh, m2, n, w, fp, p, hk, rw, hloc),
      Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls)))))

# Universal single-turn step for any value-producing op appending to `vs`
# -----------------------------------------------------------------------

def steps.succ(k: Nat, +c: Md.Cfg, +most: U32) -> {Sure.Steps(1n+k, c, most) == Sure.Step(Sure.Steps(k, c, most), most) : Md.Cfg}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      steps.succ(p, Sure.Step(c, most), most)

def place.comm(+fp: Nat, +d: Nat) -> {S.Place(U32.from_nat(fp), U32.from_nat(d)) == St.At(Nat.add(d, fp)) : U32}:
  %K.add.comm(fp, d) : {S.Place(U32.from_nat(fp), U32.from_nat(d)) == St.At(_) : U32}
  Equal.sym(U32, St.At(Nat.add(fp, d)), S.Place(U32.from_nat(fp), U32.from_nat(d)), St.at.place(fp, d))

