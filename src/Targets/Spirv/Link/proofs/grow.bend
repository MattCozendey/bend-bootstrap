import Base
import ../../../shared/proofs/word.bend as Wp
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/divide.bend as Dv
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
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/sure.bend as Sure
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/may_answer.bend as Am
import ../../Machine/proofs/answers.bend as An
import ../../Machine/proofs/pages.bend as Pa
import ../../Machine/proofs/arrays.bend as Aa
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ar
import ./may_slots.bend as Ms
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Machine/proofs/host/act.bend as Ac
import ../../Code/impl.bend as Cd
import ./buffers.bend as Bf
import ./rel.bend as Re
import ./decode.bend as De
import ./decode_answers.bend as Dec
import ./decode_pages.bend as Dep
import ./decode_arrays.bend as Dea
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./host_step.bend as Hs
import ../../Machine/proofs/host/live.bend as Lv
import ../../../../Shared/proofs/nums.bend as Nms

# L8 machine simulation for Grow.put (cell memory b=1 and flat arrays b=2)
# ========================================================================
#
# Proves that executing Cd.Grow.put(b, x, d, t, r) matches Native's
# Nt.State.grow (b = 1) and Nt.State.flat.grow (b = 2) across all 4 branches:
#   1. x >= 65536       -> None64 (no state change, no host call)
#   2. p + x >= 65536   -> None64 (no state change, no host call)
#   3. p + x <= q       -> p, update page count p -> p + x (cached, no host call)
#   4. p + x > q        -> host status 4 (Hs.serve.grow.buf), update q -> q2,
#                          succeed with p (and p -> p + x) iff q2 >= p + x, else None64.
#
# Preserves Inv5 (Sp.Inv + control word 5 == 0), Bl.Same3 (code buffer 3),
# and SameBuf2 (buffer 2's word tree, which keeps any flat zero-tail invariant).

# 1. Core invariants, buffer-2 word preservation, and step composition
# --------------------------------------------------------------------

def inv5.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  ((_, (hr, _)), _) = hi5
  hr

# Sizes of both buffer 1 (cells) and buffer 2 (flat arrays) are unchanged
def SameSizes(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2({W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>},
       {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})

def same_sizes.refl(+m: Mm.Buffers) -> SameSizes(m, m):
  ({==}, {==})

def same_sizes.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameSizes(m, m1), h2: SameSizes(m1, m2)) -> SameSizes(m, m2):
  (a1, b1) = h1
  (a2, b2) = h2
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), a2, a1),
   Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), b2, b1))

def same_sizes.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +lw: Lo.Lows(ws, m, m2)) -> SameSizes(m, m2):
  (Lo.size(ws, m, m2, 1, lw), Lo.size(ws, m, m2, 2, lw))

def same_sizes.put(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2)) -> SameSizes(m, m2):
  (W.puts.size(m, 0, St.At(k), l0, h0, m2, 1, p), W.puts.size(m, 0, St.At(k), l0, h0, m2, 2, p))

def same_sizes.e1(+m: Mm.Buffers, +m2: Mm.Buffers, h: SameSizes(m, m2)) -> {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}:
  (a, _) = h
  a

def same_sizes.e2(+m: Mm.Buffers, +m2: Mm.Buffers, h: SameSizes(m, m2)) -> {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}:
  (_, b) = h
  b

# Multi-step execution result with extra invariant P(m2)
def StepP(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  -io: Sp.Streams, -most: U32,
  -P: Mm.Buffers -> Data) -> Data:
  +sp = Fr.Depth(cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(Bf.SameBuf2(m, m2),
          K.P2(Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2),
            K.P2(P(m2),
              Sp.InFrame(Sure.Steps(k, c, most), m2, pc2, sp, top, bank, two, acc2, io))))))>>

def step.trans.fin(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k1: Nat, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P2: Mm.Buffers -> Data,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s2_1: Bf.SameBuf2(m, m1),
  st2: StepP(b2, n, top, two, s2, vs2, cs, bank, Sure.Steps(k1, c, most), m1, pc2, acc2, io, most, P2)) ->
  StepP(Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (+k2, (+m2, (+hk2, (+s3_2, (+s2_2, (hi2, (hp2, hat2))))))) = st2
  +sp = Fr.Depth(cs)
  +hk = Li.le([k1, k2, b1, b2], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==})
  (Nat.add(k1, k2), (m2,
    (hk,
     (Bf.trans(3, m2, m1, m, s3_2, s3_1),
      (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
       (hi2,
        (hp2,
         %Equal.sym(Md.Cfg, Sure.Steps(Nat.add(k1, k2), c, most), Sure.Steps(k2, Sure.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
           Sp.InFrame(_, m2, pc2, sp, top, bank, two, acc2, io);
         hat2)))))))

def step.trans(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +gs_h1: List<&2, Maybe<&2, Nat>>, +io: Sp.Streams, +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  st1: StepP(b1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, Sp.Streams{gs_h1, Sp.inputs(io), Sp.replies(io)}, most, P1),
  f: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Bf.SameBuf2(m, m1) ->
     Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) -> P1(m1) ->
     Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc1, gs_h1, Sp.inputs(io), Sp.replies(io)) ->
     StepP(b2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, io, most, P2)) ->
  StepP(Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (+k1, (+m1, (+hk1, (+s3_1, (+s2_1, (hi1, (hp1, hat1))))))) = st1
  step.trans.fin(b1, b2, n, top, two, s2, vs2, cs, bank, c, m, m1, k1, pc2, acc2, io, most, P2, hk1, s3_1, s2_1,
    f(Sure.Steps(k1, c, most))(m1)(s3_1)(s2_1)(hi1)(hp1)(hat1))

# Continuation for a single machine turn preserving Inv5, Same3, SameBuf2, and P
def TurnCont(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, -P: Mm.Buffers -> Data, -R: Data) -> Type:
  @+m2: Mm.Buffers -> Bl.Same3(m1, m2) -> Bf.SameBuf2(m1, m2) -> Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2) -> P(m2) ->
  Sp.Advance(two, pc, Fr.Depth(cs), top, bank, acc, m1, pc2, acc2, m2) -> R

def wake.turn.go(+n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi: Sp.Inv(n, top, two, s1, vs1, cs, bank, m),
  -P: Mm.Buffers -> Data,
  woke: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +s2_1 = Bf.same2.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s1, vs1, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  f(m1)(ws1)(lw)((hi1, r5_1))(+m2 => s3_2 => s2_2 => hi2 => hp2 => turn =>
    (1n+k, (m2,
      (hk,
       (Bf.trans(3, m2, m1, m, s3_2, s3_1),
        (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
         (hi2,
          (hp2,
           %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
             Sp.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc2, io);
           Aw.going(Sure.Steps(k, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hup, turn)))))))))

def wake.turn(+n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s1, vs1, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  -P: Mm.Buffers -> Data,
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s1, vs1, cs, bank, m, hi), hsp, htop)
  wake.turn.go(n, top, two, s1, vs1, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, io, most, hgs, hvs, hsp, hi, P,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Sp.inv.calm(n, top, two, s1, vs1, cs, bank, m, hi), r5, nz, hat), f)

# A turn that reads how many pages the buffer has
# ---------------------------------------------
#
# The register for the memory is the words 34 and 35. A turn that reads them finds there what the host gave unasked, when it gives any: so it has a rule of its own (../../Machine/proofs/may_pages.bend). So has a turn that reads the
# register for the arrays, the words 38 and 39 (../../Machine/proofs/may_arrays.bend). fl: for the arrays.

# the host gives no page of the memory unasked. For the arrays: the program counts what the host gave, when there is one that gives so
def Dry(fl: Bool, +n: Re.Nums, +most: U32) -> Data:
  match fl:
    case False{}:
      {Md.Gives(most) == False{} : Bool}
    case True{}:
      Either<&2, &2, {Md.Gives(most) == False{} : Bool}, {Re.Nums.has_host(n) == True{} : Bool}>

def dry.own(fl: Bool, +n: Re.Nums, +most: U32, hw: {Re.Nums.has_host(n) == True{} : Bool}, h: {(Bool.not(fl) && Md.Gives(most)) == False{} : Bool}) -> Dry(fl, n, most):
  match fl h:
    case False{} h0:
      h0
    case True{} _:
      Inr{hw}

def u32.lt.nat(+a: Nat, +b: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}, +fb: {N.fits(Nms.n32(), b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.is_lt(_, U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.is_lt(Gr.U(a), _) == Nat.is_lt(a, b) : Bool}
  Nu.lt(a, b, fa, fb)

def p65536.eq() -> {Q.times2(Nms.n16(), 1n) == Nms.n65536() : Nat}:
  {==}

def fits32.p65536() -> {N.fits(Nms.n32(), Nms.n65536()) == True{} : Bool}:
  %p65536.eq() : {N.fits(Nms.n32(), _) == True{} : Bool}
  N.fits.more(Nms.n17(), 15n, Q.times2(Nms.n16(), 1n), Dou.fits.times2(Nms.n16(), 1n, 1n, {==}))

def u32.from_nat.p65536() -> {U32.from_nat(Nms.n65536()) == 65536 : U32}:
  %p65536.eq() : {U32.from_nat(_) == 65536 : U32}
  Equal.sym(U32, 65536, U32.from_nat(Q.times2(Nms.n16(), 1n)), Q.u32.shl(Nms.n16(), 1n))

def u32.lt.p65536(+a: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), 65536) == Nat.is_lt(a, Nms.n65536()) : Bool}:
  %Equal.sym(U32, U32.from_nat(Nms.n65536()), 65536, u32.from_nat.p65536()) : {U32.is_lt(U32.from_nat(a), _) == Nat.is_lt(a, Nms.n65536()) : Bool}
  u32.lt.nat(a, Nms.n65536(), fa, fits32.p65536())

# a number below 65536 is one as a U32 too
def page.small(+q: Nat, +l: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(q), 65536) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.from_nat(q), 65536), Nat.is_lt(q, Nms.n65536()), True{}, u32.lt.p65536(q, N.fits.more(Nms.n16(), 16n, q, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), l)))), l)

# what such a turn needs
def Tells(fl: Bool, +m: Mm.Buffers, +most: U32) -> Data:
  match fl:
    case False{}:
      {Md.Gives(most) == False{} : Bool}
    case True{}:
      Ac.Tells(m, most)

def counted.of(+m: Mm.Buffers, +q: Nat, +lq: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +r38: Ov.Reads(m, 0, 38, U32.from_nat(q)),
  h: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m, 2) == Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) -> {Sure.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38)) == True{} : Bool}:
  (+tws, (+tcs, +e)) = h
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 2), Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, e) : {Sure.Counted(_, Sv.Spirv.control(m, 38)) == True{} : Bool}
  %Equal.sym(U32, Sv.Spirv.control(m, 38), U32.from_nat(q), Lo.control(m, 38, U32.from_nat(q), r38)) : {Sure.Counted(Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(q), 65536), True{}, page.small(q, lq)) : {(_ && U32.is_eq(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q), 16384))) == True{} : Bool}
  Q.eq.same(U32.mul(U32.from_nat(q), 16384))

def counted.arrays(+n: Re.Nums, +m: Mm.Buffers, +p: Nat, h: St.Counts(True{}, m, 2, Nms.n18(), p)) -> {Sure.Counted(Mm.Buffers.at(m, 2), Sv.Spirv.control(m, 38)) == True{} : Bool}:
  (+q, (_, (+lq, (+hsz, (_, (r38, _)))))) = h
  counted.of(m, q, lq, r38, Hs.buf.split(Mm.Buffers.at(m, 2), U32.mul(U32.from_nat(q), 16384), hsz))

def tells(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +most: U32, d: Dry(fl, n, most), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Tells(fl, m, most):
  match fl s d hi:
    case False{} _ d0 _:
      d0
    case True{} _ Inl{no} _:
      Inl{no}
    case True{} Nt.State{+ws, +gs, _, _, _} Inr{hw} Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, hc}}}}, _}}}:
      Inr{counted.arrays(n, m, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), St.counts.mine(Re.Nums.has_host(n), hw, m, 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hc))}

def InsQ(+two: U32, fl: Bool, +m: Mm.Buffers, +pc: U32, +fp: U32, +n: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Data:
  match fl:
    case False{}:
      Pa.step_Ins(two, m, pc, fp, n, e, d, x1, x2, y1, y2)
    case True{}:
      Aa.step_Ins(two, m, pc, fp, n, e, d, x1, x2, y1, y2)

def TurnQ(fl: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +m2: Mm.Buffers) -> Type:
  match fl:
    case False{}:
      Pa.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp, alt, sp, acc, m2)
    case True{}:
      Aa.step_Turns(two, pc, fp, alt, sp, acc, m, False{}, pc2, fp, alt, sp, acc, m2)

def going.q(fl: Bool, +c: Md.Cfg, +left: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +pc2: U32, +m2: Mm.Buffers, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, dry: Tells(fl, m, most),
  u: Aw.Up(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}), t: TurnQ(fl, two, pc, fp, alt, sp, acc, m, pc2, m2)) -> Aw.At(Sure.Step(c, most), m2, pc2, fp, alt, sp, two, acc, gs, xs, qs):
  match fl dry t:
    case False{} n t0:
      Aw.going.read(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp, alt, sp, acc, m2, b, ts, gs, xs, qs, most, u, t0, n)
    case True{} n t0:
      Aw.going.counts(c, left, two, pc, fp, alt, sp, acc, m, pc2, fp, alt, sp, acc, m2, b, ts, gs, xs, qs, most, u, t0, n)

# the turn compares
def lt.turn.q(fl: Bool, +neg: Bool, +a: U32, +b: U32, +off: U32, +e0: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: InsQ(two, fl, m, pc, fp, Ts.Test(1, neg), e0, off, a, 0, b, 0)) -> TurnQ(fl, two, pc, fp, alt, sp, acc, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), m):
  match fl i:
    case False{} +i0:
      Pa.tests_turn(1, neg, U32.is_lt(a, b), a, 0, b, 0, m, two, pc, fp, alt, sp, acc, e0, off, i0, Ts.lt(a, 0, b, 0, m, neg, two, pc, fp, alt, sp, acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case True{} +i0:
      Aa.tests_turn(1, neg, U32.is_lt(a, b), a, 0, b, 0, m, two, pc, fp, alt, sp, acc, e0, off, i0, Ts.lt(a, 0, b, 0, m, neg, two, pc, fp, alt, sp, acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

# or it subtracts, and puts the difference in the local d
def sub.turn.q(fl: Bool, +d: U32, +x: U32, +y: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +i: InsQ(two, fl, m, pc, fp, 8, 0, d, x, 0, y, 0), +hp: {T.Puts(m, 0, S.Place(fp, d), U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +pl: My.Yes(My.Puts(two, S.Place(fp, d)))) -> TurnQ(fl, two, pc, fp, alt, sp, acc, m, U32.add(pc, 4), m2):
  match fl i:
    case False{} +i0:
      Pa.does_one(8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, U32.sub(x, y), 0, fp, m, m2, i0, V.sub(x, 0, y, 0, m)(two)(pc)(fp)(alt)(sp)(acc)(0)(d), ({==}, {==}), hp, pl)
    case True{} +i0:
      Aa.does_one(8, two, pc, fp, alt, sp, acc, 0, d, x, 0, y, 0, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, U32.sub(x, y), 0, fp, m, m2, i0, V.sub(x, 0, y, 0, m)(two)(pc)(fp)(alt)(sp)(acc)(0)(d), ({==}, {==}), hp, pl)

def TurnContQ(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, -P: Mm.Buffers -> Data, -R: Data) -> Type:
  @+m2: Mm.Buffers -> Bl.Same3(m1, m2) -> Bf.SameBuf2(m1, m2) -> Sp.Inv5(n, top, two, s2, vs2, cs, bank, m2) -> P(m2) ->
  TurnQ(fl, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, pc2, m2) -> R

def wake.turn.go.q(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi: Sp.Inv(n, top, two, s1, vs1, cs, bank, m),
  -P: Mm.Buffers -> Data,
  woke: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most),
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnContQ(fl, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +s2_1 = Bf.same2.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s1, vs1, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  f(m1)(ws1)(lw)((hi1, r5_1))(+m2 => s3_2 => s2_2 => hi2 => hp2 => turn =>
    (1n+k, (m2,
      (hk,
       (Bf.trans(3, m2, m1, m, s3_2, s3_1),
        (Bf.same2.trans(m, m1, m2, s2_1, s2_2),
         (hi2,
          (hp2,
           %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
             Sp.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, io);
           going.q(fl, Sure.Steps(k, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m1, pc2, m2, b, ts, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, tells(fl, n, top, two, s1, vs1, cs, bank, m1, most, dry, hi1), hup, turn)))))))))

def wake.turn.q(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hgs: St.Regs(St.State.regs(s1)), +hvs: Li.Le(Nv.Wds.length(vs1), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s1, vs1, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  -P: Mm.Buffers -> Data,
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnContQ(fl, n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc, io, most, P):
  (+hi, r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, Sp.inv.room(n, top, two, s1, vs1, cs, bank, m, hi), hsp, htop)
  wake.turn.go.q(fl, n, top, two, s1, vs1, s2, vs2, cs, bank, c, m, pc, acc, pc2, io, most, dry, hgs, hvs, hsp, hi, P,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
      Sp.inv.calm(n, top, two, s1, vs1, cs, bank, m, hi), r5, nz, hat), f)

# 2. Grow.put Far-offset arithmetic & PC step helpers
# --------------------------------------------------

def u32.inc.add1(+u: U32) -> {U32.inc(u) == U32.add(u, 1) : U32}:
  %Na.from.to(u) : {U32.inc(_) == U32.add(_, 1) : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(u)), Gr.U(U32.to_nat(u)), N.u32.from(U32.to_nat(u))) : {U32.inc(U32.from_nat(U32.to_nat(u))) == U32.add(_, 1) : U32}
  %Equal.sym(U32, U32.from_nat(1n+U32.to_nat(u)), Gr.U(1n+U32.to_nat(u)), N.u32.from(1n+U32.to_nat(u))) : {_ == U32.add(Gr.U(U32.to_nat(u)), 1) : U32}
  Gr.eq([U32.to_nat(u)], [], Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, {==})

def inc.n(k: Nat, u: U32) -> U32:
  match k:
    case 0n:
      u
    case 1n+p:
      U32.inc(inc.n(p, u))

def inc.n.add(k: Nat, +u: U32) -> {inc.n(k, u) == U32.add(u, Gr.U(k)) : U32}:
  match k:
    case 0n:
      Gr.eq([], [u], Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, {==})
    case 1n++p:
      Equal.trans(U32, U32.inc(inc.n(p, u)), U32.add(inc.n(p, u), 1), U32.add(u, Gr.U(1n+p)),
        u32.inc.add1(inc.n(p, u)),
        (%Equal.sym(U32, inc.n(p, u), U32.add(u, Gr.U(p)), inc.n.add(p, u)) : {U32.add(_, 1) == U32.add(u, Gr.U(1n+p)) : U32};
         Gr.eq([p], [u], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, {==})))

def far.diff(+a: Nat, +b: Nat, +rc: U32) -> {U32.sub(inc.n(Nat.add(a, b), rc), inc.n(b, rc)) == Gr.U(a) : U32}:
  %Equal.sym(U32, inc.n(Nat.add(a, b), rc), U32.add(rc, Gr.U(Nat.add(a, b))), inc.n.add(Nat.add(a, b), rc)) : {U32.sub(_, inc.n(b, rc)) == Gr.U(a) : U32}
  %Equal.sym(U32, inc.n(b, rc), U32.add(rc, Gr.U(b)), inc.n.add(b, rc)) : {U32.sub(U32.add(rc, Gr.U(Nat.add(a, b))), _) == Gr.U(a) : U32}
  Gr.eq([a, b], [rc], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.n{Li.E.v{0n}}, {==})

# LAW: all 5 relative Far jump offsets in Cd.Grow.put are exact constants (44, 36, 20, 16, 8)
def grow.far0(+rc: U32) -> {U32.shln(U32.sub(inc.n(12n, rc), inc.n(1n, rc)), 2n) == 44 : U32}:
  Equal.cong(U32, U32, d => U32.shln(d, 2n), U32.sub(inc.n(12n, rc), inc.n(1n, rc)), 11, far.diff(11n, 1n, rc))

def grow.far2(+rc: U32) -> {U32.shln(U32.sub(inc.n(10n, rc), inc.n(1n, rc)), 2n) == 36 : U32}:
  Equal.cong(U32, U32, d => U32.shln(d, 2n), U32.sub(inc.n(10n, rc), inc.n(1n, rc)), 9, far.diff(9n, 1n, rc))

def grow.far3(+rc: U32) -> {U32.shln(U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 2n) == 20 : U32}:
  Equal.cong(U32, U32, d => U32.shln(d, 2n), U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 5, far.diff(5n, 4n, rc))

def grow.far7(+rc: U32) -> {U32.shln(U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 2n) == 16 : U32}:
  Equal.cong(U32, U32, d => U32.shln(d, 2n), U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 4, far.diff(4n, 1n, rc))

def grow.far10(+rc: U32) -> {U32.shln(U32.sub(inc.n(2n, rc), rc), 2n) == 8 : U32}:
  Equal.cong(U32, U32, d => U32.shln(d, 2n), U32.sub(inc.n(2n, rc), rc), 2, far.diff(2n, 0n, rc))

# 3. Single-instruction steps and invariant updates
# -------------------------------------------------

# 3a. Scratch local writes at slot t >= len(vs), t < top (preserves Inv5, Same3, SameBuf2, and any other scratch local != t)

def nat.lt.no(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+_ hf:
      K.ff({True{} == False{} : Bool}, hf)
    case 1n+p 1n++q h0:
      nat.lt.no(p, q, h0)

def holds.low.ctl(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32,
  +l: Lo.Lows(ws, m, m2), +hge6: Li.Le(6n, k), +hfk: {N.fits(Nms.n31(), k) == True{} : Bool},
  h: W.Holds(m, 0, St.At(k), lo, hi)) -> W.Holds(m2, 0, St.At(k), lo, hi):
  St.holds.low(ws, m, m2, 0, St.At(k), lo, hi, l, St.at.far.lo(k, hfk, hge6), St.at.far.hi(k, hfk, hge6), h)

def holds.put.ctl.other(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +j: Nat, +lo: U32, +hi: U32,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hfk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hfj: {N.fits(Nms.n31(), j) == True{} : Bool},
  +hne: {Nat.is_eq(j, k) == False{} : Bool},
  h: W.Holds(m, 0, St.At(j), lo, hi)) -> W.Holds(m2, 0, St.At(j), lo, hi):
  St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(j), lo, hi, p,
    St.apart.at.ll(0, k, j, hfk, hfj, hne), St.apart.at.hl(0, k, j, hfk, hfj),
    St.apart.at.lh(0, k, j, hfk, hfj), St.apart.at.hh(0, k, j, hfk, hfj, hne), h)

# 3b. Step for Test(Ma.Op.lt{}) (op 1) and Test(Ma.Op.no{Ma.Op.lt{}}) (op 129)

def step.lt(+neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: U32, +b: U32, +off: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  -P: Mm.Buffers -> Data,
  hp: P(m),
  fp: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> P(m) -> P(m1),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  +e0: U32,
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), e0, off, a, 0, b, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most, P):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, P, +m1 => +ws1 => +lw => +hi1 => cont =>
      cont(m1)({==})(({==}, {==}))(hi1)(fp(m1)(ws1)(lw)(hp))(
        Ts.turn(1, neg, U32.is_lt(a, b), a, 0, b, 0, m1, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off,
          fins(m1)(ws1)(lw)(hi1), Ts.lt(a, 0, b, 0, m1, neg, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))))

def step.lt.q(+fl: Bool, +neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: U32, +b: U32, +off: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  -P: Mm.Buffers -> Data,
  hp: P(m),
  fp: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> P(m) -> P(m1),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  +e0: U32,
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> InsQ(two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), e0, off, a, 0, b, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, io, most, P):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn.q(fl, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, Ts.Next(neg, U32.is_lt(a, b), pc, off), io, most, dry,
    hgs, hvs, hsp, htop, hi5, hat, P, +m1 => +ws1 => +lw => +hi1 => cont =>
      cont(m1)({==})(({==}, {==}))(hi1)(fp(m1)(ws1)(lw)(hp))(
        lt.turn.q(fl, neg, a, b, off, e0, m1, two, pc, fp0, alt0, U32.from_nat(sp), acc, fins(m1)(ws1)(lw)(hi1))))

# 3c. Step for Go (Ma.Op.go, op 61)

def step.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +off: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 61, 0, off, x1, x2, y1, y2)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, off), acc, io, most, m2 => SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, off), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => hi1 => cont =>
      cont(m1)({==})(({==}, {==}))(hi1)(same_sizes.low(ws1, m, m1, lw))(
        D.none(61, two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1, False{}, U32.add(pc, off), fp0, alt0, U32.from_nat(sp), acc, off, x1, x2, fp0, m1,
          fins(m1)(ws1)(lw), Ch.go(two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1), ({==}, {==}))))

# 3d. Step for Give(Ma.Op.add{} / Ma.Op.sub{}) writing to scratch local t >= len(vs)

def step.val.scratch.put(+op: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +e0: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), op, e0, U32.from_nat(t), x1, x2, y1, y2),
  val: V.Value(op, x1, x2, y1, y2, m1, rl, rh),
  op_bounds: S.Plain(op),
  can: W.Can.two(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Put(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh, m2), R)) -> R:
  (_, (_, (+ht, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(t, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(t)), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(t)), St.At(slot), Sp.place.comm(fp, t)) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(Bf.same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, t, rl, rh, m1, m2, bounds, hp, hi5))(hp)(
    D.one(op, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, e0, U32.from_nat(t), x1, x2, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(t), rl, rh, U32.from_nat(fp), m1, m2,
      ins, val(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(e0)(U32.from_nat(t)), op_bounds, hp2,
      Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, t, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht)))

def step.sub.put(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +x: U32, +y: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: InsQ(two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(t), x, 0, y, 0),
  can: W.Can.two(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(x, y), 0),
  -R: Data,
  cont: TurnContQ(fl, n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4),
    m2 => W.Put(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(x, y), 0, m2), R)) -> R:
  (_, (_, (+ht, +hsp))) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(t, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(t)), U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(t)), St.At(slot), Sp.place.comm(fp, t)) : {T.Puts(m1, 0, _, U32.sub(x, y), 0) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Bl.same3.put(m1, 0, St.At(slot), U32.sub(x, y), 0, m2, hp, {==}))(Bf.same2.put(m1, 0, St.At(slot), U32.sub(x, y), 0, m2, hp, {==}))(
    Sp.inv.put.scratch(n, top, two, s, vs, cs, bank, t, U32.sub(x, y), 0, m1, m2, bounds, hp, hi5))(hp)(
    sub.turn.q(fl, U32.from_nat(t), x, y, m1, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, m2, ins, hp2,
      Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, t, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi5), hsp, ht)))

# 3e. Step for Give(Ma.Op.move{}) writing result word w to local d = len(vs)

def step.move.snoc.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hfit: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  rw: Re.Is(n, w, rl, rh),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), rl, rh, y1, y2),
  can: W.Can.two(m1, 0, St.At(Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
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
  cont(m2)(Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(Bf.same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    (Sp.inv.put.snoc(n, top, two, s, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
     Sp.r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)))(hp)(
    D.one(6, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, 0, U32.from_nat(Nv.Wds.length(vs)), rl, rh, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(Nv.Wds.length(vs)), rl, rh, U32.from_nat(fp), m1, m2,
      ins, V.move(rl, rh, y1, y2, m1)(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(0)(U32.from_nat(Nv.Wds.length(vs))), ({==}, {==}), hp2, Ms.inv.puts(n, top, two, s, vs, cs, bank, m1, Nv.Wds.length(vs), hi1, hsp, hvs)))

def none.is(n: Re.Nums) -> Re.Is(n, Nt.Wd.none{}, 4294967295, 4294967295):
  match n:
    case Re.Nums{_, _, _}:
      (({==}, Unit{}), ({==}, {==}))

def num.is(n: Re.Nums, +k: Nat, +hk: {N.fits(Nms.n32(), k) == True{} : Bool}) -> Re.Is(n, Nt.Wd.num{k}, U32.from_nat(k), 0):
  match n:
    case Re.Nums{_, _, _}:
      +ef : {Nt.Nat.fits(k) == True{} : Bool} = Equal.trans(Bool, Nt.Nat.fits(k), N.fits(Nms.n32(), k), True{}, Wp.nat.fits.eq(k), hk)
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.num{k}), Nt.Nat.fits(k), True{}, ef), Unit{}), ({==}, {==}))

def step.move.snoc.none(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), 4294967295, 4294967295, y1, y2)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +slot = Nat.add(Nv.Wds.length(vs), fp)
      +hlt_end = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      step.move.snoc.put(n, top, two, s, vs, cs, bank, Nt.Wd.none{}, 4294967295, 4294967295, y1, y2, m1, pc, acc, (hgs, (hvs, hsp)), hfit,
        none.is(n), hi1, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, 4294967295, 4294967295, hr1, hlt_end),
        StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(same_sizes.trans(m, m1, m2, same_sizes.low(ws1, m, m1, lw), same_sizes.put(m1, slot, 4294967295, 4294967295, m2, hp)))(turn)))

# 3f. Updating page-count slots 16..19 via Ma.Op.set (op 58)

def counts.put.other(+w: Bool, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +j: Nat, +pg: Nat,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hj: {N.fits(Nms.n31(), 1n+j) == True{} : Bool},
  +ne0: {Nat.is_eq(j, k) == False{} : Bool}, +ne1: {Nat.is_eq(1n+j, k) == False{} : Bool},
  h: St.Counts(w, m, b, j, pg)) -> St.Counts(w, m2, b, j, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  +hj0 = N.fits.le(Nms.n31(), j, 1n+j, Li.le([j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hj)
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), l0, h0, m2, b, p), sz),
    (holds.put.ctl.other(m, k, l0, h0, m2, j, St.Shown(w, pg), 0, p, hk, hj0, ne0, hp),
     holds.put.ctl.other(m, k, l0, h0, m2, 1n+j, St.Shown(w, q), 0, p, hk, hj, ne1, hq))))))

def has.flat.of(+n: Re.Nums, +m2: Mm.Buffers, +fws: List<&2, Nt.Wd>, +fpg2: Nat,
  h: St.Has(n, Nt.Wd.raw{Nil{}}, m2, 1, 1n)) -> St.Has(n, Nt.Wd.flat{fws, fpg2}, m2, 1, 1n):
  (+lo, (+hi, (_, hh))) = h
  (lo, (hi, (Unit{}, hh)))

def words.set.flat.of(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m2: Mm.Buffers, +fws: List<&2, Nt.Wd>, +fpg2: Nat,
  hraw0: St.Has(n, Nt.Wd.raw{Nil{}}, m2, 1, 0n),
  hflat1: St.Has(n, Nt.Wd.flat{fws, fpg2}, m2, 1, 1n),
  h: St.Words(ws, n, m2, 1, 0n)) ->
  St.Words(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), n, m2, 1, 0n):
  match ws h:
    case Nil{} _:
      (hraw0, (hflat1, Unit{}))
    case Con{_, Nil{}} Tuple{h0, _}:
      (h0, (hflat1, Unit{}))
    case Con{_, Con{_, _}} Tuple{h0, Tuple{Tuple{+lo, Tuple{+hi, Tuple{_, hh}}}, hrest}}:
      (h0, ((lo, (hi, (Unit{}, hh))), hrest))

def words.set.flat.any(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m2: Mm.Buffers, +pg: Nat, +fws: List<&2, Nt.Wd>, +fpg2: Nat,
  +hpg1: Li.Le(1n, pg), hcnt1: St.Counts(Re.Nums.has_host(n), m2, 1, Nms.n16(), pg),
  h: St.Words(ws, n, m2, 1, 0n)) ->
  St.Words(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), n, m2, 1, 0n):
  (+q1, (+hle_pq1, (+hlt_q1, (+hsz1, _)))) = hcnt1
  +hq1_ge1 = K.le.trans(1n, pg, q1, hpg1, hle_pq1)
  +fq1 = Wr.lt.fits.of(Nms.n16(), q1, K.lt.le(q1, Q.times2(Nms.n16(), 1n), hlt_q1))
  +h2_lt : Li.Le(2n, Q.times2(13n, q1)) =
    (%Fr.mul.times2(13n, q1) : Li.Le(2n, _);
     K.le.trans(2n, Nms.n8192(), Nat.mul(q1, Nms.n8192()), {==},
       (%K.add.zero(Nms.n8192()) : Li.Le(_, Nat.mul(q1, Nms.n8192())); Fr.mul.le.l(1n, q1, Nms.n8192(), hq1_ge1))))
  +h1_lt : Li.Le(1n, Q.times2(13n, q1)) =
    Li.le([Q.times2(13n, q1)], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (h2_lt, Unit{}), {==})
  +hraw0 = Rf.raw.nil.in(n, m2, 1, 0n, Rf.buf.in.slot(m2, 1, q1, 0n, hsz1, fq1, h1_lt))
  +hflat1 = has.flat.of(n, m2, fws, fpg2, Rf.raw.nil.in(n, m2, 1, 1n, Rf.buf.in.slot(m2, 1, q1, 1n, hsz1, fq1, h2_lt)))
  words.set.flat.of(ws, n, m2, fws, fpg2, hraw0, hflat1, h)

# the counts stand where the registers have a gap
def gap.put.one(b: Bool, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hi: {N.fits(Nms.n31(), i) == True{} : Bool},
  +e: {Nat.is_eq(i, k) == b : Bool}, +ew: {w == St.Blank() : Nt.Wd}, h: St.Has(n, w, m, 0, i)) -> St.Has(n, w, m2, 0, i):
  match b:
    case True{}:
      %Equal.sym(Nt.Wd, w, St.Blank(), ew) : St.Has(n, _, m2, 0, i)
      %Equal.sym(Nat, i, k, K.eq.nat(i, k, e)) : St.Has(n, St.Blank(), m2, 0, _)
      (l0, (h0, (Unit{}, W.puts.there(m, 0, St.At(k), l0, h0, m2, St.at.ne.next(k, hk), p))))
    case False{}:
      St.word.put.at(m, 0, k, l0, h0, m2, n, w, i, p, hk, hi, e, h)

def gap.put.above(+w: Nt.Wd, +rest: List<&2, Nt.Wd>, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(Con{w, rest}), i)) == True{} : Bool}, +e: Li.Le(1n+k, i), h: St.Words(Con{w, rest}, n, m, 0, i)) -> St.Words(Con{w, rest}, n, m2, 0, i):
  Rf.words.put.below(Con{w, rest}, m, 0, k, l0, h0, m2, n, i, p, hk, hf, e, h)

def gap.put.blank(j: Nat, gs: List<&2, Nt.Wd>, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(gs), i)) == True{} : Bool}, +e: Li.Le(1n+k, Nat.add(j, i)), g: St.Blanks(j, gs), h: St.Words(gs, n, m, 0, i)) -> St.Words(gs, n, m2, 0, i):
  match j gs g h:
    case 0n Nil{} _ _:
      Unit{}
    case 0n Con{+w, +rest} _ Tuple{x, xs}:
      gap.put.above(w, rest, m, k, l0, h0, m2, n, i, p, hk, hf, e, (x, xs))
    case 1n+_ Nil{} _ _:
      Unit{}
    case 1n+(+q) Con{+w, +rest} Tuple{+ew, more} Tuple{x, xs}:
      +hi = N.fits.le(Nms.n31(), i, 1n+Nat.add(Nv.Wds.length(rest), i), Li.le([i, Nv.Wds.length(rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      (gap.put.one(Nat.is_eq(i, k), m, k, l0, h0, m2, n, w, i, p, hk, hi, {==}, ew, x),
        gap.put.blank(q, rest, m, k, l0, h0, m2, n, 1n+i, p, hk, (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf),
          (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : Li.Le(1n+k, _); e), more, xs))

def gap.put.four(+w: Nt.Wd, +rest: List<&2, Nt.Wd>, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(Con{w, rest}), i)) == True{} : Bool}, +e: Li.Le(1n+k, Nat.add(4n, i)), g: St.Blanks(4n, Con{w, rest}), h: St.Words(Con{w, rest}, n, m, 0, i)) -> St.Words(Con{w, rest}, n, m2, 0, i):
  gap.put.blank(4n, Con{w, rest}, m, k, l0, h0, m2, n, i, p, hk, hf, e, g, h)

def gap.put.go(j: Nat, gs: List<&2, Nt.Wd>, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool},
  +hf: {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(gs), i)) == True{} : Bool}, +lo: Li.Le(Nat.add(j, i), k), +e: Li.Le(1n+k, Nat.add(4n, Nat.add(j, i))), g: St.Gap(j, gs), h: St.Words(gs, n, m, 0, i)) -> St.Words(gs, n, m2, 0, i):
  match j gs g h:
    case 0n Nil{} _ _:
      Unit{}
    case 0n Con{+w, +rest} g0 Tuple{x, xs}:
      gap.put.four(w, rest, m, k, l0, h0, m2, n, i, p, hk, hf, e, g0, (x, xs))
    case 1n+_ Nil{} _ _:
      Unit{}
    case 1n+(+q) Con{+w, +rest} g0 Tuple{x, xs}:
      +hi = N.fits.le(Nms.n31(), i, 1n+Nat.add(Nv.Wds.length(rest), i), Li.le([i, Nv.Wds.length(rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +lt = {Li.le([q, i, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (lo, Unit{}), {==}) : Li.Le(1n+i, k)}
      (St.word.put.at(m, 0, k, l0, h0, m2, n, w, i, p, hk, hi, K.lt.ne(i, k, K.le.lt(i, k, lt)), x),
        gap.put.go(q, rest, m, k, l0, h0, m2, n, 1n+i, p, hk, (%Equal.sym(Nat, Nat.add(Nv.Wds.length(rest), 1n+i), 1n+Nat.add(Nv.Wds.length(rest), i), K.add.succ(Nv.Wds.length(rest), i)) : {N.fits(Nms.n31(), _) == True{} : Bool}; hf),
          (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : Li.Le(_, k); lo), (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : Li.Le(1n+k, Nat.add(4n, _)); e), g0, xs))

# LEMMA: a write into a count leaves the registers alone
def gap.put(+gs: List<&2, Nt.Wd>, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +lo: Li.Le(Nms.n16(), k), +e: Li.Le(1n+k, Nms.n20()), +g: St.Regs(gs), h: St.Words(gs, n, m, 0, 8n)) ->
  St.Words(gs, n, m2, 0, 8n):
  (+l, +g0) = g
  gap.put.go(8n, gs, m, k, l0, h0, m2, n, 8n, p, hk, N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(gs), 8n), Nms.n32(), Li.le([Nv.Wds.length(gs)], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nms.n32()}, (l, Unit{}), {==}), {==}), lo, e, g0, h)

def inv.put.ctl16.p(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pg2: Nat, +q: Nat, +m: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2),
  +hle_pq: Li.Le(pg2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hsz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m, 0, St.At(Nms.n17()), U32.from_nat(q), 0),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv5(n, top, two, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, m2):
  (+hgs, (+hvs, +hsp)) = bounds
  ((hcalm, (+hroom, ((hgs_w, (hmem, (_, harr))), (hvs_w, hcalls)))), r5) = hi5
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{Nms.n17()}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})
  +hcnt2_1 : St.Counts(True{}, m2, 1, Nms.n16(), pg2) =
    (q, (hle_pq, (hlt_q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2, 1, p), hsz),
      (W.puts.there(m, 0, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2, {==}, p),
       holds.put.ctl.other(m, Nms.n16(), U32.from_nat(pg2), 0, m2, Nms.n17(), U32.from_nat(q), 0, p, {==}, {==}, {==}, hq))))))
  +hcnt2 = St.counts.own(Re.Nums.has_host(n), hw, m2, 1, Nms.n16(), pg2, hcnt2_1)
  ((St.calm.put.ctl(m, Nms.n16(), U32.from_nat(pg2), 0, m2, two, p, {==}, {==}, hcalm),
    (Fr.room.put(m, 0, {==}, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2, top, p, hroom),
     ((gap.put(gs, m, Nms.n16(), U32.from_nat(pg2), 0, m2, n, p, {==}, {==}, {==}, hgs, hgs_w),
       (St.words.put.buf(ws, m, 0, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2, n, 1, 0n, p, {==}, hmem),
        (hcnt2,
         St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
           +fws => fa => St.words.put.buf(fws, m, 0, St.At(Nms.n16()), U32.from_nat(pg2), 0, m2, n, 2, 0n, p, {==}, fa),
           +fpg => fc => counts.put.other(Re.Nums.has_host(n), m, Nms.n16(), U32.from_nat(pg2), 0, m2, 2, Nms.n18(), fpg, p, {==}, {==}, {==}, {==}, fc))))),
      (Rf.words.put.below(vs, m, 0, Nms.n16(), U32.from_nat(pg2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
       Wr.calls.put.below(cs, n, top, m, Nms.n16(), U32.from_nat(pg2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
   Sp.r5.put.ctl(m, Nms.n16(), U32.from_nat(pg2), 0, m2, p, {==}, {==}, r5))

def inv.put.ctl18.p(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fpg2: Nat, +q: Nat, +m: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +m2: Mm.Buffers,
  +hpg1: Li.Le(1n, pg),
  +p: W.Put(m, 0, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2),
  +hle_pq: Li.Le(fpg2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hsz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m, 0, St.At(Nms.n19()), U32.from_nat(q), 0),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), fpg2}), gs, pg, cap, ok}, vs, cs, bank, m2):
  (+hgs, (+hvs, +hsp)) = bounds
  ((hcalm, (+hroom, ((hgs_w, (hmem, (hcnt, (hfmem, _)))), (hvs_w, hcalls)))), r5) = hi5
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{Nms.n19()}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})
  +hcnt2 = counts.put.other(Re.Nums.has_host(n), m, Nms.n18(), U32.from_nat(fpg2), 0, m2, 1, Nms.n16(), pg, p, {==}, {==}, {==}, {==}, hcnt)
  +hfcnt2_1 : St.Counts(True{}, m2, 2, Nms.n18(), fpg2) =
    (q, (hle_pq, (hlt_q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m, 2), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2, 2, p), hsz),
      (W.puts.there(m, 0, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2, {==}, p),
       holds.put.ctl.other(m, Nms.n18(), U32.from_nat(fpg2), 0, m2, Nms.n19(), U32.from_nat(q), 0, p, {==}, {==}, {==}, hq))))))
  +hfcnt2 = St.counts.own(Re.Nums.has_host(n), hw, m2, 2, Nms.n18(), fpg2, hfcnt2_1)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), Nt.Flat.at()), Nt.Wd.flat{fws, fpg2},
      Wr.mem.get.set.at1(ws, Nt.Wd.flat{fws, fpg2})) : St.Arrays(_, n, m2);
     (St.words.put.buf(fws, m, 0, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2, n, 2, 0n, p, {==}, hfmem), hfcnt2))
  ((St.calm.put.ctl(m, Nms.n18(), U32.from_nat(fpg2), 0, m2, two, p, {==}, {==}, hcalm),
    (Fr.room.put(m, 0, {==}, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2, top, p, hroom),
     ((gap.put(gs, m, Nms.n18(), U32.from_nat(fpg2), 0, m2, n, p, {==}, {==}, {==}, hgs, hgs_w),
       (words.set.flat.any(ws, n, m2, pg, fws, fpg2, hpg1, hcnt2, St.words.put.buf(ws, m, 0, St.At(Nms.n18()), U32.from_nat(fpg2), 0, m2, n, 1, 0n, p, {==}, hmem)),
        (hcnt2,
         harr2))),
      (Rf.words.put.below(vs, m, 0, Nms.n18(), U32.from_nat(fpg2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
       Wr.calls.put.below(cs, n, top, m, Nms.n18(), U32.from_nat(fpg2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
   Sp.r5.put.ctl(m, Nms.n18(), U32.from_nat(fpg2), 0, m2, p, {==}, {==}, r5))

def HoldsQ(+z: U32, +b: U32, +q_nat: Nat, +q: Nat, +m: Mm.Buffers) -> Data:
  K.P2({W.Size(m, b) == Some{z} : Maybe<&2, U32>},
       W.Holds(m, 0, St.At(q_nat), U32.from_nat(q), 0))

# Unified buffer selector: False{} = cell memory (b=1, p=16, q=17), True{} = flat arrays (b=2, p=18, q=19)
def Gb.buf(fl: Bool) -> U32:
  Bool.pick(U32, fl, 2, 1)

def gb.buf.mem() -> {1 == Gb.buf(False{}) : U32}:
  {==}

def gb.buf.flat() -> {2 == Gb.buf(True{}) : U32}:
  {==}

def Gb.obuf(fl: Bool) -> U32:
  Bool.pick(U32, fl, 1, 2)

def Gb.p(fl: Bool) -> U32:
  Bool.pick(U32, fl, 18, 16)

def Gb.q(fl: Bool) -> U32:
  Bool.pick(U32, fl, 19, 17)

def Gb.pn(fl: Bool) -> Nat:
  Bool.pick(Nat, fl, Nms.n18(), Nms.n16())

def Gb.qn(fl: Bool) -> Nat:
  1n+Gb.pn(fl)

def Gb.pg(fl: Bool, ws: List<&2, Nt.Wd>, pg: Nat) -> Nat:
  Bool.pick(Nat, fl, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), pg)

def Gb.st(+fl: Bool, +ws: List<&2, Nt.Wd>, gs: List<&2, Nt.Wd>, pg: Nat, cap: Nat, ok: List<&2, Bool>, +p2: Nat) -> Nt.State:
  Nt.State{
    Bool.pick(List<&2, Nt.Wd>, fl, Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), p2}), ws),
    gs,
    Bool.pick(Nat, fl, pg, p2),
    cap,
    ok}

def Gb.Extra(fl: Bool, +pg: Nat) -> Data:
  Bool.pick(Data, fl, Li.Le(1n, pg), Unit)

def gb.p.ep(fl: Bool) -> {O.Left(U32.add(Gb.p(fl), 0), 1n) == St.At(Gb.pn(fl)) : U32}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.q.eq(fl: Bool) -> {O.Left(U32.add(Gb.q(fl), 0), 1n) == St.At(Gb.qn(fl)) : U32}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.q.ge6(fl: Bool) -> Li.Le(6n, Gb.qn(fl)):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.q.lt64(fl: Bool) -> Li.Le(1n+Gb.qn(fl), Nms.n64()):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.q.fits(fl: Bool) -> {N.fits(Nms.n31(), Gb.qn(fl)) == True{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.p.end(fl: Bool, +top: Nat) -> Li.Le(1n+Gb.pn(fl), Fr.Frame.end(top)):
  match fl:
    case False{}:
      Li.le([Nat.mul(Nms.n16(), Nat.double(top))], [], Li.E.k{Nms.n17()}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})
    case True{}:
      Li.le([Nat.mul(Nms.n16(), Nat.double(top))], [], Li.E.k{Nms.n19()}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})

def gb.q.end(fl: Bool, +top: Nat) -> Li.Le(1n+Gb.qn(fl), Fr.Frame.end(top)):
  match fl:
    case False{}:
      Li.le([Nat.mul(Nms.n16(), Nat.double(top))], [], Li.E.k{Nms.n18()}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})
    case True{}:
      Li.le([Nat.mul(Nms.n16(), Nat.double(top))], [], Li.E.k{Nms.n20()}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{0n}}, Unit{}, {==})

def gb.same_sizes.b(fl: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, h: SameSizes(m, m2)) -> {W.Size(m2, Gb.buf(fl)) == W.Size(m, Gb.buf(fl)) : Maybe<&2, U32>}:
  match fl:
    case False{}:
      same_sizes.e1(m, m2, h)
    case True{}:
      same_sizes.e2(m, m2, h)

def gb.same_sizes.ob(fl: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, h: SameSizes(m, m2)) -> {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}:
  match fl:
    case False{}:
      same_sizes.e2(m, m2, h)
    case True{}:
      same_sizes.e1(m, m2, h)

def gb.inv.put_p(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hex: Gb.Extra(fl, pg),
  +p: W.Put(m, 0, St.At(Gb.pn(fl)), U32.from_nat(p2), 0, m2),
  +hle_pq: Li.Le(p2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hsz: {W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv5(n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, m2):
  match fl hex p hsz hq:
    case False{} _ p0 hsz0 hq0:
      inv.put.ctl16.p(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, m, hw, m2, p0, hle_pq, hlt_q, hsz0, hq0, (hgs, (hvs, hsp)), hi5)
    case True{} hex0 p0 hsz0 hq0:
      inv.put.ctl18.p(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, m, hw, m2, hex0, p0, hle_pq, hlt_q, hsz0, hq0, (hgs, (hvs, hsp)), hi5)

# the registers with the numbers of the pages may be read and written
def gb.p.may(+two: U32, fl: Bool) -> My.Yes(My.Loads.in(two, St.At(Gb.pn(fl)))):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.p.puts(+two: U32, fl: Bool) -> My.Yes(My.Puts(two, St.At(Gb.pn(fl)))):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.q.puts(+two: U32, fl: Bool) -> My.Yes(Am.Puts(two, St.At(Gb.qn(fl)))):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.ch.set(fl: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32,
  +v1: U32, +v2: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers,
  hp: W.Put(m1, 0, St.At(Gb.pn(fl)), v1, v2, m2), pl: My.Yes(My.Puts(two, St.At(Gb.pn(fl))))) ->
  S.Does(58, two, pc, fp, alt, sp, acc, 0, Gb.p(fl), v1, v2, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, sp, acc, Gb.p(fl), v1, v2, fp, 0, m2):
  match fl hp pl:
    case False{} hp0 pl0:
      Ch.set(two, pc, fp, alt, sp, acc, 0, 16, v1, v2, y1, y2, m1, m2, hp0, pl0)
    case True{} hp0 pl0:
      Ch.set(two, pc, fp, alt, sp, acc, 0, 18, v1, v2, y1, y2, m1, m2, hp0, pl0)

def gb.ch.setq(fl: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32,
  +v1: U32, +v2: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers,
  hp: W.Put(m1, 0, St.At(Gb.qn(fl)), v1, v2, m2), pl: My.Yes(Am.Puts(two, St.At(Gb.qn(fl))))) ->
  An.step_Does(58, two, pc, fp, alt, sp, acc, 0, Gb.q(fl), v1, v2, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, sp, acc, Gb.q(fl), v1, v2, fp, 0, m2):
  match fl hp pl:
    case False{} hp0 pl0:
      An.changes_set(two, pc, fp, alt, sp, acc, 0, 17, v1, v2, y1, y2, m1, m2, hp0, pl0)
    case True{} hp0 pl0:
      An.changes_set(two, pc, fp, alt, sp, acc, 0, 19, v1, v2, y1, y2, m1, m2, hp0, pl0)

def step.set.p.gen.put(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +y1: U32, +y2: U32, +m1: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +pc: U32, +acc: U32,
  +hex: Gb.Extra(fl, pg),
  +hle_pq: Li.Le(p2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hsz: {W.Size(m1, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.p(fl), U32.from_nat(p2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(Gb.pn(fl)), U32.from_nat(p2), 0),
  -R: Data,
  cont: TurnCont(n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc, m2 => SameSizes(m1, m2), R)) -> R:
  (+hgs, (+hvs, +hsp)) = bounds
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  cont(m2)(Bl.same3.put(m1, 0, St.At(Gb.pn(fl)), U32.from_nat(p2), 0, m2, hp, {==}))(Bf.same2.put(m1, 0, St.At(Gb.pn(fl)), U32.from_nat(p2), 0, m2, hp, {==}))(
    gb.inv.put_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, m1, m2, hex, hp, hle_pq, hlt_q, hsz, hq, hw, hgs, hvs, hsp, hi5))(same_sizes.put(m1, Gb.pn(fl), U32.from_nat(p2), 0, m2, hp))(
    D.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, 0, Gb.p(fl), U32.from_nat(p2), 0, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, Gb.p(fl), U32.from_nat(p2), 0, fp, m2,
      ins, gb.ch.set(fl, two, pc, fp, alt, U32.from_nat(sp), acc, U32.from_nat(p2), 0, y1, y2, m1, m2, hp, gb.p.puts(two, fl)), ({==}, {==})))

def step.set.p.gen(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top), +htop: Li.Le(1n, top),
  +hle_pq: Li.Le(p2, q),
  +hcnt_q: K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m)),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.p(fl), U32.from_nat(p2), 0, y1, y2)) ->
  StepP(2n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hlt_q, (+hsz, hq)) = hcnt_q
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
      +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Gb.buf(fl)), W.Size(m, Gb.buf(fl)), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws1, m, m1, Gb.buf(fl), lw), hsz)
      +hq1 = holds.low.ctl(ws1, m, m1, Gb.qn(fl), U32.from_nat(q), 0, lw, gb.q.ge6(fl), gb.q.fits(fl), hq)
      step.set.p.gen.put(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, p2, q, y1, y2, m1, hw, pc, acc, hex, hle_pq, hlt_q, hsz1, hq1, (hgs, (hvs, hsp)), hi1, fins(m1)(ws1)(lw),
        Fr.room.can(m1, top, Gb.pn(fl), U32.from_nat(p2), 0, hr1, gb.p.end(fl, top)),
        StepP(2n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, p2), vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most, m2 => SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hss => turn => cont(m2)(s3)(s2)(hi2)(same_sizes.trans(m, m1, m2, same_sizes.low(ws1, m, m1, lw), hss))(turn)))

# 4. Host status-4 grow, buffer resize, and Reg.put(q_reg, Ref.reg{2})
# --------------------------------------------------------------------

# 4a. Arithmetic: (q * 16384) / 16384 == q, Nat.sub in U32, Spirv.grown bounds

def div.mul.page.of(+q: Nat, +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  +hdm: K.P2({Nat.div(Nat.mul(q, Nms.n16384()), Nms.n16384()) == q : Nat}, {Nat.mod(Nat.mul(q, Nms.n16384()), Nms.n16384()) == 0n : Nat})) ->
  {U32.div(U32.mul(U32.from_nat(q), 16384), 16384) == U32.from_nat(q) : U32}:
  (+ediv, _) = hdm
  +fq32 : {N.fits(Nms.n32(), q) == True{} : Bool} = N.fits.more(Nms.n16(), Nms.n16(), q, fq)
  +f30q : {N.fits(Nms.n30(), Q.times2(14n, q)) == True{} : Bool} = Dou.fits.times2(14n, Nms.n16(), q, fq)
  +f32mul : {N.fits(Nms.n32(), Nat.mul(q, Nms.n16384())) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q, Nms.n16384()), Q.times2(14n, q), Fr.mul.times2(14n, q)) : {N.fits(Nms.n32(), _) == True{} : Bool};
     N.fits.more(Nms.n30(), 2n, Q.times2(14n, q), f30q))
  +emul : {U32.mul(U32.from_nat(q), 16384) == U32.from_nat(Nat.mul(q, Nms.n16384())) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Nat.mul(q, Nms.n16384())), U32.from_nat(Nat.mul(q, Nms.n16384())),
      Wr.u32.mul.nat(q, Nms.n16384(), fq32), Equal.sym(U32, U32.from_nat(Nat.mul(q, Nms.n16384())), Gr.U(Nat.mul(q, Nms.n16384())), N.u32.from(Nat.mul(q, Nms.n16384()))))
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), U32.from_nat(Nat.mul(q, Nms.n16384())), emul) : {U32.div(_, 16384) == U32.from_nat(q) : U32}
  Equal.trans(U32, U32.div(U32.from_nat(Nat.mul(q, Nms.n16384())), 16384), U32.from_nat(Nat.div(Nat.mul(q, Nms.n16384()), Nms.n16384())), U32.from_nat(q),
    Dv.u32.div(Nat.mul(q, Nms.n16384()), Nms.n16384(), f32mul, {==}),
    Equal.cong(Nat, U32, x => U32.from_nat(x), Nat.div(Nat.mul(q, Nms.n16384()), Nms.n16384()), q, ediv))

def div.mul.page(+q: Nat, +fq: {N.fits(Nms.n16(), q) == True{} : Bool}) ->
  {U32.div(U32.mul(U32.from_nat(q), 16384), 16384) == U32.from_nat(q) : U32}:
  div.mul.page.of(q, fq,
    Dv.divmod.of(Nat.mul(q, Nms.n16384()), q, Nms.n16383(), 0n,
      (Equal.sym(Nat, Nat.add(Nat.mul(q, Nms.n16384()), 0n), Nat.mul(q, Nms.n16384()), K.add.zero(Nat.mul(q, Nms.n16384()))), {==})))

def nat.sub.add(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.add(Nat.sub(a, b), b) == a : Nat}:
  match a b h:
    case +a0 0n _:
      K.add.zero(a0)
    case 0n 1n+q hf:
      K.ff({Nat.add(Nat.sub(0n, 1n+q), 1n+q) == 0n : Nat}, hf)
    case 1n+p 1n++q h0:
      Equal.trans(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), 1n+p,
        K.add.succ(Nat.sub(p, q), q),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(p, q), q), p, nat.sub.add(p, q, h0)))

def u32.add.nat(+a: Nat, +b: Nat) -> {U32.add(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.add(a, b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.add(_, U32.from_nat(b)) == U32.from_nat(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.add(Gr.U(a), _) == U32.from_nat(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(a, b)), Gr.U(Nat.add(a, b)), N.u32.from(Nat.add(a, b))) : {U32.add(Gr.U(a), Gr.U(b)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(a, b)), U32.add(Gr.U(a), Gr.U(b)), Gr.nat(a, b))

def u32.sub.nat(+a: Nat, +b: Nat, hba: Li.Le(b, a)) -> {U32.sub(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.sub(a, b)) : U32}:
  +e = nat.sub.add(a, b, hba)
  %e : {U32.sub(U32.from_nat(_), U32.from_nat(b)) == U32.from_nat(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Nat.sub(a, b), b)), Gr.U(Nat.add(Nat.sub(a, b), b)), N.u32.from(Nat.add(Nat.sub(a, b), b))) : {U32.sub(_, U32.from_nat(b)) == U32.from_nat(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.sub(Gr.U(Nat.add(Nat.sub(a, b), b)), _) == U32.from_nat(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.sub(a, b)), Gr.U(Nat.sub(a, b)), N.u32.from(Nat.sub(a, b))) : {U32.sub(Gr.U(Nat.add(Nat.sub(a, b), b)), Gr.U(b)) == _ : U32}
  Gr.eq([Nat.sub(a, b), b], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}, {==})

def least.le.r(a: Nat, b: Nat) -> Li.Le(Sv.Spirv.least(a, b), b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      least.le.r(p, q)

def nat.to_nat.from(+a: Nat, +fa: {N.fits(Nms.n32(), a) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(a)) == a : Nat}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.to_nat(_) == a : Nat}
  N.fits.eq(Nms.n32(), a, fa)

def grown.some.if(small: Bool, +k: Nat, +q: Nat, +need: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, Nms.n65536()) == True{} : Bool},
  +esmall: {U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == small : Bool}) ->
  Sigma<&2, &2, Nat, q2 =>
    K.P2({Bool.pick(U32, small, U32.from_nat(q), U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>:
  match small esmall:
    case True{} _:
      (q, ({==}, (K.le.refl(q), (hq_most, K.le.lt(q, Nms.n65536(), K.le.trans(1n+q, 1n+U32.to_nat(most), Nms.n65536(), hq_most, K.lt.le(U32.to_nat(most), Nms.n65536(), hmost)))))))
    case False{} +ef:
      +m_n = U32.to_nat(most)
      +rm = Nat.sub(m_n, q)
      +fm = N.fits.more(Nms.n16(), Nms.n16(), m_n, Wr.lt.fits.of(Nms.n16(), m_n, K.lt.le(m_n, Q.times2(Nms.n16(), 1n), hmost)))
      +fneed = N.fits.more(Nms.n16(), Nms.n16(), need, Wr.lt.fits.of(Nms.n16(), need, K.lt.le(need, Q.times2(Nms.n16(), 1n), hneed)))
      +esub1 : {Nat.add(rm, q) == m_n : Nat} = nat.sub.add(m_n, q, hq_most)
      +frm : {N.fits(Nms.n32(), rm) == True{} : Bool} =
        N.fits.le(Nms.n32(), rm, m_n, (%esub1 : Li.Le(rm, _); Li.le([rm, q], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), fm)
      +eroom : {U32.sub(most, U32.from_nat(q)) == U32.from_nat(rm) : U32} =
        (%Na.from.to(most) : {U32.sub(_, U32.from_nat(q)) == U32.from_nat(rm) : U32}; u32.sub.nat(m_n, q, hq_most))
      +hlt_f : {Nat.is_lt(rm, need) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(rm, need), U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), False{},
          Equal.sym(Bool, U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), Nat.is_lt(rm, need), u32.lt.nat(rm, need, frm, fneed)),
          (%eroom : {U32.is_lt(_, U32.from_nat(need)) == False{} : Bool}; ef))
      +hle_nr : Li.Le(need, rm) = K.lt.not(rm, need, hlt_f)
      +rem = Nat.sub(rm, need)
      +esub2 : {Nat.add(rem, need) == rm : Nat} = nat.sub.add(rm, need, hle_nr)
      +frem : {N.fits(Nms.n32(), rem) == True{} : Bool} =
        N.fits.le(Nms.n32(), rem, rm, (%esub2 : Li.Le(rem, _); Li.le([rem, need], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), frm)
      +erem_u : {U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == U32.from_nat(rem) : U32} =
        Equal.trans(U32, U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.sub(U32.from_nat(rm), U32.from_nat(need)), U32.from_nat(rem),
          Equal.cong(U32, U32, z => U32.sub(z, U32.from_nat(need)), U32.sub(most, U32.from_nat(q)), U32.from_nat(rm), eroom),
          u32.sub.nat(rm, need, hle_nr))
      +erem_nat : {U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))) == rem : Nat} =
        Equal.trans(Nat, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))), U32.to_nat(U32.from_nat(rem)), rem,
          Equal.cong(U32, Nat, u => U32.to_nat(u), U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.from_nat(rem), erem_u),
          nat.to_nat.from(rem, frem))
      +ex = Sv.Spirv.least(k, rem)
      +q2 = Nat.add(q, Nat.add(need, ex))
      +eq2_u : {U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))))))) == U32.from_nat(q2) : U32} =
        (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))), rem, erem_nat) :
          {U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, _)))) == U32.from_nat(q2) : U32};
         Equal.trans(U32, U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(ex))), U32.add(U32.from_nat(q), U32.from_nat(Nat.add(need, ex))), U32.from_nat(q2),
           Equal.cong(U32, U32, z => U32.add(U32.from_nat(q), z), U32.add(U32.from_nat(need), U32.from_nat(ex)), U32.from_nat(Nat.add(need, ex)), u32.add.nat(need, ex)),
           u32.add.nat(q, Nat.add(need, ex))))
      +hle_ex : Li.Le(ex, rem) = least.le.r(k, rem)
      +hle_q2_m : Li.Le(q2, m_n) =
        (%esub1 : Li.Le(q2, _);
         %esub2 : Li.Le(q2, Nat.add(_, q));
         Li.le([q, need, ex, rem], [Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.v{0n}}, (hle_ex, Unit{}), {==}))
      (q2, (eq2_u,
        (Li.le([q, need, ex], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}),
         (hle_q2_m, K.le.lt(q2, Nms.n65536(), K.le.trans(1n+q2, 1n+m_n, Nms.n65536(), hle_q2_m, K.lt.le(m_n, Nms.n65536(), hmost)))))))

def u32.le.most(+q: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most))) -> {U32.is_le(U32.from_nat(q), most) == True{} : Bool}:
  +m_n = U32.to_nat(most)
  +fm = N.fits.more(Nms.n16(), Nms.n16(), m_n, Wr.lt.fits.of(Nms.n16(), m_n, K.lt.le(m_n, Q.times2(Nms.n16(), 1n), hmost)))
  +fq = N.fits.le(Nms.n32(), q, m_n, hq_most, fm)
  %Na.from.to(most) : {U32.is_le(U32.from_nat(q), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_le(U32.from_nat(q), U32.from_nat(m_n)), Nat.is_le(q, m_n), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(U32.from_nat(q), U32.from_nat(m_n)), Nat.cmp(q, m_n), Su.cmp(q, m_n, fq, fm)),
    hq_most)

def grown.bounds(ans: Maybe<&2, Nat>, +q: Nat, +need: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, Nms.n65536()) == True{} : Bool}) ->
  Sigma<&2, &2, Nat, q2 =>
    K.P2({Sv.Spirv.grown(ans, U32.from_nat(q), U32.from_nat(need), most) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>:
  match ans:
    case None{}:
      (q, ({==}, (K.le.refl(q), (hq_most, K.le.lt(q, Nms.n65536(), K.le.trans(1n+q, 1n+U32.to_nat(most), Nms.n65536(), hq_most, K.lt.le(U32.to_nat(most), Nms.n65536(), hmost)))))))
    case Some{+k}:
      +hold : {U32.is_le(U32.from_nat(q), most) == True{} : Bool} = u32.le.most(q, most, hmost, hq_most)
      %Equal.sym(Bool, U32.is_le(U32.from_nat(q), most), True{}, hold) :
        Sigma<&2, &2, Nat, q2 =>
          K.P2({Bool.pick(U32, _,
            Bool.pick(U32, U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.from_nat(q),
              U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))),
            U32.from_nat(q)) == U32.from_nat(q2) : U32},
            K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>
      grown.some.if(U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), k, q, need, most, hmost, hq_most, hneed, {==})

# Buffer b has size q*16384 for some q < 65536 with q <= most
def SizeBound(+m: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Sigma<&2, &2, Nat, q =>
    K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
      K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, Bool.pick(Data, Md.Has.host(most), Li.Le(q, U32.to_nat(Md.Cap(most))), Unit)))>

# under a host: q is not more than the most pages that it gives
def bound.own(+most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +q: Nat, h: Li.Le(q, U32.to_nat(Md.Cap(most)))) -> Bool.pick(Data, Md.Has.host(most), Li.Le(q, U32.to_nat(Md.Cap(most))), Unit):
  %Equal.sym(Bool, Md.Has.host(most), True{}, hm) : Bool.pick(Data, _, Li.Le(q, U32.to_nat(Md.Cap(most))), Unit)
  h

def bound.back(+most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +q: Nat, h: Bool.pick(Data, Md.Has.host(most), Li.Le(q, U32.to_nat(Md.Cap(most))), Unit)) -> Li.Le(q, U32.to_nat(Md.Cap(most))):
  %hm : Bool.pick(Data, _, Li.Le(q, U32.to_nat(Md.Cap(most))), Unit)
  h

def size.bound.same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +most: U32,
  +e: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>},
  sb: SizeBound(m, b, most)) -> SizeBound(m2, b, most):
  (+q, (hsz, (hlt, hle))) = sb
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, e, hsz), (hlt, hle)))

# LAW: SizeBound(m, b, most) implies q <= most for any q < 65536 witnessing W.Size(m, b) == Some{q*16384}
def size.bound.at(+m: Mm.Buffers, +b: U32, +most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +q: Nat,
  sb: SizeBound(m, b, most),
  +hsz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +hlt: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> Li.Le(q, U32.to_nat(Md.Cap(most))):
  (+q0, (hsz0, (+hlt0, hle0_0))) = sb
  +hle0 = bound.back(most, hm, q0, hle0_0)
  +es : {Some{U32.mul(U32.from_nat(q), 16384)} == Some{U32.mul(U32.from_nat(q0), 16384)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Some{U32.mul(U32.from_nat(q), 16384)}, W.Size(m, b), Some{U32.mul(U32.from_nat(q0), 16384)},
      Equal.sym(Maybe<&2, U32>, W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, hsz), hsz0)
  +em : {U32.mul(U32.from_nat(q), 16384) == U32.mul(U32.from_nat(q0), 16384) : U32} =
    Equal.cong(Maybe<&2, U32>, U32, x => Maybe.default(&2, U32, x, 0),
      Some{U32.mul(U32.from_nat(q), 16384)}, Some{U32.mul(U32.from_nat(q0), 16384)}, es)
  +fq16 = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt))
  +fq0_16 = Wr.lt.fits.of(Nms.n16(), q0, K.lt.le(q0, Q.times2(Nms.n16(), 1n), hlt0))
  +eu : {U32.from_nat(q) == U32.from_nat(q0) : U32} =
    Equal.trans(U32, U32.from_nat(q), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q0),
      Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), div.mul.page(q, fq16)),
      Equal.trans(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.div(U32.mul(U32.from_nat(q0), 16384), 16384), U32.from_nat(q0),
        Equal.cong(U32, U32, u => U32.div(u, 16384), U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q0), 16384), em),
        div.mul.page(q0, fq0_16)))
  +eq_n : {q == q0 : Nat} =
    Equal.trans(Nat, q, U32.to_nat(U32.from_nat(q)), q0,
      Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, nat.to_nat.from(q, N.fits.more(Nms.n16(), Nms.n16(), q, fq16))),
      Equal.trans(Nat, U32.to_nat(U32.from_nat(q)), U32.to_nat(U32.from_nat(q0)), q0,
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(q), U32.from_nat(q0), eu),
        nat.to_nat.from(q0, N.fits.more(Nms.n16(), Nms.n16(), q0, fq0_16))))
  %Equal.sym(Nat, q, q0, eq_n) : Li.Le(_, U32.to_nat(Md.Cap(most)))
  hle0

# Open-driver grants preservation and non-failure witnesses (in Data)

def GrantsKept(+gs_h: List<&2, Maybe<&2, Nat>>, +gs_out: List<&2, Maybe<&2, Nat>>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs_h), {Sv.Spirv.grants(gs_out) == True{} : Bool}, Unit)

def OpenGrew.own(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs_h),
    Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {grew == True{} : Bool}, Unit),
    Unit)

# a lane without a host gets no pages. When the host may give pages unasked, nothing is said (Md.Says)
def OpenGrew.by(w: Maybe<&2, Bool>, +gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool) -> Data:
  match w:
    case None{}:
      Unit
    case Some{h}:
      Bool.pick(Data, h,
        Bool.pick(Data, Sv.Spirv.grants(gs_h), Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), Md.Max(most)), {grew == True{} : Bool}, Unit), Unit),
        {grew == False{} : Bool})

def OpenGrew(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool) -> Data:
  OpenGrew.by(Md.Says(most), gs_h, pg, xv, most, grew)

def open.grew.if(g: Bool, +h: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool, k: OpenGrew.by(Some{h}, gs_h, pg, xv, most, grew)) -> OpenGrew.by(Md.Says.if(g, h), gs_h, pg, xv, most, grew):
  match g:
    case True{}:
      Unit{}
    case False{}:
      k

def open.grew.own(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +grew: Bool, h: OpenGrew.own(gs_h, pg, xv, Md.Cap(most), grew)) -> OpenGrew(gs_h, pg, xv, most, grew):
  %Equal.sym(Bool, Md.Has.host(most), True{}, hm) : OpenGrew.by(Md.Says.if(Md.Gives(most), _), gs_h, pg, xv, most, grew)
  open.grew.if(Md.Gives(most), True{}, gs_h, pg, xv, most, grew,
    (%Md.max.host(most, hm) : Bool.pick(Data, Sv.Spirv.grants(gs_h), Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), _), {grew == True{} : Bool}, Unit), Unit); h))

def open.grew.gives(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +g: {Md.Gives(most) == True{} : Bool}, +grew: Bool) -> OpenGrew(gs_h, pg, xv, most, grew):
  %Equal.sym(Bool, Md.Gives(most), True{}, g) : OpenGrew.by(Md.Says.if(_, Md.Has.host(most)), gs_h, pg, xv, most, grew)
  Unit{}

def open.grew.lane(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}) -> OpenGrew(gs_h, pg, xv, most, False{}):
  %Equal.sym(Bool, Md.Has.host(most), False{}, hm) : OpenGrew.by(Md.Says.if(Md.Gives(most), _), gs_h, pg, xv, most, False{})
  open.grew.if(Md.Gives(most), False{}, gs_h, pg, xv, most, False{}, {==})

def grants.kept(+gs_h: List<&2, Maybe<&2, Nat>>, +gs_out: List<&2, Maybe<&2, Nat>>,
  hk: GrantsKept(gs_h, gs_out),
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool}) -> {Sv.Spirv.grants(gs_out) == True{} : Bool}:
  %hgr : Bool.pick(Data, _, {Sv.Spirv.grants(gs_out) == True{} : Bool}, Unit)
  hk

def grants.rest(gs: List<&2, Maybe<&2, Nat>>, h: {Sv.Spirv.grants(gs) == True{} : Bool}) ->
  {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, gs)) == True{} : Bool}:
  match gs h:
    case Nil{} _:
      {==}
    case Con{None{}, _} h0:
      K.ff({Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, gs)) == True{} : Bool}, h0)
    case Con{Some{_}, _} h0:
      h0

def grants.kept.same.if(b: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +e: {Sv.Spirv.grants(gs_h) == b : Bool}) ->
  Bool.pick(Data, b, {Sv.Spirv.grants(gs_h) == True{} : Bool}, Unit):
  match b e:
    case True{} e0:
      e0
    case False{} _:
      Unit{}

def grants.kept.same(+gs_h: List<&2, Maybe<&2, Nat>>) -> GrantsKept(gs_h, gs_h):
  grants.kept.same.if(Sv.Spirv.grants(gs_h), gs_h, {==})

def grants.kept.rest.if(b: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +e: {Sv.Spirv.grants(gs_h) == b : Bool}) ->
  Bool.pick(Data, b, {Sv.Spirv.grants(Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)) == True{} : Bool}, Unit):
  match b e:
    case True{} e0:
      grants.rest(gs_h, e0)
    case False{} _:
      Unit{}

def grants.kept.rest(+gs_h: List<&2, Maybe<&2, Nat>>) -> GrantsKept(gs_h, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)):
  grants.kept.rest.if(Sv.Spirv.grants(gs_h), gs_h, {==})

def open.grew.yes.if2(b: Bool) -> Bool.pick(Data, b, {True{} == True{} : Bool}, Unit):
  match b:
    case True{}:
      {==}
    case False{}:
      Unit{}

def open.grew.yes.if1(b: Bool, +pg: Nat, +xv: Nat, +most: U32) ->
  Bool.pick(Data, b, Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {True{} == True{} : Bool}, Unit), Unit):
  match b:
    case True{}:
      open.grew.yes.if2(Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)))
    case False{}:
      Unit{}

def open.grew.yes(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32) ->
  OpenGrew.own(gs_h, pg, xv, most, True{}):
  open.grew.yes.if1(Sv.Spirv.grants(gs_h), pg, xv, most)

def le.from.gt(a: Nat, b: Nat, h: Li.Le(1n+b, a)) -> {Nat.is_le(a, b) == False{} : Bool}:
  match a b h:
    case 0n _ h0:
      K.ff({Nat.is_le(a, b) == False{} : Bool}, h0)
    case 1n+_ 0n _:
      {==}
    case 1n+p 1n+q h0:
      le.from.gt(p, q, h0)

def open.grew.no_le.if(b: Bool, +pg: Nat, +xv: Nat, +most: U32, +hno: {Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)) == False{} : Bool}) ->
  Bool.pick(Data, b, Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {False{} == True{} : Bool}, Unit), Unit):
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), False{}, hno) : Bool.pick(Data, _, {False{} == True{} : Bool}, Unit)
      Unit{}
    case False{}:
      Unit{}

def open.grew.no_le(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32,
  +hgt: Li.Le(1n+U32.to_nat(most), Nat.add(xv, pg))) -> OpenGrew.own(gs_h, pg, xv, most, False{}):
  open.grew.no_le.if(Sv.Spirv.grants(gs_h), pg, xv, most, le.from.gt(Nat.add(xv, pg), U32.to_nat(most), hgt))

def grown.open.some(+k: Nat, +q: Nat, +need: Nat, +q2: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, Nms.n65536()) == True{} : Bool},
  +hle_qn: Li.Le(Nat.add(q, need), U32.to_nat(most)),
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Some{k}, U32.from_nat(q), U32.from_nat(need), most) : U32}) ->
  Li.Le(Nat.add(q, need), q2):
  +m_n = U32.to_nat(most)
  +rm = Nat.sub(m_n, q)
  +esub1 : {Nat.add(rm, q) == m_n : Nat} = nat.sub.add(m_n, q, hq_most)
  +hle_nr : Li.Le(need, rm) =
    Li.le([q, need, rm], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}],
      Li.E.v{1n}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(rm, q), m_n, esub1) : Li.Le(Nat.add(q, need), _); hle_qn), Unit{}), {==})
  +fm = N.fits.more(Nms.n16(), Nms.n16(), m_n, Wr.lt.fits.of(Nms.n16(), m_n, K.lt.le(m_n, Q.times2(Nms.n16(), 1n), hmost)))
  +fneed = N.fits.more(Nms.n16(), Nms.n16(), need, Wr.lt.fits.of(Nms.n16(), need, K.lt.le(need, Q.times2(Nms.n16(), 1n), hneed)))
  +frm : {N.fits(Nms.n32(), rm) == True{} : Bool} =
    N.fits.le(Nms.n32(), rm, m_n, (%esub1 : Li.Le(rm, _); Li.le([rm, q], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), fm)
  +eroom : {U32.sub(most, U32.from_nat(q)) == U32.from_nat(rm) : U32} =
    (%Na.from.to(most) : {U32.sub(_, U32.from_nat(q)) == U32.from_nat(rm) : U32}; u32.sub.nat(m_n, q, hq_most))
  +esmall : {U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == False{} : Bool} =
    (%Equal.sym(U32, U32.sub(most, U32.from_nat(q)), U32.from_nat(rm), eroom) : {U32.is_lt(_, U32.from_nat(need)) == False{} : Bool};
     Equal.trans(Bool, U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), Nat.is_lt(rm, need), False{},
       u32.lt.nat(rm, need, frm, fneed), nat.lt.no(rm, need, hle_nr)))
  +rem = Nat.sub(rm, need)
  +esub2 : {Nat.add(rem, need) == rm : Nat} = nat.sub.add(rm, need, hle_nr)
  +frem : {N.fits(Nms.n32(), rem) == True{} : Bool} =
    N.fits.le(Nms.n32(), rem, rm, (%esub2 : Li.Le(rem, _); Li.le([rem, need], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), frm)
  +erem_u : {U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == U32.from_nat(rem) : U32} =
    Equal.trans(U32, U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.sub(U32.from_nat(rm), U32.from_nat(need)), U32.from_nat(rem),
      Equal.cong(U32, U32, z => U32.sub(z, U32.from_nat(need)), U32.sub(most, U32.from_nat(q)), U32.from_nat(rm), eroom),
      u32.sub.nat(rm, need, hle_nr))
  +erem_nat : {U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))) == rem : Nat} =
    Equal.trans(Nat, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))), U32.to_nat(U32.from_nat(rem)), rem,
      Equal.cong(U32, Nat, u => U32.to_nat(u), U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.from_nat(rem), erem_u),
      nat.to_nat.from(rem, frem))
  +ex = Sv.Spirv.least(k, rem)
  +q_exp = Nat.add(q, Nat.add(need, ex))
  +eq_exp_u : {U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))))))) == U32.from_nat(q_exp) : U32} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need))), rem, erem_nat) :
      {U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, _)))) == U32.from_nat(q_exp) : U32};
     Equal.trans(U32, U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(ex))), U32.add(U32.from_nat(q), U32.from_nat(Nat.add(need, ex))), U32.from_nat(q_exp),
       Equal.cong(U32, U32, z => U32.add(U32.from_nat(q), z), U32.add(U32.from_nat(need), U32.from_nat(ex)), U32.from_nat(Nat.add(need, ex)), u32.add.nat(need, ex)),
       u32.add.nat(q, Nat.add(need, ex))))
  +hold : {U32.is_le(U32.from_nat(q), most) == True{} : Bool} = u32.le.most(q, most, hmost, hq_most)
  +eg_val : {Sv.Spirv.grown(Some{k}, U32.from_nat(q), U32.from_nat(need), most) == U32.from_nat(q_exp) : U32} =
    (%Equal.sym(Bool, U32.is_le(U32.from_nat(q), most), True{}, hold) :
      {Bool.pick(U32, _,
        Bool.pick(U32, U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.from_nat(q),
          U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))),
        U32.from_nat(q)) == U32.from_nat(q_exp) : U32};
     %Equal.sym(Bool, U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), False{}, esmall) :
      {Bool.pick(U32, _, U32.from_nat(q), U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))) == U32.from_nat(q_exp) : U32};
     eq_exp_u)
  +eu : {U32.from_nat(q2) == U32.from_nat(q_exp) : U32} =
    Equal.trans(U32, U32.from_nat(q2), Sv.Spirv.grown(Some{k}, U32.from_nat(q), U32.from_nat(need), most), U32.from_nat(q_exp), eq2, eg_val)
  +hle_ex : Li.Le(ex, rem) = least.le.r(k, rem)
  +hle_qexp_m : Li.Le(q_exp, m_n) =
    (%esub1 : Li.Le(q_exp, _);
     %esub2 : Li.Le(q_exp, Nat.add(_, q));
     Li.le([q, need, ex, rem], [Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.v{0n}}, (hle_ex, Unit{}), {==}))
  +fq2 = N.fits.more(Nms.n16(), Nms.n16(), q2, Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2)))
  +fqexp = N.fits.le(Nms.n32(), q_exp, m_n, hle_qexp_m, fm)
  +eq_n : {q2 == q_exp : Nat} =
    Equal.trans(Nat, q2, U32.to_nat(U32.from_nat(q2)), q_exp,
      Equal.sym(Nat, U32.to_nat(U32.from_nat(q2)), q2, nat.to_nat.from(q2, fq2)),
      Equal.trans(Nat, U32.to_nat(U32.from_nat(q2)), U32.to_nat(U32.from_nat(q_exp)), q_exp,
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(q2), U32.from_nat(q_exp), eu),
        nat.to_nat.from(q_exp, fqexp)))
  %Equal.sym(Nat, q2, q_exp, eq_n) : Li.Le(Nat.add(q, need), _)
  Li.le([q, need, ex], [], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==})

def grown.open(gs_h: List<&2, Maybe<&2, Nat>>, +q: Nat, +need: Nat, +q2: Nat, +most: U32,
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool},
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, Nms.n65536()) == True{} : Bool},
  +hle_qn: Li.Le(Nat.add(q, need), U32.to_nat(most)),
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(need), most) : U32}) ->
  Li.Le(Nat.add(q, need), q2):
  match gs_h hgr eq2:
    case Nil{} _ eq0:
      grown.open.some(0n, q, need, q2, most, hmost, hq_most, hneed, hle_qn, hlt_q2, eq0)
    case Con{None{}, _} h0 _:
      K.ff(Li.Le(Nat.add(q, need), q2), h0)
    case Con{Some{+k}, _} _ eq0:
      grown.open.some(k, q, need, q2, most, hmost, hq_most, hneed, hle_qn, hlt_q2, eq0)

def open.grew.host_fail.if2(b: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +q: Nat, +q2: Nat, +most: U32,
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool},
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), Nms.n65536()) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hlt_fail: {Nat.is_lt(q2, Nat.add(pg, xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32},
  +eb: {Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)) == b : Bool}) ->
  Bool.pick(Data, b, {False{} == True{} : Bool}, Unit):
  match b eb:
    case False{} _:
      Unit{}
    case True{} +hle_m:
      +sum = Nat.add(pg, xv)
      +need = Nat.sub(sum, q)
      +hle_qsum = Li.le([q, sum], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, sum, hlt_qsum), Unit{}), {==})
      +eq_qn : {Nat.add(q, need) == sum : Nat} =
        Equal.trans(Nat, Nat.add(q, need), Nat.add(need, q), sum, K.add.comm(q, need), nat.sub.add(sum, q, hle_qsum))
      +hneed_lt : {Nat.is_lt(need, Nms.n65536()) == True{} : Bool} =
        K.le.lt(need, Nms.n65536(),
          Li.le([need, q, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
            Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n},
            ((%Equal.sym(Nat, Nat.add(need, q), sum, nat.sub.add(sum, q, hle_qsum)) : Li.Le(1n+_, Nms.n65536()); K.lt.le(sum, Nms.n65536(), hsum_lt)), Unit{}), {==}))
      +hle_qn : Li.Le(Nat.add(q, need), U32.to_nat(most)) =
        (%Equal.sym(Nat, Nat.add(q, need), sum, eq_qn) : Li.Le(_, U32.to_nat(most));
         %Equal.sym(Nat, sum, Nat.add(xv, pg), K.add.comm(pg, xv)) : Li.Le(_, U32.to_nat(most)); hle_m)
      +hle_sum_q2 : Li.Le(sum, q2) =
        (%eq_qn : Li.Le(_, q2); grown.open(gs_h, q, need, q2, most, hgr, hmost, hq_most, hneed_lt, hle_qn, hlt_q2, eq2))
      Equal.trans(Bool, False{}, Nat.is_lt(q2, sum), True{},
        Equal.sym(Bool, Nat.is_lt(q2, sum), False{}, nat.lt.no(q2, sum, hle_sum_q2)), hlt_fail)

def open.grew.host_fail.if1(b: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +q: Nat, +q2: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), Nms.n65536()) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hlt_fail: {Nat.is_lt(q2, Nat.add(pg, xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32},
  +eb: {Sv.Spirv.grants(gs_h) == b : Bool}) ->
  Bool.pick(Data, b, Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {False{} == True{} : Bool}, Unit), Unit):
  match b eb:
    case False{} _:
      Unit{}
    case True{} +hgr:
      open.grew.host_fail.if2(Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), gs_h, pg, xv, q, q2, most,
        hgr, hmost, hq_most, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2, {==})

def open.grew.host_fail(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +q: Nat, +q2: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), Nms.n65536()) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hlt_fail: {Nat.is_lt(q2, Nat.add(pg, xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32}) ->
  OpenGrew.own(gs_h, pg, xv, most, False{}):
  open.grew.host_fail.if1(Sv.Spirv.grants(gs_h), gs_h, pg, xv, q, q2, most,
    hmost, hq_most, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2, {==})

def mul16384.le(+q1: Nat, +q2: Nat, +hle: Li.Le(q1, q2), +fq2: {N.fits(Nms.n16(), q2) == True{} : Bool}) ->
  {U32.is_le(U32.mul(U32.from_nat(q1), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool}:
  +fq1 = N.fits.le(Nms.n16(), q1, q2, hle, fq2)
  +em1 : {U32.mul(U32.from_nat(q1), 16384) == U32.from_nat(Nat.mul(q1, Nms.n16384())) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q1), 16384), Gr.U(Nat.mul(q1, Nms.n16384())), U32.from_nat(Nat.mul(q1, Nms.n16384())),
      Wr.u32.mul.nat(q1, Nms.n16384(), N.fits.more(Nms.n16(), Nms.n16(), q1, fq1)),
      Equal.sym(U32, U32.from_nat(Nat.mul(q1, Nms.n16384())), Gr.U(Nat.mul(q1, Nms.n16384())), N.u32.from(Nat.mul(q1, Nms.n16384()))))
  +em2 : {U32.mul(U32.from_nat(q2), 16384) == U32.from_nat(Nat.mul(q2, Nms.n16384())) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q2), 16384), Gr.U(Nat.mul(q2, Nms.n16384())), U32.from_nat(Nat.mul(q2, Nms.n16384())),
      Wr.u32.mul.nat(q2, Nms.n16384(), N.fits.more(Nms.n16(), Nms.n16(), q2, fq2)),
      Equal.sym(U32, U32.from_nat(Nat.mul(q2, Nms.n16384())), Gr.U(Nat.mul(q2, Nms.n16384())), N.u32.from(Nat.mul(q2, Nms.n16384()))))
  +fm1 : {N.fits(Nms.n32(), Nat.mul(q1, Nms.n16384())) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q1, Nms.n16384()), Q.times2(14n, q1), Fr.mul.times2(14n, q1)) : {N.fits(Nms.n32(), _) == True{} : Bool};
     N.fits.more(Nms.n30(), 2n, Q.times2(14n, q1), Dou.fits.times2(14n, Nms.n16(), q1, fq1)))
  +fm2 : {N.fits(Nms.n32(), Nat.mul(q2, Nms.n16384())) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q2, Nms.n16384()), Q.times2(14n, q2), Fr.mul.times2(14n, q2)) : {N.fits(Nms.n32(), _) == True{} : Bool};
     N.fits.more(Nms.n30(), 2n, Q.times2(14n, q2), Dou.fits.times2(14n, Nms.n16(), q2, fq2)))
  %Equal.sym(U32, U32.mul(U32.from_nat(q1), 16384), U32.from_nat(Nat.mul(q1, Nms.n16384())), em1) : {U32.is_le(_, U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(U32.from_nat(q2), 16384), U32.from_nat(Nat.mul(q2, Nms.n16384())), em2) : {U32.is_le(U32.from_nat(Nat.mul(q1, Nms.n16384())), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_le(U32.from_nat(Nat.mul(q1, Nms.n16384())), U32.from_nat(Nat.mul(q2, Nms.n16384()))), Nat.is_le(Nat.mul(q1, Nms.n16384()), Nat.mul(q2, Nms.n16384())), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(U32.from_nat(Nat.mul(q1, Nms.n16384())), U32.from_nat(Nat.mul(q2, Nms.n16384()))), Nat.cmp(Nat.mul(q1, Nms.n16384()), Nat.mul(q2, Nms.n16384())),
      Su.cmp(Nat.mul(q1, Nms.n16384()), Nat.mul(q2, Nms.n16384()), fm1, fm2)),
    Fr.mul.le.l(q1, q2, Nms.n16384(), hle))

# 4b. Preserving St.Words, St.Counts, Fr.Room, Fr.Calls, W.Holds across Hs.Resize

def words.resize.same(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat,
  +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hat: {Mm.Buffers.at(m, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +hle: {U32.is_le(sz1, sz2) == True{} : Bool},
  h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, Hs.Resize(m, b, sz2, tws, tcs), b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, Tuple{rlo, rhi}}}}, more}:
      ((lo, (hi, (hr,
        (Hs.resize.read.same(m, b, St.At(i), lo, sz1, sz2, tws, tcs, hat, hle, rlo),
         Hs.resize.read.same(m, b, U32.add(St.At(i), 1), hi, sz1, sz2, tws, tcs, hat, hle, rhi))))),
       words.resize.same(rest, n, m, b, 1n+i, sz1, sz2, tws, tcs, hat, hle, more))

def holds.resize.other(+m: Mm.Buffers, +b: U32, +c: U32, +k: U32, +lo: U32, +hi: U32,
  +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hne: {U32.is_eq(c, b) == False{} : Bool},
  h: W.Holds(m, c, k, lo, hi)) -> W.Holds(Hs.Resize(m, b, sz2, tws, tcs), c, k, lo, hi):
  (rlo, rhi) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m, b, sz2, tws, tcs), c, k), Me.Read(m, c, k), Some{lo},
     Hs.resize.read.other(m, b, c, k, sz2, tws, tcs, hne), rlo),
   Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m, b, sz2, tws, tcs), c, U32.add(k, 1)), Me.Read(m, c, U32.add(k, 1)), Some{hi},
     Hs.resize.read.other(m, b, c, U32.add(k, 1), sz2, tws, tcs, hne), rhi))

def words.resize.other(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +c: U32, +i: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hne: {U32.is_eq(c, b) == False{} : Bool},
  h: St.Words(ws, n, m, c, i)) -> St.Words(ws, n, Hs.Resize(m, b, sz2, tws, tcs), c, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, hh}}}, more}:
      ((lo, (hi, (hr, holds.resize.other(m, b, c, St.At(i), lo, hi, sz2, tws, tcs, hne, hh)))),
       words.resize.other(rest, n, m, b, c, 1n+i, sz2, tws, tcs, hne, more))

def counts.resize.other(+w: Bool, +m: Mm.Buffers, +b: U32, +c: U32, +j: Nat, +pg: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool}, +hnec: {U32.is_eq(c, b) == False{} : Bool},
  h: St.Counts(w, m, c, j, pg)) -> St.Counts(w, Hs.Resize(m, b, sz2, tws, tcs), c, j, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(Hs.Resize(m, b, sz2, tws, tcs), c), W.Size(m, c), Some{U32.mul(U32.from_nat(q), 16384)},
     Hs.resize.size.other(m, b, c, sz2, tws, tcs, hnec), sz),
    (holds.resize.other(m, b, 0, St.At(j), St.Shown(w, pg), 0, sz2, tws, tcs, hne0, hp),
     holds.resize.other(m, b, 0, St.At(1n+j), St.Shown(w, q), 0, sz2, tws, tcs, hne0, hq))))))

def room.resize.other(+m: Mm.Buffers, +b: U32, +top: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool}, hne3: {U32.is_eq(3, b) == False{} : Bool},
  hr: Fr.Room(m, top)) -> Fr.Room(Hs.Resize(m, b, sz2, tws, tcs), top):
  Fr.room.move(m, Hs.Resize(m, b, sz2, tws, tcs), top, Hs.resize.size.other(m, b, 0, sz2, tws, tcs, hne0), Hs.resize.read.other(m, b, 3, 4, sz2, tws, tcs, hne3), hr)

def calls.resize.other(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b: U32,
  +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool},
  h: Fr.Calls(cs, n, top, m)) -> Fr.Calls(cs, n, top, Hs.Resize(m, b, sz2, tws, tcs)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d = List.length(&2, Fr.Saved, rest)
      ((hwle,
        (holds.resize.other(m, b, 0, St.At(Nat.add(Nms.n32(), d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), sz2, tws, tcs, hne0, hh),
         words.resize.other(ws, n, m, b, 0, Fr.Fp(d, top, bank), sz2, tws, tcs, hne0, hw))),
       calls.resize.other(rest, n, top, m, b, sz2, tws, tcs, hne0, more))
    case Con{Fr.Floor{}, +rest} Tuple{_, more}:
      (Unit{}, calls.resize.other(rest, n, top, m, b, sz2, tws, tcs, hne0, more))

# 4d. Host status-4 grow preserving concrete Resize(m5, b, q2*16384, tws, tcs) for b in {1, 2}

# 4d. Behind the question the word that counts the pages is not known (Stale of ../../Machine/proofs/host/sure.bend), until the next instruction writes it

# y: whether the host is that of many lanes. i: this word
def Aged(y: Bool, +m: Mm.Buffers, +i: U32, +m2: Mm.Buffers) -> Data:
  match y:
    case True{}:
      Sigma<&2, &2, U32, h => W.Put(m, 0, i, 65536, h, m2)>
    case False{}:
      {m == m2 : Mm.Buffers}

def put.of(+m: Mm.Buffers, +i: U32, +l: U32, +h: U32, +c: Mm.Buffers, +m2: Mm.Buffers, e: {Me.Write(m, 0, i, l) == Some{c} : Maybe<&2, Mm.Buffers>}, g: {Me.Write(c, 0, U32.add(i, 1), h) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> W.Put(m, 0, i, l, h, m2):
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, 0, i, l), Some{c}, e) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +d => Me.Write(d, 0, U32.add(i, 1), h)) == Some{m2} : Maybe<&2, Mm.Buffers>}
  g

def stale.put(+m: Mm.Buffers, +i: U32, +g: Lo.Big(m), +l0: Ov.Yes(U32.is_lt(i, 127)), +l1: Ov.Yes(U32.is_lt(U32.add(i, 1), 127))) -> W.Put(m, 0, i, 65536, Sv.Spirv.control(m, U32.add(i, 1)), Sure.Stale.in(m, i)):
  +c = Sv.Spirv.with_control(m, i, 65536)
  +w = {Lo.wrote(m, i, 65536, g, l0) : {Me.Write(m, 0, i, 65536) == Some{c} : Maybe<&2, Mm.Buffers>}}
  put.of(m, i, 65536, Sv.Spirv.control(m, U32.add(i, 1)), c, Sure.Stale.in(m, i), w, Lo.wrote(c, U32.add(i, 1), Sv.Spirv.control(m, U32.add(i, 1)), Lo.big.move(m, c, g, W.size(m, 0, i, 65536, c, 0, w)), l1))

def vars.any(o: Lv.Other, +m: Mm.Buffers, +m2: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32) -> {Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m2}, o) == Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o) : List<&2, U32>}:
  match o:
    case Lv.Other{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def stale.first(+c: Md.Cfg, +c0: Md.Cfg, +m: Mm.Buffers, +a: U32, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: Nat, +r: Md.Rest, e: {c == Sure.Stale(True{}, a, c0) : Md.Cfg},
  h: Aw.First(c0, m, left, pc, fp, alt, sp, two, acc, b, r)) -> Aw.First(c, Sure.Stale.in(m, Sure.Count(a)), left, pc, fp, alt, sp, two, acc, b, r):
  ((+o, (z, f)), le) = h
  +m2 = Sure.Stale.in(m, Sure.Count(a))
  +v = Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m}, o)
  +g = {Equal.trans(Md.Cfg, c, Sure.Stale(True{}, a, c0), Sure.Stale(True{}, a, Md.Cfg.on{v, m, b, r}), e, Equal.cong(Md.Cfg, Md.Cfg, x => Sure.Stale(True{}, a, x), c0, Md.Cfg.on{v, m, b, r}, f)) : {c == Md.Cfg.on{v, m2, b, r} : Md.Cfg}}
  ((o, (z, (%Equal.sym(List<&2, U32>, Lv.Vars(T.Kept{1, left, pc, fp, alt, sp, two, acc, m2}, o), v, vars.any(o, m, m2, left, pc, fp, alt, sp, two, acc)) : {c == Md.Cfg.on{_, m2, b, r} : Md.Cfg}; g))), le)

# what stands after the host has served, for some buffers behind m
def AgedEnd(-c: Md.Cfg, +y: Bool, +m: Mm.Buffers, +i: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Sigma<&2, &2, Mm.Buffers, m2 => K.P2(Aged(y, m, i, m2), K.P2(Aw.Calm(m2, two), K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0), Aw.Begun(c, m2, pc, fp, alt, sp, two, acc, gs, xs, qs)))))>

def aged.at(+k: Nat, +c: Md.Cfg, +c0: Md.Cfg, +m: Mm.Buffers, +a: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  +ei: {Sure.Count(a) == St.At(k) : U32}, +hk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hge: Li.Le(6n, k), +ne2: {Nat.is_eq(2n, k) == False{} : Bool}, +l0: Ov.Yes(U32.is_lt(St.At(k), 127)), +l1: Ov.Yes(U32.is_lt(U32.add(St.At(k), 1), 127)),
  e: {c == Sure.Stale(True{}, a, c0) : Md.Cfg}, +calm: Aw.Calm(m, two), r4: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), h: Aw.Begun(c0, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> AgedEnd(c, True{}, m, Sure.Count(a), pc, fp, alt, sp, two, acc, ans, gs, xs, qs):
  (+left, (+b, (+ts, f))) = h
  +h0 = Sv.Spirv.control(m, U32.add(St.At(k), 1))
  +m2 = Sure.Stale.in(m, St.At(k))
  +p = stale.put(m, St.At(k), K.p2.fst(Lo.Big(m), K.P2(Ov.Reads(m, 0, 0, 0), K.P2(Ov.Reads(m, 0, 1, 0), Ov.Reads(m, 3, 4, two))), calm), l0, l1)
  +f2 = {(%ei : Aw.First(c, Sure.Stale.in(m, _), left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}); stale.first(c, c0, m, a, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, e, f)) : Aw.First(c, m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})}
  %Equal.sym(U32, Sure.Count(a), St.At(k), ei) : AgedEnd(c, True{}, m, _, pc, fp, alt, sp, two, acc, ans, gs, xs, qs)
  (m2, ((h0, p), (St.calm.put.ctl(m, k, 65536, h0, m2, two, p, hk, hge, calm),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 4), Me.Read(m, 0, 4), Some{ans}, W.puts.other(m, 0, St.At(k), 65536, h0, m2, 0, 4, p, St.apart.at.ll(0, k, 2n, hk, {==}, ne2), St.apart.at.hl(0, k, 2n, hk, {==})), r4),
     (Sp.r5.put.ctl(m, k, 65536, h0, m2, p, hk, hge, r5), (left, (b, (ts, f2))))))))

def aged.word(w: Bool, +c: Md.Cfg, +c0: Md.Cfg, +m: Mm.Buffers, +a: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +ew: {U32.is_eq(a, 1) == w : Bool},
  e: {c == Sure.Stale(True{}, a, c0) : Md.Cfg}, +calm: Aw.Calm(m, two), r4: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), h: Aw.Begun(c0, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> AgedEnd(c, True{}, m, Sure.Count(a), pc, fp, alt, sp, two, acc, ans, gs, xs, qs):
  match w:
    case True{}:
      aged.at(Nms.n17(), c, c0, m, a, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, (%Equal.sym(Bool, U32.is_eq(a, 1), True{}, ew) : {Bool.pick(U32, _, 34, 38) == St.At(Nms.n17()) : U32}; {==}), {==}, {==}, {==}, {==}, {==}, e, calm, r4, r5, h)
    case False{}:
      aged.at(Nms.n19(), c, c0, m, a, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, (%Equal.sym(Bool, U32.is_eq(a, 1), False{}, ew) : {Bool.pick(U32, _, 34, 38) == St.At(Nms.n19()) : U32}; {==}), {==}, {==}, {==}, {==}, {==}, e, calm, r4, r5, h)

def aged.end(y: Bool, +c: Md.Cfg, +c0: Md.Cfg, +m: Mm.Buffers, +a: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(),
  e: {c == Sure.Stale(y, a, c0) : Md.Cfg}, +calm: Aw.Calm(m, two), r4: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), h: Aw.Begun(c0, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) -> AgedEnd(c, y, m, Sure.Count(a), pc, fp, alt, sp, two, acc, ans, gs, xs, qs):
  match y e:
    case True{} e0:
      aged.word(U32.is_eq(a, 1), c, c0, m, a, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, {==}, e0, calm, r4, r5, h)
    case False{} e0:
      (m, ({==}, (calm, (r4, (r5, (%Equal.sym(Md.Cfg, c, c0, e0) : Aw.Begun(_, m, pc, fp, alt, sp, two, acc, gs, xs, qs); h))))))

def GrowConcrete(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
      Sigma<&2, &2, Mm.Buffers, m_e => Sigma<&2, &2, List<&2, Lo.Low>, ws_post =>
        K.P2(L.Le(k, 3n),
          K.P2(Lo.Lows(ws, m, m5),
            K.P2({Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
              K.P2(Lo.Lows(ws_post, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), m_e),
                AgedEnd(Sure.Steps(k, c, most), Md.Gives(most), m_e, Sure.Count(b), U32.add(pc, 4), fp, alt, sp, two, acc, q2, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>>>>>>

def most.host.if(b: Bool, +most: U32, +e: {Md.Gives(most) == b : Bool}, h: {Nat.is_lt(U32.to_nat(Bool.pick(U32, b, 65535, most)), Nms.n65536()) == True{} : Bool}) -> {(Md.Plain(most) || b) == True{} : Bool}:
  match b:
    case True{}:
      My.or.r(Md.Plain(most), True{}, {==})
    case False{}:
      My.or.l(Md.Plain(most), False{}, (%Equal.sym(Bool, U32.is_lt(most, 65536), Nat.is_lt(U32.to_nat(most), Nms.n65536()), Na.lt.to(most, 65536)) : {_ == True{} : Bool}; h))

def most.host(+most: U32, h: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}) -> {Md.Has.host(most) == True{} : Bool}:
  most.host.if(Md.Gives(most), most, {==}, h)

def serve.grow.con.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, +c0: Md.Cfg, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +io: Sp.Streams, +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5),
  hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  w4: {Me.Write(Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), 0, 4, q2) == Some{m6} : Maybe<&2, Mm.Buffers>},
  ec: {Sure.Steps(k, c, most) == Sure.Stale(Md.Gives(most), b, c0) : Md.Cfg},
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, q2), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(c0, m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
  (+m_fin, (+ws2, (l2, (hcalm_f, (r4c_f, (r5_f, hat_f)))))) = hnext
  +m_res = Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs)
  +l_post = Lo.join([Lo.Low{4, q2}], ws2, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l2)
  (k, (m5, (ws, (tws, (tcs, (m_fin, (List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws2),
    (hk, (l, (hat, (l_post,
      aged.end(Md.Gives(most), Sure.Steps(k, c, most), c0, m_fin, b, U32.add(pc, 4), fp, alt, sp, two, acc, q2, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), ec, hcalm_f, r4c_f, r5_f, hat_f))))))))))))

def serve.grow.con.split(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +ts: List<&2, Sv.Spirv.Round>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(sz1, 16384), n, Md.Cap(most)) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Sure.Steps(k, c, most) == Sure.Stale(Md.Gives(most), b, Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most)) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  buf5: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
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
  +ec2 : {Sure.Steps(k, c, most) == Sure.Stale(Md.Gives(most), b, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most), Sure.Stale(Md.Gives(most), b, Md.Pages(m5, b, n, Sp.Rest(ts, io), most)),
      Sure.Stale(Md.Gives(most), b, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Sure.Stale(Md.Gives(most), b, Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)})),
        Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6},
        Equal.trans(Maybe<&2, Mm.Buffers>, Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), Md.Cap(most)), Some{m6}, Md.granted.cap(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most, hm), egrow)))
  serve.grow.con.fin(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, b, sz1, q2, Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), tws, tcs, io, most, hk, l, hat, w4, ec2,
    Hs.next.at4(Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), U32.add(pc, 4), fp, alt, sp, two, acc, q2, {==}, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def serve.grow.con(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +hsz: {W.Size(m, b) == Some{sz1} : Maybe<&2, U32>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.div(sz1, 16384), n, Md.Cap(most)) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 4, b, n, io, most)) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, io, most):
  (+k, (+m5, (+ws, (+ts, ((hk, _), (ec, (+l, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +hsz5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, b), W.Size(m, b), Some{sz1}, Lo.size(ws, m, m5, b, l), hsz)
  serve.grow.con.split(c, m, m5, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, io, most, hm,
    hb, hb0, hb3, eq2, nz, hk, ec, l, g5, one5, r5_5, r4_5, hkept, Hs.buf.split(Mm.Buffers.at(m5, b), sz1, hsz5))

# 4e. Combined Instr 5 (Host.put 4) + Instr 6 (Reg.put q_reg Ref.reg{2}) for b = 1 (cell) and b = 2 (flat)

# before the register of the pages that the host gave gets what the host said: the buffer has room for p pages, and what the host said is what control then says of it
def Ready(+w: Bool, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +q2: Nat) -> Data:
  Sigma<&2, &2, Nat, q => K.P2(Li.Le(p, q), K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
    K.P2(W.Holds(m, 0, St.At(i), St.Shown(w, p), 0), {U32.from_nat(q2) == St.Shown(w, q) : U32}))))>

def ready.low(+w: Bool, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +q2: Nat, +l: Lo.Lows(ws, m, m2), +hge: Li.Le(6n, i), +hf: {N.fits(Nms.n31(), i) == True{} : Bool}, h: Ready(w, m, b, i, p, q2)) -> Ready(w, m2, b, i, p, q2):
  (+q, (le, (lt, (sz, (hp, e))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws, m, m2, b, l), sz), (holds.low.ctl(ws, m, m2, i, St.Shown(w, p), 0, l, hge, hf, hp), e)))))

def ready.own(+w: Bool, +hw: {w == True{} : Bool}, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +q2: Nat, le: Li.Le(p, q2), lt: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, sz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp: W.Holds(m, 0, St.At(i), U32.from_nat(p), 0)) -> Ready(w, m, b, i, p, q2):
  %Equal.sym(Bool, w, True{}, hw) : Ready(_, m, b, i, p, q2)
  (q2, (le, (lt, (sz, (hp, {==})))))

def ready.put(+w: Bool, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, +q2: Nat, +m2: Mm.Buffers, +hp: W.Put(m, 0, St.At(1n+i), U32.from_nat(q2), 0, m2), +f0: {N.fits(Nms.n31(), i) == True{} : Bool}, +f1: {N.fits(Nms.n31(), 1n+i) == True{} : Bool},
  +ne: {Nat.is_eq(i, 1n+i) == False{} : Bool}, +in0: {U32.is_eq(St.At(1n+i), U32.add(St.At(1n+i), 1)) == False{} : Bool}, h: Ready(w, m, b, i, p, q2)) -> St.Counts(w, m2, b, i, p):
  (+q, (le, (lt, (sz, (hi, +e))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(1n+i), U32.from_nat(q2), 0, m2, b, hp), sz),
    (holds.put.ctl.other(m, 1n+i, U32.from_nat(q2), 0, m2, i, St.Shown(w, p), 0, hp, f1, f0, ne, hi),
     (%e : W.Holds(m2, 0, St.At(1n+i), _, 0); W.puts.there(m, 0, St.At(1n+i), U32.from_nat(q2), 0, m2, in0, hp)))))))

def inv.grow.setq.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, m2),
  +hsz1: {W.Size(m, 1) == Some{z} : Maybe<&2, U32>},
  +hr: Ready(Re.Nums.has_host(n), m, 1, Nms.n16(), pg, q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hcalm: Aw.Calm(m, two), +hroom: Fr.Room(m, top),
  hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  harr: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(Fr.Depth(cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m), r5: Ov.Reads(m, 0, 5, 0),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
      K.P2({W.Size(m2, 1) == Some{z} : Maybe<&2, U32>},
        W.Holds(m2, 0, St.At(Nms.n17()), U32.from_nat(q2), 0)))):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{Nms.n18()}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hne_st = Equal.trans(Bool, Nat.is_eq(st, Nms.n17()), Nat.is_eq(Nms.n17(), st), False{}, Q.neq.sym(st, Nms.n17()),
    K.lt.ne(Nms.n17(), st, K.le.lt(Nms.n17(), st, Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{Nms.n18()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}))))
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{z}, W.puts.size(m, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, m2, 1, p), hsz1)
  +hq2_h = W.puts.there(m, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, m2, {==}, p)
  +hcnt2 = ready.put(Re.Nums.has_host(n), m, 1, Nms.n16(), pg, q2, m2, p, {==}, {==}, {==}, {==}, hr)
  (((St.calm.put.ctl(m, Nms.n17(), U32.from_nat(q2), 0, m2, two, p, {==}, {==}, hcalm),
     (Fr.room.put(m, 0, {==}, St.At(Nms.n17()), U32.from_nat(q2), 0, m2, top, p, hroom),
      ((gap.put(gs, m, Nms.n17(), U32.from_nat(q2), 0, m2, n, p, {==}, {==}, {==}, hgs, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, m2, n, 1, 0n, p, {==}, hmem),
         (hcnt2,
          St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
            +fws => fa => St.words.put.buf(fws, m, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, m2, n, 2, 0n, p, {==}, fa),
            +fpg => fc => counts.put.other(Re.Nums.has_host(n), m, Nms.n17(), U32.from_nat(q2), 0, m2, 2, Nms.n18(), fpg, p, {==}, {==}, {==}, {==}, fc))))),
       (Rf.words.put.below(vs, m, 0, Nms.n17(), U32.from_nat(q2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
        Wr.calls.put.below(cs, n, top, m, Nms.n17(), U32.from_nat(q2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
    Sp.r5.put.ctl(m, Nms.n17(), U32.from_nat(q2), 0, m2, p, {==}, {==}, r5)),
   (holds.put.ctl.other(m, Nms.n17(), U32.from_nat(q2), 0, m2, st, lv, 0, p, {==}, hst_fit, hne_st, hlt),
    (hsz2, hq2_h)))

def inv.grow.setq.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nms.n19()), U32.from_nat(q2), 0, m2),
  +hsz1: {W.Size(m, 2) == Some{z} : Maybe<&2, U32>},
  +hr: Ready(Re.Nums.has_host(n), m, 2, Nms.n18(), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hcalm: Aw.Calm(m, two), +hroom: Fr.Room(m, top),
  hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  hcnt: St.Counts(Re.Nums.has_host(n), m, 1, Nms.n16(), pg), hfmem: St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, 0n),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(Fr.Depth(cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m), r5: Ov.Reads(m, 0, 5, 0),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
      K.P2({W.Size(m2, 2) == Some{z} : Maybe<&2, U32>},
        W.Holds(m2, 0, St.At(Nms.n19()), U32.from_nat(q2), 0)))):
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{Nms.n20()}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hne_st = Equal.trans(Bool, Nat.is_eq(st, Nms.n19()), Nat.is_eq(Nms.n19(), st), False{}, Q.neq.sym(st, Nms.n19()),
    K.lt.ne(Nms.n19(), st, K.le.lt(Nms.n19(), st, Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{Nms.n20()}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}))))
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m, 2), Some{z}, W.puts.size(m, 0, St.At(Nms.n19()), U32.from_nat(q2), 0, m2, 2, p), hsz1)
  +hq2_h = W.puts.there(m, 0, St.At(Nms.n19()), U32.from_nat(q2), 0, m2, {==}, p)
  +hfcnt2 = ready.put(Re.Nums.has_host(n), m, 2, Nms.n18(), fpg, q2, m2, p, {==}, {==}, {==}, {==}, hr)
  +harr2 : St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m2) =
    (St.words.put.buf(fws, m, 0, St.At(Nms.n19()), U32.from_nat(q2), 0, m2, n, 2, 0n, p, {==}, hfmem), hfcnt2)
  (((St.calm.put.ctl(m, Nms.n19(), U32.from_nat(q2), 0, m2, two, p, {==}, {==}, hcalm),
     (Fr.room.put(m, 0, {==}, St.At(Nms.n19()), U32.from_nat(q2), 0, m2, top, p, hroom),
      ((gap.put(gs, m, Nms.n19(), U32.from_nat(q2), 0, m2, n, p, {==}, {==}, {==}, hgs, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(Nms.n19()), U32.from_nat(q2), 0, m2, n, 1, 0n, p, {==}, hmem),
         (counts.put.other(Re.Nums.has_host(n), m, Nms.n19(), U32.from_nat(q2), 0, m2, 1, Nms.n16(), pg, p, {==}, {==}, {==}, {==}, hcnt),
          harr2))),
       (Rf.words.put.below(vs, m, 0, Nms.n19(), U32.from_nat(q2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
        Wr.calls.put.below(cs, n, top, m, Nms.n19(), U32.from_nat(q2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
    Sp.r5.put.ctl(m, Nms.n19(), U32.from_nat(q2), 0, m2, p, {==}, {==}, r5)),
   (holds.put.ctl.other(m, Nms.n19(), U32.from_nat(q2), 0, m2, st, lv, 0, p, {==}, hst_fit, hne_st, hlt),
    (hsz2, hq2_h)))

def Gb.Mid(fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Fr.Room(m, top),
    K.P2(St.Words(gs, n, m, 0, 8n),
      K.P2(St.Words(ws, n, m, 1, 0n),
        K.P2(Bool.pick(Data, fl,
               K.P2(St.Counts(Re.Nums.has_host(n), m, 1, Nms.n16(), pg), St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, 0n)),
               St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m)),
          K.P2(St.Words(vs, n, m, 0, Fr.Fp(Fr.Depth(cs), top, bank)),
            Fr.Calls(cs, n, top, m))))))

def gb.mid.room(+fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)) -> Fr.Room(m, top):
  (hr, _) = mid
  hr

def gb.mid.low.inner(fl: Bool, +n: Re.Nums, +ws: List<&2, Nt.Wd>, +pg: Nat, +ws1: List<&2, Lo.Low>, +m: Mm.Buffers, +m1: Mm.Buffers,
  +lw: Lo.Lows(ws1, m, m1),
  hmid: Bool.pick(Data, fl, K.P2(St.Counts(Re.Nums.has_host(n), m, 1, Nms.n16(), pg), St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, 0n)), St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m))) ->
  Bool.pick(Data, fl, K.P2(St.Counts(Re.Nums.has_host(n), m1, 1, Nms.n16(), pg), St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m1, 2, 0n)), St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m1)):
  match fl hmid:
    case False{} harr:
      St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m1, harr,
        +fws => fa => St.words.low(fws, ws1, n, m, m1, 2, 0n, lw, {==}, fa),
        +fpg => fc => St.counts.low(Re.Nums.has_host(n), ws1, m, m1, 2, Nms.n18(), fpg, lw, {==}, {==}, fc))
    case True{} Tuple{hcnt, hfmem}:
      (St.counts.low(Re.Nums.has_host(n), ws1, m, m1, 1, Nms.n16(), pg, lw, {==}, {==}, hcnt),
       St.words.low(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), ws1, n, m, m1, 2, 0n, lw, {==}, hfmem))

def gb.mid.low(+fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ws1: List<&2, Lo.Low>, +m: Mm.Buffers, +m1: Mm.Buffers,
  +lw: Lo.Lows(ws1, m, m1),
  +bounds: Sp.Limits(gs, Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)) ->
  Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m1):
  (+hgs, (+hvs, +hsp)) = bounds
  (+hroom, (hgs_w, (hmem, (hmid, (hvs_w, hcalls))))) = mid
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +hgs_f = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(gs), 8n), Nms.n32(),
    Li.le([Nv.Wds.length(gs)], [Li.Two{Li.E.v{0n}, Li.E.k{24n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{Nms.n32()}, (St.regs.le(gs, hgs), Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==})
  +hf_vs = N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})
  (Fr.room.low(ws1, m, m1, top, lw, hroom),
   (St.words.low.ctl(gs, ws1, n, m, m1, 8n, lw, {==}, hgs_f, hgs_w),
    (St.words.low(ws, ws1, n, m, m1, 1, 0n, lw, {==}, hmem),
     (gb.mid.low.inner(fl, n, ws, pg, ws1, m, m1, lw, hmid),
      (St.words.low.ctl(vs, ws1, n, m, m1, fp, lw, h6f, hf_vs, hvs_w),
       Fr.calls.low(cs, n, top, ws1, m, m1, lw, hroom, hsp16, hcalls))))))

def gb.mid.resize(fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m5: Mm.Buffers, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hat5: {Mm.Buffers.at(m5, Gb.buf(fl)) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  +hsz_le: {U32.is_le(sz1, sz2) == True{} : Bool},
  mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m5)) ->
  Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, Hs.Resize(m5, Gb.buf(fl), sz2, tws, tcs)):
  match fl hat5 mid:
    case False{} hat50 Tuple{hroom5, Tuple{hgs_w5, Tuple{hmem5, Tuple{harr5, Tuple{hvs_w5, hcalls5}}}}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      (room.resize.other(m5, 1, top, sz2, tws, tcs, {==}, {==}, hroom5),
       (words.resize.other(gs, n, m5, 1, 0, 8n, sz2, tws, tcs, {==}, hgs_w5),
        (words.resize.same(ws, n, m5, 1, 0n, sz1, sz2, tws, tcs, hat50, hsz_le, hmem5),
         (St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m5, Hs.Resize(m5, 1, sz2, tws, tcs), harr5,
            +fws => fa => words.resize.other(fws, n, m5, 1, 2, 0n, sz2, tws, tcs, {==}, fa),
            +fpg => fc => counts.resize.other(Re.Nums.has_host(n), m5, 1, 2, Nms.n18(), fpg, sz2, tws, tcs, {==}, {==}, fc)),
          (words.resize.other(vs, n, m5, 1, 0, fp, sz2, tws, tcs, {==}, hvs_w5),
           calls.resize.other(cs, n, top, m5, 1, sz2, tws, tcs, {==}, hcalls5))))))
    case True{} hat50 Tuple{hroom5, Tuple{hgs_w5, Tuple{hmem5, Tuple{Tuple{hcnt5, hfmem5}, Tuple{hvs_w5, hcalls5}}}}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      (room.resize.other(m5, 2, top, sz2, tws, tcs, {==}, {==}, hroom5),
       (words.resize.other(gs, n, m5, 2, 0, 8n, sz2, tws, tcs, {==}, hgs_w5),
        (words.resize.other(ws, n, m5, 2, 1, 0n, sz2, tws, tcs, {==}, hmem5),
         ((counts.resize.other(Re.Nums.has_host(n), m5, 2, 1, Nms.n16(), pg, sz2, tws, tcs, {==}, {==}, hcnt5),
           words.resize.same(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m5, 2, 0n, sz1, sz2, tws, tcs, hat50, hsz_le, hfmem5)),
          (words.resize.other(vs, n, m5, 2, 0, fp, sz2, tws, tcs, {==}, hvs_w5),
           calls.resize.other(cs, n, top, m5, 2, sz2, tws, tcs, {==}, hcalls5))))))

def gb.mid.setq(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0, m2),
  +hsz: {W.Size(m, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
  +hr: Ready(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hcalm: Aw.Calm(m, two),
  mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m),
  r5: Ov.Reads(m, 0, 5, 0),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
      HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q2, m2))):
  match fl p hsz hr mid:
    case False{} p0 hsz0 hr0 Tuple{hroom, Tuple{hgs_w, Tuple{hmem, Tuple{harr, Tuple{hvs_w, hcalls}}}}}:
      inv.grow.setq.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, m, m2, p0, hsz0, hr0, hgs, hvs, ht_hi, hsp, hcalm, hroom, hgs_w, hmem, harr, hvs_w, hcalls, r5, hlt)
    case True{} p0 hsz0 hr0 Tuple{hroom, Tuple{hgs_w, Tuple{hmem, Tuple{Tuple{hcnt, hfmem}, Tuple{hvs_w, hcalls}}}}}:
      inv.grow.setq.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, m, m2, p0, hsz0, hr0, hgs, hvs, ht_hi, hsp, hcalm, hroom, hgs_w, hmem, hcnt, hfmem, hvs_w, hcalls, r5, hlt)

def gb.same2.resize(fl: Bool, +m5: Mm.Buffers, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>,
  +hat5: {Mm.Buffers.at(m5, Gb.buf(fl)) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}) ->
  Bf.SameBuf2(m5, Hs.Resize(m5, Gb.buf(fl), sz2, tws, tcs)):
  Hs.same2.resize(m5, Gb.buf(fl), sz1, sz2, tws, tcs, hat5)

def gb.buf.lt3(fl: Bool) -> {U32.is_lt(Gb.buf(fl), 3) == True{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.buf.ne3(fl: Bool) -> {U32.is_eq(3, Gb.buf(fl)) == False{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.buf.ne0(fl: Bool) -> {U32.is_eq(0, Gb.buf(fl)) == False{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.buf.ne_ob(fl: Bool) -> {U32.is_eq(Gb.obuf(fl), Gb.buf(fl)) == False{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.p.ge6(fl: Bool) -> Li.Le(6n, Gb.pn(fl)):
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.p.fits(fl: Bool) -> {N.fits(Nms.n31(), Gb.pn(fl)) == True{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def step.host.grow.gen.put(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +k1: Nat, +k2: Nat, +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 1n),
  +s3_01: Bl.Same3(m, m1), +s2_01: Bf.SameBuf2(m, m1),
  +eszo_01: {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>},
  +hsz1: {W.Size(m1, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
  +hr: Ready(Re.Nums.has_host(n), m1, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hcalm1: Aw.Calm(m1, two),
  mid1: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hup: Aw.First(Sure.Steps(k2, Sure.Steps(k1, c, most), most), m1, left, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, b, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}),
  ins: An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q2, m2)),
            {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+m2, +hp) = can
  +sp = Fr.Depth(cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +pc2 = U32.add(U32.add(pc, 4), 4)
  +at2 = Aw.going.first(Sure.Steps(k2, Sure.Steps(k1, c, most), most), left, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc, m2, b, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), most, hup,
    An.does_none(58, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2, m1, False{}, pc2, fp, alt, U32.from_nat(sp), acc, Gb.q(fl), U32.from_nat(q2), 0, fp, m2,
      ins, gb.ch.setq(fl, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(q2), 0, y1, y2, m1, m2, hp, gb.q.puts(two, fl)), ({==}, {==})))
  +res = gb.mid.setq(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, m1, m2, hp, hsz1, hr, hgs, hvs, ht_hi, hsp, hcalm1, mid1, r5_1, hlt1)
  +hi2 = K.p2.fst(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q2, m2)), res)
  +hpost2 = K.p2.snd(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q2, m2)), res)
  +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Gb.obuf(fl)), W.Size(m1, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), W.puts.size(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0, m2, Gb.obuf(fl), hp), eszo_01)
  +ktot = Nat.add(k1, 1n+k2)
  +ecfg : {Sure.Steps(ktot, c, most) == Sure.Step(Sure.Steps(k2, Sure.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(Nat.add(k1, 1n+k2), c, most), Sure.Steps(1n+k2, Sure.Steps(k1, c, most), most), Sure.Step(Sure.Steps(k2, Sure.Steps(k1, c, most), most), most),
      Hs.steps.add(k1, 1n+k2, c, most), Sp.steps.succ(k2, Sure.Steps(k1, c, most), most))
  (ktot, (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{5n}, (hk1, (hk2, Unit{})), {==}),
     (Bf.trans(3, m2, m1, m, Bl.same3.put(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0, m2, hp, {==}), s3_01),
      (Bf.same2.trans(m, m1, m2, s2_01, Bf.same2.put(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0, m2, hp, {==})),
       (hi2, ((hpost2, eszo_02),
         %Equal.sym(Md.Cfg, Sure.Steps(ktot, c, most), Sure.Step(Sure.Steps(k2, Sure.Steps(k1, c, most), most), most), ecfg) :
           Aw.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io));
         at2)))))))

def step.host.grow.gen.woke(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2: Nat, +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat, +io: Sp.Streams, +most: U32,
  +hk1: L.Le(k1, 3n), +s3_f: Bl.Same3(m, m_fin), +s2_f: Bf.SameBuf2(m, m_fin),
  +eszo_f: {W.Size(m_fin, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>},
  +hsz_f: {W.Size(m_fin, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
  +hr: Ready(Re.Nums.has_host(n), m_fin, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), q2),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +mid_f: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m_fin),
  hlt_f: W.Holds(m_fin, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  woke: Hs.Begun45(Sure.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, U32.from_nat(q2), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q2, m2)),
            {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k2, (+m1, (+ws2, (+left, (+b, (+ts, (+hk2, (+lw2, (calm1, (r4c_1, (+r5_1, hup))))))))))) = woke
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hroom_f = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m_fin, mid_f)
  +s3_01 = Bf.trans(3, m1, m_fin, m, Bl.same3.low(ws2, m_fin, m1, lw2), s3_f)
  +s2_01 = Bf.same2.trans(m, m_fin, m1, s2_f, Bf.same2.low(ws2, m_fin, m1, lw2))
  +eszo_01 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Gb.obuf(fl)), W.Size(m_fin, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), Lo.size(ws2, m_fin, m1, Gb.obuf(fl), lw2), eszo_f)
  +hst_fit = Fr.room.fits(m_fin, top, st, hroom_f, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, Gb.buf(fl)), W.Size(m_fin, Gb.buf(fl)), Some{z}, Lo.size(ws2, m_fin, m1, Gb.buf(fl), lw2), hsz_f)
  +hr1 = ready.low(Re.Nums.has_host(n), ws2, m_fin, m1, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), q2, lw2, gb.p.ge6(fl), gb.p.fits(fl), hr)
  +mid1 = gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws2, m_fin, m1, lw2, (hgs, (hvs, hsp)), mid_f)
  +hroom1 = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m1, mid1)
  +hlt1 = holds.low.ctl(ws2, m_fin, m1, st, lv, 0, lw2, hge6_st, hst_fit, hlt_f)
  step.host.grow.gen.put(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, z, t, lv, y1, y2, c, m, m1, pc, acc, k1, k2, left, b, ts, io, most,
    hk1, hk2, s3_01, s2_01, eszo_01, hsz1, hr1, hgs, hvs, ht_hi, hsp, calm1, mid1, r5_1, hlt1, hup,
    fins_q(m1)(s3_01)(r4c_1)(r5_1), Fr.room.can(m1, top, Gb.qn(fl), U32.from_nat(q2), 0, hroom1, gb.q.end(fl, top)))

def ne.below64(+q_nat: Nat, +j: Nat, +fp: Nat, +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfp64: Li.Le(Nms.n64(), fp)) ->
  {Nat.is_eq(q_nat, Nat.add(j, fp)) == False{} : Bool}:
  K.lt.ne(q_nat, Nat.add(j, fp), K.le.lt(q_nat, Nat.add(j, fp),
    Li.le([q_nat, j, fp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n64()}}, Li.Two{Li.E.k{Nms.n64()}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hq64, (hfp64, Unit{})), {==})))

def mid.fit(+vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, +m: Mm.Buffers, +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hroom: Fr.Room(m, top)) -> {N.fits(Nms.n31(), Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool}:
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  N.fits.le(Nms.n31(), Nat.add(Nv.Wds.length(vs), fp), Fr.Frame.end(top), Li.le([Nv.Wds.length(vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(Nms.n16(), Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n64()}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, Nms.n16(), Nat.double(top), hsp), Unit{}))), {==}), Fr.room.fits.end(m, top, hroom))

def mid.below(+cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, +k: Nat, +h: Li.Le(k, Nms.n64())) -> Li.Le(k, Fr.Fp(Fr.Depth(cs), top, bank)):
  K.le.trans(k, Nms.n64(), Fr.Fp(Fr.Depth(cs), top, bank), h, Fr.fp.ge64(Fr.Depth(cs), top, bank))

def mid.depth(+cs: List<&2, Fr.Saved>, +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) -> Li.Le(Fr.Depth(cs), Nms.n16()):
  +sp = Fr.Depth(cs)
  Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n16()}}], Li.E.v{0n}, Li.E.k{Nms.n16()}, (hsp, Unit{}), {==})

# the facts of the buffers go over the change
def gb.mid.put(fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +lo: U32, +hi: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Gb.qn(fl)), lo, hi, m2), +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)) -> Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m2):
  match fl p mid:
    case False{} +p0 Tuple{+hroom, Tuple{hgs_w, Tuple{hmem, Tuple{harr, Tuple{hvs_w, hcalls}}}}}:
      (Fr.room.put(m, 0, {==}, St.At(Nms.n17()), lo, hi, m2, top, p0, hroom), (gap.put(gs, m, Nms.n17(), lo, hi, m2, n, p0, {==}, {==}, {==}, hgs, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(Nms.n17()), lo, hi, m2, n, 1, 0n, p0, {==}, hmem),
         (St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr, +fws => fa => St.words.put.buf(fws, m, 0, St.At(Nms.n17()), lo, hi, m2, n, 2, 0n, p0, {==}, fa),
            +fpg => fc => counts.put.other(Re.Nums.has_host(n), m, Nms.n17(), lo, hi, m2, 2, Nms.n18(), fpg, p0, {==}, {==}, {==}, {==}, fc)),
          (Rf.words.put.below(vs, m, 0, Nms.n17(), lo, hi, m2, n, Fr.Fp(Fr.Depth(cs), top, bank), p0, {==}, mid.fit(vs, cs, top, bank, m, hvs, hsp, hroom), mid.below(cs, top, bank, Nms.n18(), {==}), hvs_w),
           Wr.calls.put.below(cs, n, top, m, Nms.n17(), lo, hi, m2, p0, {==}, hroom, mid.depth(cs, hsp), {==}, hcalls))))))
    case True{} +p0 Tuple{+hroom, Tuple{hgs_w, Tuple{hmem, Tuple{Tuple{hcnt, hfmem}, Tuple{hvs_w, hcalls}}}}}:
      (Fr.room.put(m, 0, {==}, St.At(Nms.n19()), lo, hi, m2, top, p0, hroom), (gap.put(gs, m, Nms.n19(), lo, hi, m2, n, p0, {==}, {==}, {==}, hgs, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(Nms.n19()), lo, hi, m2, n, 1, 0n, p0, {==}, hmem),
         ((counts.put.other(Re.Nums.has_host(n), m, Nms.n19(), lo, hi, m2, 1, Nms.n16(), pg, p0, {==}, {==}, {==}, {==}, hcnt), St.words.put.buf(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), m, 0, St.At(Nms.n19()), lo, hi, m2, n, 2, 0n, p0, {==}, hfmem)),
          (Rf.words.put.below(vs, m, 0, Nms.n19(), lo, hi, m2, n, Fr.Fp(Fr.Depth(cs), top, bank), p0, {==}, mid.fit(vs, cs, top, bank, m, hvs, hsp, hroom), mid.below(cs, top, bank, Nms.n20(), {==}), hvs_w),
           Wr.calls.put.below(cs, n, top, m, Nms.n19(), lo, hi, m2, p0, {==}, hroom, mid.depth(cs, hsp), {==}, hcalls))))))

def Over.all(fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +z: U32, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  K.P2(Bl.Same3(m, u), K.P2(Bf.SameBuf2(m, u), K.P2({W.Size(u, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, K.P2({W.Size(u, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>},
    K.P2(W.Holds(u, 0, St.At(Gb.pn(fl)), U32.from_nat(Gb.pg(fl, ws, pg)), 0), K.P2(Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, u), W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)))))))

def pn.put(fl: Bool, +m: Mm.Buffers, +lo: U32, +hi: U32, +m2: Mm.Buffers, +x: U32, p: W.Put(m, 0, St.At(Gb.qn(fl)), lo, hi, m2), h: W.Holds(m, 0, St.At(Gb.pn(fl)), x, 0)) -> W.Holds(m2, 0, St.At(Gb.pn(fl)), x, 0):
  match fl p h:
    case False{} p0 h0:
      holds.put.ctl.other(m, Nms.n17(), lo, hi, m2, Nms.n16(), x, 0, p0, {==}, {==}, {==}, h0)
    case True{} p0 h0:
      holds.put.ctl.other(m, Nms.n19(), lo, hi, m2, Nms.n18(), x, 0, p0, {==}, {==}, {==}, h0)

def qn.fits(fl: Bool) -> {N.fits(Nms.n31(), Gb.qn(fl)) == True{} : Bool}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def qn.ne(fl: Bool, +t: Nat, +cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool) -> {Nat.is_eq(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), Gb.qn(fl)) == False{} : Bool}:
  match fl:
    case False{}:
      Equal.trans(Bool, Nat.is_eq(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), Nms.n17()), Nat.is_eq(Nms.n17(), Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), False{}, Q.neq.sym(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), Nms.n17()), ne.below64(Nms.n17(), t, Fr.Fp(Fr.Depth(cs), top, bank), {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank)))
    case True{}:
      Equal.trans(Bool, Nat.is_eq(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), Nms.n19()), Nat.is_eq(Nms.n19(), Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), False{}, Q.neq.sym(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), Nms.n19()), ne.below64(Nms.n19(), t, Fr.Fp(Fr.Depth(cs), top, bank), {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank)))

def aged.put(+fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +z: U32, +m: Mm.Buffers, +u: Mm.Buffers, +u2: Mm.Buffers, +hi: U32,
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hst: {N.fits(Nms.n31(), Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  +p: W.Put(u, 0, St.At(Gb.qn(fl)), 65536, hi, u2), h: Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u)) -> Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u2):
  (s3, (s2, (so, (sz, (hp, (mid, hl)))))) = h
  (Bf.trans(3, u2, u, m, Bl.same3.put(u, 0, St.At(Gb.qn(fl)), 65536, hi, u2, p, {==}), s3),
   (Bf.same2.trans(m, u, u2, s2, Bf.same2.put(u, 0, St.At(Gb.qn(fl)), 65536, hi, u2, p, {==})),
    (Equal.trans(Maybe<&2, U32>, W.Size(u2, Gb.obuf(fl)), W.Size(u, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), W.puts.size(u, 0, St.At(Gb.qn(fl)), 65536, hi, u2, Gb.obuf(fl), p), so),
     (Equal.trans(Maybe<&2, U32>, W.Size(u2, Gb.buf(fl)), W.Size(u, Gb.buf(fl)), Some{z}, W.puts.size(u, 0, St.At(Gb.qn(fl)), 65536, hi, u2, Gb.buf(fl), p), sz),
      (pn.put(fl, u, 65536, hi, u2, U32.from_nat(Gb.pg(fl, ws, pg)), p, hp),
       (gb.mid.put(fl, n, top, ws, gs, pg, vs, cs, bank, u, 65536, hi, u2, p, hgs, hvs, hsp, mid),
        holds.put.ctl.other(u, Gb.qn(fl), 65536, hi, u2, Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank)), lv, 0, p, qn.fits(fl), hst, qn.ne(fl, t, cs, top, bank), hl)))))))

def aged.over(y: Bool, +fl: Bool, +n: Re.Nums, +top: Nat, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +z: U32, +m: Mm.Buffers, +u: Mm.Buffers, +u2: Mm.Buffers,
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hst: {N.fits(Nms.n31(), Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))) == True{} : Bool},
  a: Aged(y, u, St.At(Gb.qn(fl)), u2), h: Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u)) -> Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u2):
  match y a:
    case False{} e:
      %e : Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, _)
      h
    case True{} Tuple{+hi, +p}:
      aged.put(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, z, m, u, u2, hi, hgs, hvs, hsp, hst, p, h)

# the word of the register q
def count.qn(fl: Bool) -> {Sure.Count(Gb.buf(fl)) == St.At(Gb.qn(fl)) : U32}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def step.host.grow.gen.aged(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat, +io: Sp.Streams, +most: U32,
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hk1: L.Le(k1, 3n), +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  calm_f: Aw.Calm(m_fin, two), r4c_f: Ov.Reads(m_fin, 0, 4, U32.from_nat(q2)), r5_f: Ov.Reads(m_fin, 0, 5, 0),
  hat_f: Aw.Begun(Sure.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)),
  all: Over.all(fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, U32.mul(U32.from_nat(q2), 16384), m, m_fin)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)),
            {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+s3_f, (+s2_f, (+eszo_f, (+hsz_f, (hp_f, (+mid_f, hlt_f)))))) = all
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +hr_f = ready.own(Re.Nums.has_host(n), hw, m_fin, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), q2, K.le.trans(Gb.pg(fl, ws, pg), q, q2, hle_pq, hle_qq2), hlt_q2, hsz_f, hp_f)
  step.host.grow.gen.woke(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, sz2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most,
    hk1, s3_f, s2_f, eszo_f, hsz_f, hr_f, hgs, hvs, ht_hi, hsp, mid_f, hlt_f, fins_q,
    Hs.begun45(Sure.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(q2), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, calm_f, r4c_f, r5_f, hat_f))

def step.host.grow.gen.of(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hsz_le: {U32.is_le(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hp0: W.Holds(m, 0, St.At(Gb.pn(fl)), U32.from_nat(Gb.pg(fl, ws, pg)), 0),
  +mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2),
  gc: GrowConcrete(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Gb.buf(fl), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), io, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)),
            {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k1, (+m5, (+ws1, (+tws, (+tcs, (+m_e, (+ws_p, (+hk1, (+l1, (+hat5, (+l_p, (+m_fin, (aged, (calm_f, (r4c_f, (r5_f, hat_f)))))))))))))))) = gc
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +sz1 = U32.mul(U32.from_nat(q), 16384)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +m_res = Hs.Resize(m5, Gb.buf(fl), sz2, tws, tcs)
  +hroom = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  # Across l1: m -> m5
  +s3_5 = Bl.same3.low(ws1, m, m5, l1)
  +s2_5 = Bf.same2.low(ws1, m, m5, l1)
  +eszo_5 = Lo.size(ws1, m, m5, Gb.obuf(fl), l1)
  +hp5 = holds.low.ctl(ws1, m, m5, Gb.pn(fl), U32.from_nat(Gb.pg(fl, ws, pg)), 0, l1, gb.p.ge6(fl), gb.p.fits(fl), hp0)
  +mid5 = gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws1, m, m5, l1, (hgs, (hvs, hsp)), mid)
  +hlt5 = holds.low.ctl(ws1, m, m5, st, lv, 0, l1, hge6_st, hst_fit, hlt)
  # Across Resize(m5, Gb.buf(fl), sz2, tws, tcs): m5 -> m_res
  +s3_r = Bf.trans(3, m_res, m5, m, Hs.resize.at.other(m5, Gb.buf(fl), 3, sz2, tws, tcs, gb.buf.ne3(fl)), s3_5)
  +s2_r = Bf.same2.trans(m, m5, m_res, s2_5, gb.same2.resize(fl, m5, sz1, sz2, tws, tcs, hat5))
  +eszo_r = Equal.trans(Maybe<&2, U32>, W.Size(m_res, Gb.obuf(fl)), W.Size(m5, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), Hs.resize.size.other(m5, Gb.buf(fl), Gb.obuf(fl), sz2, tws, tcs, gb.buf.ne_ob(fl)), eszo_5)
  +hsz_r = Hs.resize.size.same(m5, Gb.buf(fl), sz2, tws, tcs)
  +hp_r = holds.resize.other(m5, Gb.buf(fl), 0, St.At(Gb.pn(fl)), U32.from_nat(Gb.pg(fl, ws, pg)), 0, sz2, tws, tcs, gb.buf.ne0(fl), hp5)
  +mid_r = gb.mid.resize(fl, n, top, ws, gs, pg, vs, cs, bank, m5, sz1, sz2, tws, tcs, hat5, hsz_le, mid5)
  +hlt_r = holds.resize.other(m5, Gb.buf(fl), 0, St.At(st), lv, 0, sz2, tws, tcs, gb.buf.ne0(fl), hlt5)
  # Across l_p: m_res -> m_e
  +s3_e = Bf.trans(3, m_e, m_res, m, Bl.same3.low(ws_p, m_res, m_e, l_p), s3_r)
  +s2_e = Bf.same2.trans(m, m_res, m_e, s2_r, Bf.same2.low(ws_p, m_res, m_e, l_p))
  +eszo_e = Equal.trans(Maybe<&2, U32>, W.Size(m_e, Gb.obuf(fl)), W.Size(m_res, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), Lo.size(ws_p, m_res, m_e, Gb.obuf(fl), l_p), eszo_r)
  +hsz_e = Equal.trans(Maybe<&2, U32>, W.Size(m_e, Gb.buf(fl)), W.Size(m_res, Gb.buf(fl)), Some{sz2}, Lo.size(ws_p, m_res, m_e, Gb.buf(fl), l_p), hsz_r)
  +hp_e = holds.low.ctl(ws_p, m_res, m_e, Gb.pn(fl), U32.from_nat(Gb.pg(fl, ws, pg)), 0, l_p, gb.p.ge6(fl), gb.p.fits(fl), hp_r)
  +mid_e = gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws_p, m_res, m_e, l_p, (hgs, (hvs, hsp)), mid_r)
  +hroom_e = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m_e, mid_e)
  +hlt_e = holds.low.ctl(ws_p, m_res, m_e, st, lv, 0, l_p, hge6_st, hst_fit, hlt_r)
  # the word that counts the pages: m_e -> m_fin
  +all = aged.over(Md.Gives(most), fl, n, top, ws, gs, pg, vs, cs, bank, t, lv, sz2, m, m_e, m_fin, hgs, hvs, hsp, hst_fit,
    (%count.qn(fl) : Aged(Md.Gives(most), m_e, _, m_fin); aged), (s3_e, (s2_e, (eszo_e, (hsz_e, (hp_e, (mid_e, hlt_e)))))))
  step.host.grow.gen.aged(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most, hle_pq, hle_qq2, hlt_q2, hw, hk1, hgs, hvs, ht_hi, hsp, fins_q, calm_f, r4c_f, r5_f, hat_f, all)

def gb.inv5.split(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.P2(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m))):
  match fl:
    case False{}:
      ((hcalm, (hroom, ((hgs_w, (hmem, (_, harr))), (hvs_w, hcalls)))), r5) = hi5
      (hcalm, (r5, (hroom, (hgs_w, (hmem, (harr, (hvs_w, hcalls)))))))
    case True{}:
      ((hcalm, (hroom, ((hgs_w, (hmem, (hcnt, (hfmem, _)))), (hvs_w, hcalls)))), r5) = hi5
      (hcalm, (r5, (hroom, (hgs_w, (hmem, ((hcnt, hfmem), (hvs_w, hcalls)))))))

def dry.quiet(fl: Bool, +n: Re.Nums, +most: U32, dry: Dry(fl, n, most)) -> {(Sure.Question.of(4, Gb.buf(fl)) && Md.Gives(most)) == False{} : Bool}:
  match fl dry:
    case False{} n:
      n
    case True{} _:
      {==}

# LAW: Host.put(4, b, need) + Reg.put(q_reg, Ref.reg{2}) grows buffer b to q2 pages and restores Inv5 in <= 5 steps
def step.host.grow.gen(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +need: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Dry(fl, n, most),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(need), Md.Cap(most)) : U32},
  +hsz: {W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(Gb.pn(fl)), U32.from_nat(Gb.pg(fl, ws, pg)), 0),
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Gb.buf(fl), 0, U32.from_nat(need), 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, y1, y2)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)),
            {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp_i5 = gb.inv5.split(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)
  +hcalm = K.p2.fst(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +sp_r5m = K.p2.snd(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +r5 = K.p2.fst(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +mid = K.p2.snd(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +hroom = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hroom, hsp, htop)
  +fq = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q))
  +fq2 = Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2))
  +ediv = div.mul.page(q, fq)
  +eq2_sz : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(need), Md.Cap(most)) : U32} =
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), ediv) : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, U32.from_nat(need), Md.Cap(most)) : U32}; eq2)
  step.host.grow.gen.of(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, pc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hle_pq, hle_qq2, hlt_q2, mul16384.le(q, q2, hle_qq2, fq2), hw, hgs, hvs, ht_hi, hsp, hp0, mid, hlt, fins_q,
    serve.grow.con(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Gb.buf(fl), U32.from_nat(need), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), Sp.Streams{gs_h, xs, qs}, most, hm,
      gb.buf.lt3(fl), gb.buf.ne0(fl), gb.buf.ne3(fl), hsz, eq2_sz, nz,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, Gb.buf(fl), 0, U32.from_nat(need), 0, gs_h, xs, qs, most, hcalm, r5, nz, hat, dry.quiet(fl, n, most, dry), fins_h)))

# 5. Decoding Cd.Grow.put blocks and End-to-End Grow Simulation
# -------------------------------------------------------------

# 5a. PC stepping, bitwise helpers, StepP combinators, and RefVal for operand x

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def pc.step(k: Nat, pc: U32) -> U32:
  match k:
    case 0n:
      pc
    case 1n+j:
      U32.add(pc.step(j, pc), 4)

def pc.step.add(k: Nat, +pc: U32) -> {pc.step(k, pc) == U32.add(pc, Gr.U(Nat.mul(k, 4n))) : U32}:
  match k:
    case 0n:
      Gr.eq([], [pc], Gr.G.v{0n}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{0}}, {==})
    case 1n++j:
      %Equal.sym(U32, pc.step(j, pc), U32.add(pc, Gr.U(Nat.mul(j, 4n))), pc.step.add(j, pc)) : {U32.add(_, 4) == U32.add(pc, Gr.U(Nat.add(4n, Nat.mul(j, 4n)))) : U32}
      Gr.eq([Nat.mul(j, 4n)], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{4}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}}}, {==})

def pc.jump(+i: Nat, +j: Nat, +off: Nat, +pc: U32, +e: {Nat.add(Nat.mul(i, 4n), off) == Nat.mul(j, 4n) : Nat}) ->
  {U32.add(pc.step(i, pc), Gr.U(off)) == pc.step(j, pc) : U32}:
  %Equal.sym(U32, pc.step(i, pc), U32.add(pc, Gr.U(Nat.mul(i, 4n))), pc.step.add(i, pc)) : {U32.add(_, Gr.U(off)) == pc.step(j, pc) : U32}
  %Equal.sym(U32, pc.step(j, pc), U32.add(pc, Gr.U(Nat.mul(j, 4n))), pc.step.add(j, pc)) : {U32.add(U32.add(pc, Gr.U(Nat.mul(i, 4n))), Gr.U(off)) == _ : U32}
  %e : {U32.add(U32.add(pc, Gr.U(Nat.mul(i, 4n))), Gr.U(off)) == U32.add(pc, Gr.U(_)) : U32}
  Gr.eq([Nat.mul(i, 4n), off], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})

def mode.words.tail(x: Cd.Ref, +at: U32, +ws: List<&2, Cd.Word32>, n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Re.Pool(n, x, ws), n, Nil{}), m, kc)) ->
  De.Code(De.Link.words(ws, n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at)))):
  match x n hk:
    case Cd.Ref.local{_} Re.Nums{_, _, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.const{_, _} Re.Nums{_, _, _} Tuple{_, Tuple{_, hrest}}:
      %De.add.two(kc) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      hrest
    case Cd.Ref.cell{_, _} Re.Nums{_, _, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.reg{_} Re.Nums{_, _, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.any{} Re.Nums{_, _, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, H.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0

# Operand x evaluating to (U32.from_nat(xv), 0) at (pc_i, at_i, m1)
def RefVal(+two: U32, +x: Cd.Ref, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc_i: U32, +at_i: U32, +m1: Mm.Buffers) -> Data:
  +mx = Cd.Ref.mode(x, at_i)
  Sigma<&2, &2, O.Mode, px =>
    K.P2({De.Mode.m(mx) == O.Mode.number(px) : U32},
      K.P2({N.fits(Nms.n20(), U32.to_nat(De.Mode.e(mx))) == True{} : Bool},
        O.Arg(px, two, De.Mode.a(mx), De.Mode.e(mx), pc_i, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), m1, U32.from_nat(xv), 0)))>

# Slot k in buffer 0 is unchanged between m and m1 (for XArg0/XArg1 when x = Ref.local{len(vs)})
def SameAt(+m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat) -> Data:
  K.P2({Me.Read(m1, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>},
       {Me.Read(m1, 0, U32.add(St.At(k), 1)) == Me.Read(m, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>})

def same_at.refl(+m: Mm.Buffers, +k: Nat) -> SameAt(m, m, k):
  ({==}, {==})

def same_at.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  h1: SameAt(m, m1, k), h2: SameAt(m1, m2, k)) -> SameAt(m, m2, k):
  (a1, b1) = h1
  (a2, b2) = h2
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(k)), Me.Read(m1, 0, St.At(k)), Me.Read(m, 0, St.At(k)), a2, a1),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(k), 1)), Me.Read(m1, 0, U32.add(St.At(k), 1)), Me.Read(m, 0, U32.add(St.At(k), 1)), b2, b1))

def same_at.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat,
  +l: Lo.Lows(ws, m, m1), +hge6: Li.Le(6n, k), +hfk: {N.fits(Nms.n31(), k) == True{} : Bool}) -> SameAt(m, m1, k):
  (Lo.other(ws, m, m1, 0, St.At(k), l, St.at.far.lo(k, hfk, hge6)),
   Lo.other(ws, m, m1, 0, U32.add(St.At(k), 1), l, St.at.far.hi(k, hfk, hge6)))

# Operand decoders for x at Instr 0 (pc, kc) and Instr 1 (pc+4, kc1)
def XArg0(+x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Re.Pool(n, x, [Cd.Word32.k{65536}, Cd.Word32.k{0}]), n, Nil{}), m1, kc) ->
  Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
  SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) ->
  RefVal(two, x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)

def Kc1(+x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  U32.add(kc, U32.add(Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))), 2))

def XArg1(+x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  +pc1 = pc.step(1n, pc)
  +kc1 = Kc1(x, pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Re.Pool(n, x, Nil{}), n, Nil{}), m1, kc1) ->
  Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
  SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))) ->
  RefVal(two, x, xv, top, cs, bank, pc1, at1, m1)

def gb.inv.counts(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  St.Counts(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg)):
  match fl:
    case False{}:
      ((_, (_, ((_, (_, (hcnt, _))), _))), _) = hi5
      hcnt
    case True{}:
      ((_, (_, ((_, (_, (_, (_, hfcnt)))), _))), _) = hi5
      hfcnt

def step.pc(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc_a: U32, +pc_b: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  epc: {pc_a == pc_b : U32},
  st: StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc_a, acc2, io, most, P)) ->
  StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc_b, acc2, io, most, P):
  %epc : StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, _, acc2, io, most, P)
  st

def step.state(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +sa: Nt.State, +sb: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  es: {sa == sb : Nt.State},
  st: StepP(bound, n, top, two, sa, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(bound, n, top, two, sb, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  %es : StepP(bound, n, top, two, _, vs2, cs, bank, c, m, pc2, acc2, io, most, P)
  st

def step.weaken(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P: Mm.Buffers -> Data,
  hle: Li.Le(b1, b2),
  st: StepP(b1, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P)) ->
  StepP(b2, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P):
  (+k, (m2, (hk, rest))) = st
  (k, (m2, (K.le.trans(k, b1, b2, hk, hle), rest)))

def step.mapP(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +io: Sp.Streams, +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  f: @+m2: Mm.Buffers -> P1(m2) -> P2(m2),
  st: StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P1)) ->
  StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, io, most, P2):
  (k, (+m2, (hk, (s3, (s2, (hi2, (hp1, hat2))))))) = st
  (k, (m2, (hk, (s3, (s2, (hi2, (f(m2)(hp1), hat2)))))))

# 5b. Unfolding Cd.Grow.put instructions and decoding each instruction 0..11

def GrowTail11(+d: Nat, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.move{}, Cd.None64(), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(d)}}, rxs}

def GrowTail10(+d: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(2n, rc), rc), 2n)}}, GrowTail11(d, rxs)}

def GrowTail9(+p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.local{t}, Cd.Ref.any{}, 0, Cd.Word32.k{p}}, GrowTail10(d, rc, rxs)}

def GrowTail8(+p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.move{}, Cd.Ref.reg{p}, Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(d)}}, GrowTail9(p, d, t, rc, rxs)}

def GrowTail7(+p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.no{Ma.Op.lt{}}, Cd.Ref.reg{q}, Cd.Ref.local{t}, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 2n)}}, GrowTail8(p, d, t, rc, rxs)}

def GrowTail6(+p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.set{}, Cd.Ref.reg{2}, Cd.Ref.any{}, 0, Cd.Word32.k{q}}, GrowTail7(p, q, d, t, rc, rxs)}

def GrowTail5(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.host{}, Cd.Const(b, 0), Cd.Ref.local{1n+t}, 0, Cd.Word32.k{4}}, GrowTail6(p, q, d, t, rc, rxs)}

def GrowTail4(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.sub{}, Cd.Ref.local{t}, Cd.Ref.reg{q}, 0, Cd.Word32.k{U32.from_nat(1n+t)}}, GrowTail5(b, p, q, d, t, rc, rxs)}

def GrowTail3(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.lt{}, Cd.Ref.reg{q}, Cd.Ref.local{t}, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 2n)}}, GrowTail4(b, p, q, d, t, rc, rxs)}

def GrowTail2(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.lt{}, Cd.Ref.local{t}, Cd.Const(65536, 0), 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(10n, rc), inc.n(1n, rc)), 2n)}}, GrowTail3(b, p, q, d, t, rc, rxs)}

def GrowTail1(+b: U32, +p: U32, +q: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.add{}, Cd.Ref.reg{p}, x, 0, Cd.Word32.k{U32.from_nat(t)}}, GrowTail2(b, p, q, d, t, rc, rxs)}

def GrowTail0(+b: U32, +p: U32, +q: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>) -> List<&2, Cd.Instr>:
  Con{Cd.Instr{Ma.Op.lt{}, x, Cd.Const(65536, 0), 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(12n, rc), inc.n(1n, rc)), 2n)}}, GrowTail1(b, p, q, x, d, t, rc, rxs)}

def block.cast(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers,
  +pc1: U32, +pc2: U32, +kc1: U32, +kc2: U32,
  epc: {pc1 == pc2 : U32}, ekc: {kc1 == kc2 : U32},
  hb: Bl.Block(xs, n, m, pc1, kc1)) -> Bl.Block(xs, n, m, pc2, kc2):
  %epc : Bl.Block(xs, n, m, _, kc2)
  %ekc : Bl.Block(xs, n, m, pc1, _)
  hb

# the instructions alone, so that a checker compares them and not all that Block says of them
def gb.xs(fl: Bool, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>) ->
  {Out.xs(Cd.Grow.put(Gb.buf(fl), x, d, t, Cd.Out{rc, rtop, rxs})) == GrowTail0(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, d, t, rc, rxs) : List<&2, Cd.Instr>}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def gb.hb0(+fl: Bool, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, d, t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc)) ->
  Bl.Block(GrowTail0(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, d, t, rc, rxs), n, m, pc, kc):
  %gb.xs(fl, x, d, t, rc, rtop, rxs) : Bl.Block(_, n, m, pc, kc)
  hb

def tail.s01(+b: U32, +p: U32, +q: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb0: Bl.Block(GrowTail0(b, p, q, x, d, t, rc, rxs), n, m, pc, kc)) ->
  Bl.Block(GrowTail1(b, p, q, x, d, t, rc, rxs), n, m, pc.step(1n, pc), Kc1(x, pc, kc)):
  (_, (_, tail)) = hb0
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Const(65536, 0), U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail1(b, p, q, x, d, t, rc, rxs), n, m, U32.add(pc, 4), pc.step(1n, pc),
    U32.add(kc, Bl.Mode.consts(mx, my)), Kc1(x, pc, kc), {==}, {==}, tail)

def tail.s12(+b: U32, +p: U32, +q: U32, +x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb1: Bl.Block(GrowTail1(b, p, q, x, d, t, rc, rxs), n, m, pc.step(1n, pc), Kc1(x, pc, kc))) ->
  Bl.Block(GrowTail2(b, p, q, d, t, rc, rxs), n, m, pc.step(2n, pc),
    U32.add(Kc1(x, pc, kc), U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(Kc1(x, pc, kc), pc.step(1n, pc)), 0)))))):
  (_, (_, tail)) = hb1
  +pc1 = pc.step(1n, pc)
  +kc1 = Kc1(x, pc, kc)
  +at = U32.sub(kc1, pc1)
  +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
  +my = Cd.Ref.mode(x, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail2(b, p, q, d, t, rc, rxs), n, m, U32.add(pc1, 4), pc.step(2n, pc),
    U32.add(kc1, Bl.Mode.consts(mx, my)),
    U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc1), 0))))), {==}, {==}, tail)

def tail.s23(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc2: U32,
  hb2: Bl.Block(GrowTail2(b, p, q, d, t, rc, rxs), n, m, pc.step(2n, pc), kc2)) ->
  Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m, pc.step(3n, pc), U32.add(kc2, 2)):
  (_, (_, tail)) = hb2
  +pc2 = pc.step(2n, pc)
  +at = U32.sub(kc2, pc2)
  +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
  +my = Cd.Ref.mode(Cd.Const(65536, 0), U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail3(b, p, q, d, t, rc, rxs), n, m, U32.add(pc2, 4), pc.step(3n, pc),
    U32.add(kc2, Bl.Mode.consts(mx, my)), U32.add(kc2, 2), {==}, {==}, tail)

def tail.s34(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc3: U32,
  hb3: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m, pc.step(3n, pc), kc3)) ->
  Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m, pc.step(4n, pc), U32.add(kc3, 0)):
  (_, (_, tail)) = hb3
  +pc3 = pc.step(3n, pc)
  +at = U32.sub(kc3, pc3)
  +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
  +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail4(b, p, q, d, t, rc, rxs), n, m, U32.add(pc3, 4), pc.step(4n, pc),
    U32.add(kc3, Bl.Mode.consts(mx, my)), U32.add(kc3, 0), {==}, {==}, tail)

def tail.s45(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc4: U32,
  hb4: Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m, pc.step(4n, pc), kc4)) ->
  Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m, pc.step(5n, pc), U32.add(kc4, 0)):
  (_, (_, tail)) = hb4
  +pc4 = pc.step(4n, pc)
  +at = U32.sub(kc4, pc4)
  +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
  +my = Cd.Ref.mode(Cd.Ref.reg{q}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail5(b, p, q, d, t, rc, rxs), n, m, U32.add(pc4, 4), pc.step(5n, pc),
    U32.add(kc4, Bl.Mode.consts(mx, my)), U32.add(kc4, 0), {==}, {==}, tail)

def tail.s56(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc5: U32,
  hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m, pc.step(5n, pc), kc5)) ->
  Bl.Block(GrowTail6(p, q, d, t, rc, rxs), n, m, pc.step(6n, pc), U32.add(kc5, 2)):
  (_, (_, tail)) = hb5
  +pc5 = pc.step(5n, pc)
  +at = U32.sub(kc5, pc5)
  +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
  +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail6(p, q, d, t, rc, rxs), n, m, U32.add(pc5, 4), pc.step(6n, pc),
    U32.add(kc5, Bl.Mode.consts(mx, my)), U32.add(kc5, 2), {==}, {==}, tail)

# the same steps from any place pc
def tail.any34(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m, pc, kc)) ->
  Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  (_, (_, tail)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
  +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail4(b, p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(pc, 4),
    U32.add(kc, Bl.Mode.consts(mx, my)), U32.add(kc, 0), {==}, {==}, tail)

def tail.any45(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m, pc, kc)) ->
  Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(kc, 0)):
  (_, (_, tail)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
  +my = Cd.Ref.mode(Cd.Ref.reg{q}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail5(b, p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(pc, 4),
    U32.add(kc, Bl.Mode.consts(mx, my)), U32.add(kc, 0), {==}, {==}, tail)

def tail.any56(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m, pc, kc)) ->
  Bl.Block(GrowTail6(p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(kc, 2)):
  (_, (_, tail)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
  +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail6(p, q, d, t, rc, rxs), n, m, U32.add(pc, 4), U32.add(pc, 4),
    U32.add(kc, Bl.Mode.consts(mx, my)), U32.add(kc, 2), {==}, {==}, tail)

def tail.s67(+p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc6: U32,
  hb6: Bl.Block(GrowTail6(p, q, d, t, rc, rxs), n, m, pc.step(6n, pc), kc6)) ->
  Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m, pc.step(7n, pc), U32.add(kc6, 0)):
  (_, (_, tail)) = hb6
  +pc6 = pc.step(6n, pc)
  +at = U32.sub(kc6, pc6)
  +mx = Cd.Ref.mode(Cd.Ref.reg{2}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail7(p, q, d, t, rc, rxs), n, m, U32.add(pc6, 4), pc.step(7n, pc),
    U32.add(kc6, Bl.Mode.consts(mx, my)), U32.add(kc6, 0), {==}, {==}, tail)

def tail.s78(+p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc7: U32,
  hb7: Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m, pc.step(7n, pc), kc7)) ->
  Bl.Block(GrowTail8(p, d, t, rc, rxs), n, m, pc.step(8n, pc), U32.add(kc7, 0)):
  (_, (_, tail)) = hb7
  +pc7 = pc.step(7n, pc)
  +at = U32.sub(kc7, pc7)
  +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
  +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail8(p, d, t, rc, rxs), n, m, U32.add(pc7, 4), pc.step(8n, pc),
    U32.add(kc7, Bl.Mode.consts(mx, my)), U32.add(kc7, 0), {==}, {==}, tail)

def tail.s89(+p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc8: U32,
  hb8: Bl.Block(GrowTail8(p, d, t, rc, rxs), n, m, pc.step(8n, pc), kc8)) ->
  Bl.Block(GrowTail9(p, d, t, rc, rxs), n, m, pc.step(9n, pc), U32.add(kc8, 0)):
  (_, (_, tail)) = hb8
  +pc8 = pc.step(8n, pc)
  +at = U32.sub(kc8, pc8)
  +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail9(p, d, t, rc, rxs), n, m, U32.add(pc8, 4), pc.step(9n, pc),
    U32.add(kc8, Bl.Mode.consts(mx, my)), U32.add(kc8, 0), {==}, {==}, tail)

def tail.s910(+p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc9: U32,
  hb9: Bl.Block(GrowTail9(p, d, t, rc, rxs), n, m, pc.step(9n, pc), kc9)) ->
  Bl.Block(GrowTail10(d, rc, rxs), n, m, pc.step(10n, pc), U32.add(kc9, 0)):
  (_, (_, tail)) = hb9
  +pc9 = pc.step(9n, pc)
  +at = U32.sub(kc9, pc9)
  +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail10(d, rc, rxs), n, m, U32.add(pc9, 4), pc.step(10n, pc),
    U32.add(kc9, Bl.Mode.consts(mx, my)), U32.add(kc9, 0), {==}, {==}, tail)

def tail.s1011(+d: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc10: U32,
  hb10: Bl.Block(GrowTail10(d, rc, rxs), n, m, pc.step(10n, pc), kc10)) ->
  Bl.Block(GrowTail11(d, rxs), n, m, pc.step(11n, pc), U32.add(kc10, 0)):
  (_, (_, tail)) = hb10
  +pc10 = pc.step(10n, pc)
  +at = U32.sub(kc10, pc10)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  block.cast(GrowTail11(d, rxs), n, m, U32.add(pc10, 4), pc.step(11n, pc),
    U32.add(kc10, Bl.Mode.consts(mx, my)), U32.add(kc10, 0), {==}, {==}, tail)

def tail.s37(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc3: U32,
  hb3: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m, pc.step(3n, pc), kc3)) ->
  Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m, pc.step(7n, pc), U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)):
  hb4 = tail.s34(b, p, q, d, t, rc, rxs, n, m, pc, kc3, hb3)
  hb5 = tail.s45(b, p, q, d, t, rc, rxs, n, m, pc, U32.add(kc3, 0), hb4)
  hb6 = tail.s56(b, p, q, d, t, rc, rxs, n, m, pc, U32.add(U32.add(kc3, 0), 0), hb5)
  tail.s67(p, q, d, t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(kc3, 0), 0), 2), hb6)

def tail.s711(+p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc7: U32,
  hb7: Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m, pc.step(7n, pc), kc7)) ->
  Bl.Block(GrowTail11(d, rxs), n, m, pc.step(11n, pc), U32.add(U32.add(U32.add(U32.add(kc7, 0), 0), 0), 0)):
  hb8 = tail.s78(p, q, d, t, rc, rxs, n, m, pc, kc7, hb7)
  hb9 = tail.s89(p, d, t, rc, rxs, n, m, pc, U32.add(kc7, 0), hb8)
  hb10 = tail.s910(p, d, t, rc, rxs, n, m, pc, U32.add(U32.add(kc7, 0), 0), hb9)
  tail.s1011(d, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(kc7, 0), 0), 0), hb10)

def tail.s211(+b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc2: U32,
  hb2: Bl.Block(GrowTail2(b, p, q, d, t, rc, rxs), n, m, pc.step(2n, pc), kc2)) ->
  Bl.Block(GrowTail11(d, rxs), n, m, pc.step(11n, pc),
    U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)):
  hb3 = tail.s23(b, p, q, d, t, rc, rxs, n, m, pc, kc2, hb2)
  hb7 = tail.s37(b, p, q, d, t, rc, rxs, n, m, pc, U32.add(kc2, 2), hb3)
  tail.s711(p, q, d, t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), hb7)

# Instruction decoders for Instrs 0..11

def dec.ins0(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(GrowTail0(b, p, q, x, d, t, rc, rxs), n, m1, pc, kc),
  rx: RefVal(two, x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)) ->
  S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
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
      +hk_y = mode.words.tail(x, at, [Cd.Word32.k{65536}, Cd.Word32.k{0}], Re.Nums{ps, ls, ms}, m1, kc, hk)
      +hy = Bl.const.arg(two, Cd.Word32.k{65536}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, a2, U32.or(0, U32.or(ev, 0)), pc, fp, U32.add(kc, sx),
        Bl.u32.sub.cancel.off(pc, kc, sx), hk_y)
      +hx2 : O.Arg(px, two, De.Mode.a(mx), U32.or(0, U32.or(ev, 0)), pc, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : O.Arg(px, two, De.Mode.a(mx), _, pc, fp, m1, U32.from_nat(xv), 0); hxa)
      +hfe : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(ev, 0)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; hpe)
      +ins = De.instr(two, m1, pc, fp, Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(12n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, px, O.Mode.const{}, U32.from_nat(xv), 0, 65536, 0, hpm, {==}, hfe, hc, hx2, hy)
      %ee : S.Ins(two, m1, pc, fp, 1, _, 44, U32.from_nat(xv), 0, 65536, 0)
      %grow.far0(rc) : S.Ins(two, m1, pc, fp, 1, U32.or(0, U32.or(ev, 0)), _, U32.from_nat(xv), 0, 65536, 0)
      ins

def dec.ins1(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc1: U32, +kc1: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  hb1: Bl.Block(GrowTail1(b, p, q, x, d, t, rc, rxs), n, m1, pc1, kc1),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  rx: RefVal(two, x, xv, top, cs, bank, pc1, U32.add(U32.sub(kc1, pc1), 0), m1)) ->
  S.Ins(two, m1, pc1, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc1), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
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
      +hy2 : O.Arg(py, two, De.Mode.a(my), U32.or(0, U32.or(0, ev)), pc1, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : O.Arg(py, two, De.Mode.a(my), _, pc1, fp, m1, U32.from_nat(xv), 0); hya)
      +hfe : {N.fits(Nms.n20(), U32.to_nat(U32.or(0, U32.or(0, ev)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : {N.fits(Nms.n20(), U32.to_nat(_)) == True{} : Bool}; hye)
      +ins = De.instr(two, m1, pc1, fp, Ma.Op.add{}, mx, my, 0, Cd.Word32.k{U32.from_nat(t)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, py, U32.from_nat(pv), 0, U32.from_nat(xv), 0, {==}, hym, hfe, hc, hx, hy2)
      %ee : S.Ins(two, m1, pc1, fp, 7, _, U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0)
      ins

def dec.ins2(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc2: U32, +kc2: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb2: Bl.Block(GrowTail2(b, p, q, d, t, rc, rxs), n, m1, pc2, kc2),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  S.Ins(two, m1, pc2, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 36, lv, 0, 65536, 0):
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
      +ins = De.instr(two, m1, pc2, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(10n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.const{}, lv, 0, 65536, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far2(rc) : S.Ins(two, m1, pc2, U32.from_nat(fp), 1, 0, _, lv, 0, 65536, 0)
      ins

def dec.ins3.arrays(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb3: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Aa.step_Ins(two, m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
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
      +ins = Dea.decode_instr(two, m1, pc3, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, U32.from_nat(qv), 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far3(rc) : Aa.step_Ins(two, m1, pc3, U32.from_nat(fp), 1, 0, _, U32.from_nat(qv), 0, lv, 0)
      ins

def dec.ins3.pages(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb3: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Pa.step_Ins(two, m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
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
      +ins = Dep.decode_instr(two, m1, pc3, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, U32.from_nat(qv), 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far3(rc) : Pa.step_Ins(two, m1, pc3, U32.from_nat(fp), 1, 0, _, U32.from_nat(qv), 0, lv, 0)
      ins

def dec.ins3.q(+two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb3: Bl.Block(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  InsQ(two, fl, m1, pc3, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
  match fl hb3 hq hlt:
    case False{} hb30 hq0 hlt0:
      dec.ins3.pages(two, n, top, cs, bank, Gb.buf(False{}), Gb.p(False{}), Gb.q(False{}), Gb.qn(False{}), qv, d, t, rc, rxs, lv, m1, pc3, kc3, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb30, hq0, hlt0)
    case True{} hb30 hq0 hlt0:
      dec.ins3.arrays(two, n, top, cs, bank, Gb.buf(True{}), Gb.p(True{}), Gb.q(True{}), Gb.qn(True{}), qv, d, t, rc, rxs, lv, m1, pc3, kc3, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb30, hq0, hlt0)

def dec.ins4.arrays(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb4: Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0)) ->
  Aa.step_Ins(two, m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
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
      Dea.decode_instr(two, m1, pc4, U32.from_nat(fp), Ma.Op.sub{}, mx, my, 0, Cd.Word32.k{U32.from_nat(1n+t)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.reg{}, lv, 0, U32.from_nat(qv), 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins4.pages(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb4: Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0)) ->
  Pa.step_Ins(two, m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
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
      Dep.decode_instr(two, m1, pc4, U32.from_nat(fp), Ma.Op.sub{}, mx, my, 0, Cd.Word32.k{U32.from_nat(1n+t)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.reg{}, lv, 0, U32.from_nat(qv), 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins4.q(+two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb4: Bl.Block(GrowTail4(Gb.buf(fl), Gb.p(fl), Gb.q(fl), d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(qv), 0)) ->
  InsQ(two, fl, m1, pc4, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
  match fl hb4 hlt hq:
    case False{} hb40 hlt0 hq0:
      dec.ins4.pages(two, n, top, cs, bank, Gb.buf(False{}), Gb.p(False{}), Gb.q(False{}), Gb.qn(False{}), qv, d, t, rc, rxs, lv, m1, pc4, kc4, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb40, hlt0, hq0)
    case True{} hb40 hlt0 hq0:
      dec.ins4.arrays(two, n, top, cs, bank, Gb.buf(True{}), Gb.p(True{}), Gb.q(True{}), Gb.qn(True{}), qv, d, t, rc, rxs, lv, m1, pc4, kc4, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb40, hlt0, hq0)

def dec.ins5(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  S.Ins(two, m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : O.Arg(O.Mode.local{}, two, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(My.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      De.instr(two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins5.pages(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  Pa.step_Ins(two, m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : Pa.operand_Arg(two, O.Mode.local{}, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(Pg.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      Dep.decode_instr(two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins5.arrays(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  Aa.step_Ins(two, m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls, +ms} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : Aa.operand_Arg(two, O.Mode.local{}, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        ((%St.at.place(1n+t, fp) : My.Yes(Ar.Loads.in(two, _)); okt), (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1))
      Dea.decode_instr(two, m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins5.both(+two: U32, +n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  +hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need_u, 0)) ->
  K.P2(Pa.step_Ins(two, m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0), Aa.step_Ins(two, m1, pc5, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, b, 0, need_u, 0)):
  (dec.ins5.pages(two, n, top, cs, bank, b, p, q, d, t, rc, rxs, need_u, m1, pc5, kc5, Ms.pages.two(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), hb5, hlt1),
    dec.ins5.arrays(two, n, top, cs, bank, b, p, q, d, t, rc, rxs, need_u, m1, pc5, kc5, Ms.arrays.two(two, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), hb5, hlt1))

def dec.ins6(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +q2_u: U32, +m1: Mm.Buffers, +pc6: U32, +kc6: U32,
  hb6: Bl.Block(GrowTail6(p, q, d, t, rc, rxs), n, m1, pc6, kc6),
  r4: Ov.Reads(m1, 0, 4, q2_u), r5: Ov.Reads(m1, 0, 5, 0)) ->
  An.step_Ins(two, m1, pc6, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, q, q2_u, 0, De.Pack(58, 3, 1, 0), 2):
  match n hb6:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc6, pc6)
      +mx = Cd.Ref.mode(Cd.Ref.reg{2}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hy = Bl.any.arg(two, De.Pack(58, 3, 1, 0), 2, 0, q, m1, 0, pc6, fp, hc)
      Dec.decode_instr(two, m1, pc6, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{q}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.const{}, q2_u, 0, De.Pack(58, 3, 1, 0), 2, {==}, {==}, {==}, hc, ({==}, (r4, r5)), hy)

def dec.ins7.arrays(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +q_nat: Nat, +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(Ar.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Ar.Loads.in(two, St.At(q_nat))),
  hb7: Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(q_nat), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Aa.step_Ins(two, m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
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
      +ins = Dea.decode_instr(two, m1, pc7, U32.from_nat(fp), Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, q2_u, 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far7(rc) : Aa.step_Ins(two, m1, pc7, U32.from_nat(fp), 129, 0, _, q2_u, 0, lv, 0)
      ins

def dec.ins7.pages(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +q_nat: Nat, +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(Pg.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32}, +okq: My.Yes(Pg.Loads.in(two, St.At(q_nat))),
  hb7: Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(q_nat), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  Pa.step_Ins(two, m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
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
      +ins = Dep.decode_instr(two, m1, pc7, U32.from_nat(fp), Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.local{}, q2_u, 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far7(rc) : Pa.step_Ins(two, m1, pc7, U32.from_nat(fp), 129, 0, _, q2_u, 0, lv, 0)
      ins

def dec.ins7.q(+two: U32, fl: Bool, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb7: Bl.Block(GrowTail7(Gb.p(fl), Gb.q(fl), d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(Gb.qn(fl)), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  InsQ(two, fl, m1, pc7, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
  match fl hb7 hq hlt:
    case False{} hb70 hq0 hlt0:
      dec.ins7.pages(two, n, top, cs, bank, Gb.p(False{}), Gb.q(False{}), Gb.qn(False{}), q2_u, d, t, rc, rxs, lv, m1, pc7, kc7, Ms.pages.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb70, hq0, hlt0)
    case True{} hb70 hq0 hlt0:
      dec.ins7.arrays(two, n, top, cs, bank, Gb.p(True{}), Gb.q(True{}), Gb.qn(True{}), q2_u, d, t, rc, rxs, lv, m1, pc7, kc7, Ms.arrays.two(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), okt), {==}, {==}, hb70, hq0, hlt0)

def dec.ins8(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +p_nat: Nat, +pv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc8: U32, +kc8: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  hb8: Bl.Block(GrowTail8(p, d, t, rc, rxs), n, m1, pc8, kc8),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0)) ->
  S.Ins(two, m1, pc8, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(d), U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p):
  match n hb8:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc8, pc8)
      +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.reg{}, two, p, 0, pc8, fp, m1, U32.from_nat(pv), 0) =
        ((%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : My.Yes(My.Loads.in(two, _)); okp), (%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : O.Two(m1, 0, _, U32.from_nat(pv), 0); hp))
      +hy = Bl.any.arg(two, De.Pack(6, 3, 1, 0), p, 0, U32.from_nat(d), m1, 0, pc8, fp, hc)
      De.instr(two, m1, pc8, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.reg{}, O.Mode.const{}, U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p, {==}, {==}, {==}, hc, hx, hy)

def dec.ins9(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc9: U32, +kc9: U32,
  +okt: My.Yes(My.Loads.in(two, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))))),
  hb9: Bl.Block(GrowTail9(p, d, t, rc, rxs), n, m1, pc9, kc9),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0)) ->
  S.Ins(two, m1, pc9, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, p, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t)):
  match n hb9:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = Fr.Fp(Fr.Depth(cs), top, bank)
      +at = U32.sub(kc9, pc9)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, two, U32.from_nat(t), 0, pc9, U32.from_nat(fp), m1, lv, 0) =
        ((%St.at.place(t, fp) : My.Yes(My.Loads.in(two, _)); okt), (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt))
      +hy = Bl.any.arg(two, De.Pack(58, 0, 1, 0), U32.from_nat(t), 0, p, m1, 0, pc9, U32.from_nat(fp), hc)
      De.instr(two, m1, pc9, U32.from_nat(fp), Ma.Op.set{}, mx, my, 0, Cd.Word32.k{p}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.local{}, O.Mode.const{}, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t), {==}, {==}, {==}, hc, hx, hy)

def dec.ins10(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc10: U32, +kc10: U32,
  hb10: Bl.Block(GrowTail10(d, rc, rxs), n, m1, pc10, kc10)) ->
  S.Ins(two, m1, pc10, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 61, 0, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0):
  match n hb10:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc10, pc10)
      +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +w3 = U32.shln(U32.sub(inc.n(2n, rc), rc), 2n)
      +ha = Bl.any.arg(two, De.Pack(61, 1, 1, 0), 0, 0, w3, m1, 0, pc10, fp, hc)
      +ins = De.instr(two, m1, pc10, fp, Ma.Op.go{}, mx, my, 0, Cd.Word32.k{w3}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.const{}, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, {==}, {==}, {==}, hc, ha, ha)
      %grow.far10(rc) : S.Ins(two, m1, pc10, fp, 61, 0, _, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0)
      ins

def dec.ins11(+two: U32, n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc11: U32, +kc11: U32,
  hb11: Bl.Block(GrowTail11(d, rxs), n, m1, pc11, kc11)) ->
  S.Ins(two, m1, pc11, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(d), 4294967295, 4294967295, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11)):
  match n hb11:
    case Re.Nums{+ps, +ls, +ms} Tuple{+hc, Tuple{hk, _}}:
      +fp = U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank))
      +at = U32.sub(kc11, pc11)
      +mx = Cd.Ref.mode(Cd.None64(), at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 2))
      +hx = Bl.const.arg(two, Cd.Word32.k{4294967295}, Cd.Word32.k{4294967295}, Nil{}, Re.Nums{ps, ls, ms}, m1, at, 0, pc11, fp, kc11, Bl.u32.sub.cancel(pc11, kc11), hk)
      +hy = Bl.any.arg(two, De.Pack(6, 1, 1, 0), at, 0, U32.from_nat(d), m1, 0, pc11, fp, hc)
      De.instr(two, m1, pc11, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{},
        Re.Nums{ps, ls, ms}, O.Mode.const{}, O.Mode.const{}, 4294967295, 4294967295, De.Pack(6, 1, 1, 0), at, {==}, {==}, {==}, hc, hx, hy)

# 5c. Preserving HoldsQ (buffer size + q_reg) and executing shared Grow.put tails

def holdsQ.low(+z: U32, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +lw: Lo.Lows(ws, m, m2), +hge6: Li.Le(6n, q_nat), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  hQ: HoldsQ(z, b, q_nat, q, m)) -> HoldsQ(z, b, q_nat, q, m2):
  (hsz, hq) = hQ
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{z}, Lo.size(ws, m, m2, b, lw), hsz),
   holds.low.ctl(ws, m, m2, q_nat, U32.from_nat(q), 0, lw, hge6, hfq, hq))

def holdsQ.put(+z: U32, +m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hp: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hfk: {N.fits(Nms.n31(), k) == True{} : Bool}, +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hne: {Nat.is_eq(q_nat, k) == False{} : Bool},
  hQ: HoldsQ(z, b, q_nat, q, m)) -> HoldsQ(z, b, q_nat, q, m2):
  (hsz, hq) = hQ
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{z}, W.puts.size(m, 0, St.At(k), l0, h0, m2, b, hp), hsz),
   holds.put.ctl.other(m, k, l0, h0, m2, q_nat, U32.from_nat(q), 0, hp, hfk, hfq, hne, hq))

def add.q.holds(+z: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +slot: Nat, +sum: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit: {N.fits(Nms.n31(), slot) == True{} : Bool}, +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hne: {Nat.is_eq(q_nat, slot) == False{} : Bool},
  hQ1: HoldsQ(z, b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(slot), sum, 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(slot), sum, 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)):
  ((W.puts.there(m1, 0, St.At(slot), sum, 0, m2, St.at.ne.next(slot, hfit), hp),
    holdsQ.put(z, m1, slot, sum, 0, m2, b, q_nat, q, hp, hfit, hfq, hne, hQ1)),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, slot, sum, 0, m2, hp)))

def step.add.scratch.q(+z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +e0: U32, +x1: U32, +y1: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, e0, U32.from_nat(t), x1, 0, y1, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.add(x1, y1), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(t, fp)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hne = ne.below64(q_nat, t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      +hQ1 = holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.val.scratch.put(7, n, top, two, s, vs, cs, bank, t, e0, x1, 0, y1, 0, U32.add(x1, y1), 0, m1, pc, acc, (hgs, (ht_lo, (ht_hi, hsp))), hi1,
        fins(m1)(ws1)(lw)(hi1), V.add(x1, 0, y1, 0, m1), ({==}, {==}), Fr.room.can(m1, top, slot, U32.add(x1, y1), 0, hr1, hlt_end),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(add.q.holds(z, m, m1, slot, U32.add(x1, y1), m2, b, q_nat, q, hfit, hfq, hne, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def sub.q.holds(+z: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +st: Nat, +st1: Nat, +lv: U32, +diff: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit_t: {N.fits(Nms.n31(), st) == True{} : Bool}, +hfit_t1: {N.fits(Nms.n31(), st1) == True{} : Bool}, +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hne_st: {Nat.is_eq(st, st1) == False{} : Bool}, +hne_q: {Nat.is_eq(q_nat, st1) == False{} : Bool},
  hlt1: W.Holds(m1, 0, St.At(st), lv, 0), hQ1: HoldsQ(z, b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(st1), diff, 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), diff, 0), HoldsQ(z, b, q_nat, q, m2))), SameSizes(m, m2)):
  ((holds.put.ctl.other(m1, st1, diff, 0, m2, st, lv, 0, hp, hfit_t1, hfit_t, hne_st, hlt1),
    (W.puts.there(m1, 0, St.At(st1), diff, 0, m2, St.at.ne.next(st1, hfit_t1), hp),
     holdsQ.put(z, m1, st1, diff, 0, m2, b, q_nat, q, hp, hfit_t1, hfq, hne_q, hQ1))),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, st1, diff, 0, m2, hp)))

def step.sub.scratch.q(+fl: Bool, +z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +lv: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hgs: St.Regs(St.State.regs(s)),
  +ht_lo: Li.Le(Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hQ: HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) ->
    W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0) ->
    InsQ(two, fl, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q), 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
            K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q)), 0),
              HoldsQ(z, b, q_nat, q, m2))), SameSizes(m, m2))):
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
  +hne_q = ne.below64(q_nat, 1n+t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn.q(fl, n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), io, most, dry,
    hgs, hvs, hsp, htop, hi5, hat,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), HoldsQ(z, b, q_nat, q, m2))), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hlt_end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_end_t)
      +hfit_t1 = Fr.room.fits(m1, top, st1, hr1, hlt_end_t1)
      +hlt1 = holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      +hq1 = K.p2.snd({W.Size(m1, b) == Some{z} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0), hQ1)
      step.sub.put(fl, n, top, two, s, vs, cs, bank, 1n+t, lv, U32.from_nat(q), m1, pc, acc, (hgs, (ht1_lo, (ht_hi, hsp))), hi1,
        fins(m1)(ws1)(lw)(hlt1)(hq1), Fr.room.can(m1, top, st1, U32.sub(lv, U32.from_nat(q)), 0, hr1, hlt_end_t1),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), HoldsQ(z, b, q_nat, q, m2))), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(sub.q.holds(z, m, m1, st, st1, lv, U32.sub(lv, U32.from_nat(q)), m2, b, q_nat, q, hfit_t, hfit_t1, hfq, hne_st, hne_q, hlt1, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def move.q.holds(+z: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +sd: Nat, +st: Nat, +pv: Nat, +lv: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit_d: {N.fits(Nms.n31(), sd) == True{} : Bool}, +hfit_t: {N.fits(Nms.n31(), st) == True{} : Bool}, +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hne_dt: {Nat.is_eq(st, sd) == False{} : Bool}, +hne_q: {Nat.is_eq(q_nat, sd) == False{} : Bool},
  hlt1: W.Holds(m1, 0, St.At(st), lv, 0), hQ1: HoldsQ(z, b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(sd), U32.from_nat(pv), 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)):
  ((holds.put.ctl.other(m1, sd, U32.from_nat(pv), 0, m2, st, lv, 0, hp, hfit_d, hfit_t, hne_dt, hlt1),
    holdsQ.put(z, m1, sd, U32.from_nat(pv), 0, m2, b, q_nat, q, hp, hfit_d, hfq, hne_q, hQ1)),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, sd, U32.from_nat(pv), 0, m2, hp)))

def step.move.snoc.num.q(+z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +pv: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hgs: St.Regs(St.State.regs(s)),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hpv: {N.fits(Nms.n32(), pv) == True{} : Bool},
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  hQ: HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) ->
    S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 6, 0, U32.from_nat(Nv.Wds.length(vs)), U32.from_nat(pv), 0, y1, y2)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))):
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
  +hne_q = ne.below64(q_nat, Nv.Wds.length(vs), fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, io, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_d = {(%K.add.comm(fp, Nv.Wds.length(vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, Nv.Wds.length(vs), hsp, hvs)) : Li.Le(1n+sd, Fr.Frame.end(top))}
      +hlt_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hfit_d = Fr.room.fits(m1, top, sd, hr1, hlt_d)
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_t)
      +hlt1 = holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.move.snoc.put(n, top, two, s, vs, cs, bank, Nt.Wd.num{pv}, U32.from_nat(pv), 0, y1, y2, m1, pc, acc, (hgs, (hvs, hsp)), hfit_d,
        num.is(n, pv, hpv), hi1, fins(m1)(ws1)(lw)(hi1), Fr.room.can(m1, top, sd, U32.from_nat(pv), 0, hr1, hlt_d),
        StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, io, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(move.q.holds(z, m, m1, sd, st, pv, lv, m2, b, q_nat, q, hfit_d, hfit_t, hfq, hne_dt, hne_q, hlt1, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

# Tail `no`: Instr 11 (pc11 -> pc11 + 4) writes None64 to d = len(vs)
def exec.no(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc11: U32, +kc11: U32, +acc: U32,
  +io: Sp.Streams, +most: U32,
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb11: Bl.Block(GrowTail11(Nv.Wds.length(vs), rxs), n, m, pc11, kc11),
  hat: Sp.InFrame(c, m, pc11, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc11, 4), acc, io, most, m2 => SameSizes(m, m2)):
  step.move.snoc.none(n, top, two, s, vs, cs, bank, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11), c, m, pc11, acc, io, most,
    bounds, hi5, hat, +m1 => +ws1 => lw =>
      dec.ins11(two, n, top, cs, bank, Nv.Wds.length(vs), rxs, m1, pc11, kc11,
        Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, pc11, kc11, Bl.same3.low(ws1, m, m1, lw), hb11)))

def counts.p(+w: Bool, +m: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat, hc: St.Counts(w, m, b, i, pg)) ->
  W.Holds(m, 0, St.At(i), St.Shown(w, pg), 0):
  (_, (_, (_, (_, (hp, _))))) = hc
  hp

def gb.inv.holds_p(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +hw: {Re.Nums.has_host(n) == True{} : Bool},
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  W.Holds(m, 0, St.At(Gb.pn(fl)), U32.from_nat(Gb.pg(fl, ws, pg)), 0):
  counts.p(True{}, m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg),
    St.counts.mine(Re.Nums.has_host(n), hw, m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), gb.inv.counts(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)))

def snoc.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nv.Wds.length(Nt.Wds.snoc(ws, w)) == 1n+Nv.Wds.length(ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(Nt.Wds.snoc(rest, w)), 1n+Nv.Wds.length(rest), snoc.len(rest, w))

# Tail `yes` for cell memory (fl=False) and flat arrays (fl=True): Instrs 8, 9, 10 (pc8 -> pc8 + 16)
def exec.yes.gen(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p2: Nat, +q: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc8: U32, +kc8: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hle_pq: Li.Le(p2, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hp_fit: {N.fits(Nms.n32(), Gb.pg(fl, ws, pg)) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(p2), 0),
  hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb8: Bl.Block(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, pc8, kc8),
  hat: Sp.InFrame(c, m, pc8, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(6n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, p2), Nt.Wds.snoc(vs, Nt.Wd.num{Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(U32.add(U32.add(pc8, 4), 4), 8), acc, io, most, m2 => SameSizes(m, m2)):
  (_, (_, +hb9)) = hb8
  (_, (_, +hb10)) = hb9
  +pv = Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +vs2 = Nt.Wds.snoc(vs, Nt.Wd.num{pv})
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 0)
  +pc10 = U32.add(pc9, 4)
  +kc10 = U32.add(kc9, 0)
  +hvs2 : Li.Le(Nv.Wds.length(vs2), top) =
    (%Equal.sym(Nat, Nv.Wds.length(Nt.Wds.snoc(vs, Nt.Wd.num{pv})), 1n+Nv.Wds.length(vs), snoc.len(vs, Nt.Wd.num{pv})) : Li.Le(_, top);
     Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}))
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +s1 : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +s2 : Nt.State = Gb.st(fl, ws, gs, pg, cap, ok, p2)
  +st8 = step.move.snoc.num.q(U32.mul(U32.from_nat(q), 16384), n, top, two, s1, vs, cs, bank, Gb.buf(fl), Gb.qn(fl), q, pv, t, U32.from_nat(p2), De.Pack(6, 3, 1, 0), Gb.p(fl), c, m, pc8, acc, io, most,
    gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hgs, hdt, ht_hi, hsp, hp_fit, hlt, hQ, hi5, hat,
    +m1 => +ws1 => lw => hi1 =>
      dec.ins8(two, n, top, cs, bank, Gb.p(fl), Gb.pn(fl), pv, Nv.Wds.length(vs), t, rc, rxs, m1, pc8, kc8, gb.p.ep(fl), gb.p.may(two, fl),
        Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc8, kc8, Bl.same3.low(ws1, m, m1, lw), hb8),
        gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1)))
  step.trans(2n, 4n, n, top, two, s1, vs2, s2, vs2, cs, bank, c, m, pc9, acc, U32.add(pc10, 8), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1)),
    m3 => SameSizes(m, m3), st8,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all)
      +hss1 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all)
      +hlt1 = K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1)
      +hQ1 = K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(p2), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1)
      +hb9_1 = Bl.block.same3(GrowTail9(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc9, kc9, s3_1, hb9)
      +hb10_1 = Bl.block.same3(GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m, m1, pc10, kc10, s3_1, hb10)
      +st9 = step.set.p.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs2, cs, bank, p2, q, De.Pack(58, 0, 1, 0), U32.from_nat(t), c1, m1, hw, pc9, acc, io, most,
        hex, (hgs, (hvs2, hsp)), htop, hle_pq, (hlt_q, hQ1), hi1, hat1,
        +m2 => +ws2 => +lw2 =>
          +hr1 = inv5.room(n, top, two, s1, vs2, cs, bank, m1, hi1)
          +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
          dec.ins9(two, n, top, cs, bank, Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(p2), m2, pc9, kc9, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s1, vs2, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s1, vs2, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
            Bl.block.same3(GrowTail9(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc9, kc9, Bl.same3.low(ws2, m1, m2, lw2), hb9_1),
            holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(p2), 0, lw2, hge6_t, hfit_t, hlt1)))
      step.trans(2n, 2n, n, top, two, s2, vs2, s2, vs2, cs, bank, c1, m1, pc10, acc, U32.add(pc10, 8), acc, Sp.grants(io), io, most,
        m2 => SameSizes(m1, m2), m3 => SameSizes(m, m3), st9,
        +c2 => +m2 => +s3_2 => _ => hi2 => hss2 => hat2 =>
          +hss02 = same_sizes.trans(m, m1, m2, hss1, hss2)
          +hb10_2 = Bl.block.same3(GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m1, m2, pc10, kc10, s3_2, hb10_1)
          step.mapP(2n, n, top, two, s2, vs2, cs, bank, c2, m2, U32.add(pc10, 8), acc, io, most,
            m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss3 => same_sizes.trans(m, m2, m3, hss02, hss3),
            step.go(n, top, two, s2, vs2, cs, bank, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, c2, m2, pc10, acc, io, most,
              (hgs, (hvs2, hsp)), htop, hi2, hat2,
              +m3 => +ws3 => lw3 =>
                dec.ins10(two, n, top, cs, bank, Nv.Wds.length(vs), rc, rxs, m3, pc10, kc10,
                  Bl.block.same3(GrowTail10(Nv.Wds.length(vs), rc, rxs), n, m2, m3, pc10, kc10, Bl.same3.low(ws3, m2, m3, lw3), hb10_2))))))

def dec.ins0.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc: U32,
  +hb0_1: Bl.Block(GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m1, pc, kc),
  hi1: Sp.Inv5(n, top, two, s, vs, cs, bank, m1),
  hsa: SameAt(m, m1, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
  (_, (hk0_1, _)) = hb0_1
  dec.ins0(two, n, top, cs, bank, b, p, q_r, x, xv, Nv.Wds.length(vs), t, rc, rxs, m1, pc, kc, hb0_1,
    hx0(m1)(hk0_1)(hi1)(hsa))

def dec.ins1.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hb1_2: Bl.Block(GrowTail1(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m2, pc.step(1n, pc), Kc1(x, pc, kc)),
  +hi2: Sp.Inv5(n, top, two, s, vs, cs, bank, m2),
  hsa: SameAt(m, m2, Nat.add(Nv.Wds.length(vs), Fr.Fp(Fr.Depth(cs), top, bank))),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  S.Ins(two, m2, pc.step(1n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(Kc1(x, pc, kc), pc.step(1n, pc)), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
  (_, (hk1_2, _)) = hb1_2
  dec.ins1(two, n, top, cs, bank, b, p, q_r, p_nat, pv, x, xv, Nv.Wds.length(vs), t, rc, rxs, m2, pc.step(1n, pc), Kc1(x, pc, kc), ep, okp, hb1_2, fhp(m2)(hi2),
    hx1(m2)(hk1_2)(hi2)(hsa))

# Shared prefix for Instrs 0 & 1 (xv < 65536): computes local t = pv + xv while keeping HoldsQ
def exec.p01(+z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: HoldsQ(z, b, q_nat, q, m),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, s, vs, cs, bank, c, m, pc.step(2n, pc), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = Nv.Wds.length(vs)
  +hb1 = tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +slot_d = Nat.add(d, fp)
  +hd_top = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +hvs = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfx : {N.fits(Nms.n32(), xv) == True{} : Bool} = N.fits.more(Nms.n16(), Nms.n16(), xv, Wr.lt.fits.of(Nms.n16(), xv, K.lt.le(xv, Q.times2(Nms.n16(), 1n), hx_lt)))
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, Nms.n65536()), True{}, u32.lt.p65536(xv, hfx), hx_lt)
  +epc1 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == pc.step(1n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), True{}, elt)
  +at0 = U32.sub(kc, pc)
  +mx0 = Cd.Ref.mode(x, at0)
  +kc1 = Kc1(x, pc, kc)
  +st0 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), pc.step(1n, pc), acc, io, most,
    m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1))), epc1,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, io, most,
      (hgs, (hvs, hsp)), htop, m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1))), (same_at.refl(m, slot_d), (hQ, same_sizes.refl(m))),
      +m1 => +ws1 => +lw => hq0 =>
        (same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d),
         (holdsQ.low(z, ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, K.p2.fst(HoldsQ(z, b, q_nat, q, m), SameSizes(m, m), K.p2.snd(SameAt(m, m, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m), SameSizes(m, m)), hq0))),
          same_sizes.low(ws1, m, m1, lw))),
      hi5, hat, De.Mode.e(mx0),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Bl.block.same3(GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Bl.same3.low(ws1, m, m1, lw), hb0), hi1, same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(2n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc.step(1n, pc), acc, pc.step(2n, pc), acc, Sp.grants(io), io, most,
    m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1))),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
    st0,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hsa1 = K.p2.fst(SameAt(m, m1, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1)), hp1_all)
      +hp1 = K.p2.snd(SameAt(m, m1, slot_d), K.P2(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1)), hp1_all)
      +hQ1 = K.p2.fst(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1), hp1)
      +hss1 = K.p2.snd(HoldsQ(z, b, q_nat, q, m1), SameSizes(m, m1), hp1)
      +pc1 = pc.step(1n, pc)
      +hb1_1 = Bl.block.same3(GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc1, kc1, s3_1, hb1)
      +at1 = U32.add(U32.sub(kc1, pc1), 0)
      step.mapP(2n, n, top, two, s, vs, cs, bank, c1, m1, pc.step(2n, pc), acc, io, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m1, m2)),
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
        +m2 => +hp =>
          ((%u32.add.nat(pv, xv) : K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), _, 0), HoldsQ(z, b, q_nat, q, m2));
            K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m1, m2), hp)),
           same_sizes.trans(m, m1, m2, hss1,
             K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m1, m2), hp))),
        step.add.scratch.q(z, n, top, two, s, vs, cs, bank, b, q_nat, q, t, De.Mode.e(Cd.Ref.mode(x, at1)), U32.from_nat(pv), U32.from_nat(xv), c1, m1, pc1, acc, io, most,
          hge6_q, hq64, hfq, (hgs, (ht_lo, (ht_hi, hsp))), hQ1, hi1, hat1,
          +m2 => +ws2 => +lw2 => hi2 =>
            dec.ins1.x(n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, pv, x, xv, t, rc, rxs, m, m2, pc, kc, ep, okp,
              Bl.block.same3(GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw2), hb1_1), hi2,
              same_at.trans(m, m1, m2, slot_d, hsa1, same_at.low(ws2, m1, m2, slot_d, lw2, hge6_d, hfit_d)), fhp, hx1))))

# Shared prefix for Instrs 0, 1, 2 (xv < 65536 and pv + xv < 65536): lands at pc3 with local t = pv + xv and HoldsQ
def exec.p012(+z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32}, +okp: My.Yes(My.Loads.in(two, St.At(p_nat))),
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, Nms.n64()), +hfq: {N.fits(Nms.n31(), q_nat) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == True{} : Bool},
  +bounds: Sp.ScratchBounds(St.State.regs(s), vs, cs, t, top),
  hQ: HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(6n, n, top, two, s, vs, cs, bank, c, m, pc.step(3n, pc), acc, io, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2))):
  (+hgs, (+ht_lo, (+ht_hi, +hsp))) = bounds
  +hb1 = tail.s01(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +hx_lt : {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(xv, Nms.n65536(), Li.le([pv, xv, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (K.lt.le(sum, Nms.n65536(), hsum_lt), Unit{}), {==}))
  +hfsum : {N.fits(Nms.n32(), sum) == True{} : Bool} = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, Nms.n65536()), True{}, u32.lt.p65536(sum, hfsum), hsum_lt)
  +pc2 = pc.step(2n, pc)
  +epc3 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == pc.step(3n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), True{}, elt2)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +st01 = exec.p01(z, n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
    ep, okp, hge6_q, hq64, hfq, hx_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(4n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc2, acc, pc.step(3n, pc), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1)),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
    st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hb2_1 = Bl.block.same3(GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), pc.step(3n, pc), acc, io, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)), epc3,
        step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, io, most,
          (hgs, (hvs, hsp)), htop,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m2)), SameSizes(m, m2)),
          hp1_all,
          +m2 => +ws2 => +lw2 => +hp0_all =>
            +hp0 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1), hp0_all)
            +hss0 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1), hp0_all)
            ((holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
              K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1), hp0)),
             holdsQ.low(z, ws2, m1, m2, b, q_nat, q, lw2, hge6_q, hfq,
              K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1), hp0))),
             same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2))),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(two, n, top, cs, bank, b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
              Bl.block.same3(GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc2, kc2, Bl.same3.low(ws2, m1, m2, lw2), hb2_1),
              holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1), hp1))))))

# Host path Instrs 3, 4, 5, 6 (q < sum < 65536): asks host for need = sum - q, updates q -> q2, lands at pc7 (<= 9 steps)
# What the step to the host has to do, for a program with a host and for a lane among others: the count that the code finds goes from q to q2, and the buffer from z words to z2
def HostStep(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32) -> Type:
  @+c: Md.Cfg -> @+m: Mm.Buffers -> @+pc: U32 ->
    @+hsz: {W.Size(m, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>} ->
    @hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0) ->
    @+hq: W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0) ->
    @+hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m) ->
    @hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io) ->
    @fins_h: (@+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, q)), 0)) ->
    @fins_q: (@+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(q2), 0, De.Pack(58, 3, 1, 0), 2)) ->
    StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
      m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)),
              {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}))

def exec.host.gen(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, sum) == True{} : Bool}, +hsum_lt: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool},
  +hgs: St.Regs(gs),
  +ht_lo: Li.Le(Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0),
  +hQ: HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb3: Bl.Block(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, pc3, kc3),
  host: HostStep(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, z, z2, t, acc, io, most),
  hat: Sp.InFrame(c, m, pc3, Fr.Depth(cs), top, bank, two, acc, io)) ->
  StepP(9n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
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
  +hb4 = tail.any34(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc3, kc3, hb3)
  +hb5 = tail.any45(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc4, kc4, hb4)
  +hb6 = tail.any56(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc5, kc5, hb5)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6_t1 = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq32 = N.fits.more(Nms.n16(), Nms.n16(), q, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q)))
  +hfsum32 = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), True{}, u32.lt.nat(q, sum, hfq32, hfsum32), hlt_qsum)
  +epc4 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc4 : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), True{}, elt3)
  +hle_qsum : Li.Le(q, sum) = Li.le([q, sum], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, sum, hlt_qsum), Unit{}), {==})
  +need = Nat.sub(sum, q)
  +esub : {U32.sub(U32.from_nat(sum), U32.from_nat(q)) == U32.from_nat(need) : U32} = u32.sub.nat(sum, q, hle_qsum)
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_t0 = Fr.room.fits(m, top, Nat.add(t, fp), hr0, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
  +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc4, acc, io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), epc4,
    step.lt.q(fl, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c, m, pc3, acc, io, most, dry,
      (hgs, (hvs, hsp)), htop,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
      ((hlt, hQ), {==}),
      +m1 => +ws1 => +lw1 => +hp0_all =>
        +hp0 = K.p2.fst(K.P2(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m)), {W.Size(m, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
        ((holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0,
          K.p2.fst(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m), hp0)),
         holdsQ.low(z, ws1, m, m1, Gb.buf(fl), Gb.qn(fl), q, lw1, gb.q.ge6(fl), gb.q.fits(fl),
          K.p2.snd(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m), hp0))),
         Lo.size(ws1, m, m1, Gb.obuf(fl), lw1)),
      hi5, hat, 0,
      +m1 => +ws1 => +lw1 => _ =>
        dec.ins3.q(two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m1, pc3, kc3, Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hr0, hsp, ht_hi0),
          Bl.block.same3(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc3, kc3, Bl.same3.low(ws1, m, m1, lw1), hb3),
          K.p2.snd({W.Size(m1, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
            holdsQ.low(z, ws1, m, m1, Gb.buf(fl), Gb.qn(fl), q, lw1, gb.q.ge6(fl), gb.q.fits(fl), hQ)),
          holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0, hlt))))
  step.trans(2n, 7n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc4, acc, pc7, acc, Sp.grants(io), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
    st3,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp1_all)
      +eszo_01 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), {W.Size(m1, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp1_all)
      +hlt1 = K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1), hp1)
      +hQ1 = K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1), hp1)
      +hb4_1 = Bl.block.same3(GrowTail4(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc4, kc4, s3_1, hb4)
      +hb5_1 = Bl.block.same3(GrowTail5(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc5, kc5, s3_1, hb5)
      +hb6_1 = Bl.block.same3(GrowTail6(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc6, kc6, s3_1, hb6)
      +st4 = step.sub.scratch.q(fl, z, n, top, two, s, vs, cs, bank, Gb.buf(fl), Gb.qn(fl), q, t, U32.from_nat(sum), c1, m1, pc4, acc, io, most, dry,
        gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hgs, ht_lo, ht_hi, hsp, hlt1, hQ1, hi1, hat1,
        +m2 => +ws2 => lw2 => hlt2 => hq2 =>
          dec.ins4.q(two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc4, kc4, Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hr0, hsp, ht_hi0),
            Bl.block.same3(GrowTail4(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc4, kc4, Bl.same3.low(ws2, m1, m2, lw2), hb4_1), hlt2, hq2))
      step.trans(2n, 5n, n, top, two, s, vs, s, vs, cs, bank, c1, m1, pc5, acc, pc7, acc, Sp.grants(io), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2))), SameSizes(m1, m2)),
        m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
        st4,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2))), SameSizes(m1, m2), hp2_all)
          +hss12 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2))), SameSizes(m1, m2), hp2_all)
          +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Gb.obuf(fl)), W.Size(m1, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), gb.same_sizes.ob(fl, m1, m2, hss12), eszo_01)
          +hlt2 = K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2)), hp2)
          +hp2b = K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2)), hp2)
          +hneed2 : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.from_nat(need), 0) =
            (%esub : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), _, 0);
             K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2), hp2b))
          +hsz2 = K.p2.fst({W.Size(m2, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
            K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2), hp2b))
          +hb5_2 = Bl.block.same3(GrowTail5(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc5, kc5, s3_2, hb5_1)
          +hb6_2 = Bl.block.same3(GrowTail6(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc6, kc6, s3_2, hb6_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t1 = Fr.room.fits(m2, top, Nat.add(1n+t, fp), hr2, (%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)))
          step.mapP(5n, n, top, two, s, vs, cs, bank, c2, m2, pc7, acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m2, Gb.obuf(fl)) : Maybe<&2, U32>}),
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m3 => +hp3 =>
              (K.p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m2, Gb.obuf(fl)) : Maybe<&2, U32>}, hp3),
               Equal.trans(Maybe<&2, U32>, W.Size(m3, Gb.obuf(fl)), W.Size(m2, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)),
                 K.p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m2, Gb.obuf(fl)) : Maybe<&2, U32>}, hp3), eszo_02)),
            host(c2)(m2)(pc5)(hsz2)(hlt2)(K.p2.snd({W.Size(m2, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
                K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m2), hp2b)))(hi2)(hat2)(
              +m3 => +ws3 => +lw3 =>
                dec.ins5(two, n, top, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(need), m3, pc5, kc5, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, 1n+t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi),
                  Bl.block.same3(GrowTail5(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc5, kc5, Bl.same3.low(ws3, m2, m3, lw3), hb5_2),
                  holds.low.ctl(ws3, m2, m3, Nat.add(1n+t, fp), U32.from_nat(need), 0, lw3, hge6_t1, hfit_t1, hneed2)))(
              +m3 => s3_3 => r4 => r5 =>
                dec.ins6(two, n, top, cs, bank, Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(q2), m3, pc6, kc6,
                  Bl.block.same3(GrowTail6(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc6, kc6, s3_3, hb6_2), r4, r5)))))


# LEMMA: the host of a program that has one
def host.own(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most), +hm: {Md.Has.host(most) == True{} : Bool},
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(Sp.grants(io)), U32.from_nat(q), U32.from_nat(Nat.sub(sum, q)), Md.Cap(most)) : U32},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) ->
  HostStep(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), t, acc, io, most):
  +c => +m => +pc => +hsz => hlt => _ => +hi5 => hat => fh => fq =>
    step.host.grow.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, Nat.sub(sum, q), q2, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, hm,
      hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hsz, gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hw, hi5),
      hw, hgs, hvs, ht_hi, hsp, hlt, hi5, hat, fh, fq)


# A lane without a host
# ---------------------

def LaneServed(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, -io: Sp.Streams, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    K.P2(L.Le(k, 3n), K.P2(Lo.Lows(ws, m, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, 0), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(Sure.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)))))))>>>

def lane.served.of(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers, +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5), w4: {Me.Write(m5, 0, 4, 0) == Some{m6} : Maybe<&2, Mm.Buffers>},
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, 0), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.Begun(Sure.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io))))))>>) ->
  LaneServed(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+m_fin, (+ws2, (l2, h))) = hnext
  (k, (m_fin, (List.append(&2, Lo.Low, ws, Con{Lo.Low{4, 0}, ws2}), (hk, (Lo.join(ws, Con{Lo.Low{4, 0}, ws2}, m, m5, m_fin, l, (m6, ({==}, (w4, l2)))), h)))))

def gives.none(p: Bool, g: Bool, h: {(p || g) == False{} : Bool}) -> {g == False{} : Bool}:
  match p g h:
    case True{} g0 h0:
      K.ft({g0 == False{} : Bool}, h0)
    case False{} _ h0:
      h0

def stale.none(+b: U32, +c: Md.Cfg, +most: U32, h: {Md.Has.host(most) == False{} : Bool}) -> {Sure.Stale(Md.Gives(most), b, c) == c : Md.Cfg}:
  %Equal.sym(Bool, Md.Gives(most), False{}, gives.none(Md.Plain(most), Md.Gives(most), h)) : {Sure.Stale(_, b, c) == c : Md.Cfg}
  {==}

# LEMMA: the answer to the request is 0 at once, and no buffer grows
def lane.served(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +b: U32, +n: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, nz: Ov.Yes(U32.is_ne(fp, 0)), hs: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 4, b, n, io, most)) ->
  LaneServed(c, m, pc, fp, alt, sp, two, acc, io, most):
  (+k, (+m5, (+ws, (+ts, ((hk, _), (ec0, (+l, (+g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +ec = {(%stale.none(b, Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most), most, hm) : {Sure.Steps(k, c, most) == _ : Md.Cfg}; ec0) : {Sure.Steps(k, c, most) == Md.Serve(4, m5, b, n, Sp.Rest(ts, io), most) : Md.Cfg}}
  +m6 = Sv.Spirv.with_control(m5, 4, 0)
  +w4 = Lo.wrote(m5, 4, 0, g5, {==})
  +g6 = Lo.big.move(m5, m6, g5, W.size(m5, 0, 4, 0, m6, 0, w4))
  +ec2 : {Sure.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Sure.Steps(k, c, most), Md.Pages(m5, b, n, Sp.Rest(ts, io), most),
      Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}),
        Md.Granted(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most), Some{m6}, Md.granted.none(m5, b, n, Sv.Spirv.answer(Sp.grants(io)), most, hm)))
  lane.served.of(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, io, most, hk, l, w4,
    Hs.next.at4(Sure.Steps(k, c, most), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io), U32.add(pc, 4), fp, alt, sp, two, acc, 0, ec2, g6, nz,
      Ov.stays(m5, 4, 0, m6, 1, 0, w4, {==}, one5), W.there(m5, 0, 4, 0, m6, w4), Ov.stays(m5, 4, 0, m6, 5, 0, w4, {==}, r5_5),
      Equal.trans(Maybe<&2, U32>, Me.Read(m6, 3, 4), Me.Read(m5, 3, 4), Some{two}, W.other(m5, 0, 4, 0, m6, 3, 4, w4, {==}), r4_5), Hs.kept.stay4(m5, 0, m6, U32.add(pc, 4), fp, alt, sp, acc, w4, hkept)))

def ready.lane(+w: Bool, +hw: {w == False{} : Bool}, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, c: St.Counts(w, m, b, i, p)) -> Ready(w, m, b, i, p, 0n):
  (+q, (le, (lt, (sz, (hp, _))))) = c
  (q, (le, (lt, (sz, (hp, (%Equal.sym(Bool, w, False{}, hw) : {0 == St.Shown(_, q) : U32}; {==}))))))

def host.lane.of(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +z: U32, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hsz: {W.Size(m, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, hr: Ready(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), 0n),
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +mid: Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(0n)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(0n), 0, y1, y2),
  gc: LaneServed(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, io, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), 0n, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  (+k1, (+m_fin, (+ws1, (+hk1, (+l1, (calm_f, (r4c_f, (r5_f, hat_f)))))))) = gc
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hroom = gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid)
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +mid_f = gb.mid.low(fl, n, top, ws, gs, pg, vs, cs, bank, ws1, m, m_fin, l1, (hgs, (hvs, hsp)), mid)
  step.host.grow.gen.woke(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 0n, z, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, io, most,
    hk1, Bl.same3.low(ws1, m, m_fin, l1), Bf.same2.low(ws1, m, m_fin, l1), Lo.size(ws1, m, m_fin, Gb.obuf(fl), l1),
    Equal.trans(Maybe<&2, U32>, W.Size(m_fin, Gb.buf(fl)), W.Size(m, Gb.buf(fl)), Some{z}, Lo.size(ws1, m, m_fin, Gb.buf(fl), l1), hsz),
    ready.low(Re.Nums.has_host(n), ws1, m, m_fin, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), 0n, l1, gb.p.ge6(fl), gb.p.fits(fl), hr), hgs, hvs, ht_hi, hsp, mid_f, holds.low.ctl(ws1, m, m_fin, st, lv, 0, l1, hge6_st, hst_fit, hlt), fins_q,
    Hs.begun45(Sure.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(0n), Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, calm_f, r4c_f, r5_f, hat_f))

def host.lane.at(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +z: U32, +t: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool},
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hsz: {W.Size(m, Gb.buf(fl)) == Some{z} : Maybe<&2, U32>}, hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io)),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, 0n)), 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(0n)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, Gb.q(fl), U32.from_nat(0n), 0, De.Pack(58, 3, 1, 0), 2)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), 0n, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp_i5 = gb.inv5.split(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)
  +sp_r5m = K.p2.snd(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5)
  +mid = K.p2.snd(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, gb.mid.room(fl, n, top, ws, gs, pg, vs, cs, bank, m, mid), hsp, htop)
  host.lane.of(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, z, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c, m, pc, acc, io, most, hsz,
    ready.lane(Re.Nums.has_host(n), hw, m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), gb.inv.counts(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5)), hgs, hvs, ht_hi, hsp, mid, hlt, fins_q,
    lane.served(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, Gb.buf(fl), U32.from_nat(Nat.sub(sum, 0n)), io, most, hm, nz,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, Gb.buf(fl), 0, U32.from_nat(Nat.sub(sum, 0n)), 0, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most,
        K.p2.fst(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m)), sp_i5), K.p2.fst(Ov.Reads(m, 0, 5, 0), Gb.Mid(fl, n, top, ws, gs, pg, vs, cs, bank, m), sp_r5m), nz, hat, Md.none.quiet(Sure.Question.of(4, Gb.buf(fl)), most, hm), fins_h)))

# LEMMA: a lane without a host asks, and nothing changes
def host.lane(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +z: U32, +t: Nat, +acc: U32, +io: Sp.Streams, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool},
  +hgs: St.Regs(gs), +hvs: Li.Le(Nv.Wds.length(vs), top), +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16())) ->
  HostStep(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 0n, 0n, z, z, t, acc, io, most):
  +c => +m => +pc => +hsz => hlt => _ => +hi5 => hat => fh => fq =>
    host.lane.at(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, z, t, c, m, pc, acc, io, most, hm, hw, hgs, hvs, ht_hi, hsp, hsz, hlt, hi5, hat, fh, fq)

# 5d. All 10 End-to-End Branch Theorems & Complete 4-Branch Dispatchers
# ---------------------------------------------------------------------

def fits32.add16(+a: Nat, +b: Nat, +ha: {Nat.is_lt(a, Nms.n65536()) == True{} : Bool}, +hb: {Nat.is_lt(b, Nms.n65536()) == True{} : Bool}) ->
  {N.fits(Nms.n32(), Nat.add(a, b)) == True{} : Bool}:
  +h16a : Li.Le(1n+a, Q.times2(Nms.n16(), 1n)) = (%Equal.sym(Nat, Q.times2(Nms.n16(), 1n), Nms.n65536(), p65536.eq()) : Li.Le(1n+a, _); K.lt.le(a, Nms.n65536(), ha))
  +h16b : Li.Le(1n+b, Q.times2(Nms.n16(), 1n)) = (%Equal.sym(Nat, Q.times2(Nms.n16(), 1n), Nms.n65536(), p65536.eq()) : Li.Le(1n+b, _); K.lt.le(b, Nms.n65536(), hb))
  +h17 : Li.Le(1n+Nat.add(a, b), Q.times2(Nms.n17(), 1n)) =
    (%Q.times2.out(Nms.n16(), 1n) : Li.Le(1n+Nat.add(a, b), _);
     Li.le([a, b, Q.times2(Nms.n16(), 1n)],
       [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
       Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.d{Li.E.v{2n}},
       (h16a, (h16b, Unit{})), {==}))
  N.fits.more(Nms.n17(), 15n, Nat.add(a, b), Wr.lt.fits.of(Nms.n17(), Nat.add(a, b), h17))

# Branch 1 (generic for b=1 and b=2): x >= 65536 -> None64 in <= 4 steps
def grow.big_x.gen(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hx_ge: {Nat.is_lt(xv, Nms.n65536()) == False{} : Bool},
  +bounds: Sp.Limits(St.State.regs(s), 1n+Nv.Wds.length(vs), 1n+Fr.Depth(cs), top),
  +hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => SameSizes(m, m2)):
  (+hgs, (+hvs, +hsp)) = bounds
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = Nv.Wds.length(vs)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +hb1 = tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = tail.s211(b, p, q_r, d, t, rc, rxs, n, m, pc, kc2, hb2)
  +slot_d = Nat.add(d, fp)
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hvs)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hvs_le = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, Nms.n65536()), False{}, u32.lt.p65536(xv, hfx), hx_ge)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), U32.add(pc, 44), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), False{}, elt),
      pc.jump(0n, 11n, Nms.n44(), pc, {==}))
  +st0 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), pc.step(11n, pc), acc, io, most,
    m1 => SameSizes(m, m1), epc11,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, io, most,
      (hgs, (hvs_le, hsp)), htop, m1 => SameSizes(m, m1), same_sizes.refl(m), +m1 => +ws1 => +lw => _ => same_sizes.low(ws1, m, m1, lw),
      hi5, hat, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Bl.block.same3(GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Bl.same3.low(ws1, m, m1, lw), hb0), hi1, same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(11n, pc), acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
    m1 => SameSizes(m, m1), m2 => SameSizes(m, m2), st0,
    +c1 => +m1 => s3_1 => _ => hi1 => hss1 => hat1 =>
      step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, U32.add(pc, 48), acc, io, most,
        m2 => SameSizes(m1, m2), m2 => SameSizes(m, m2), +m2 => hss2 => same_sizes.trans(m, m1, m2, hss1, hss2),
        step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc.step(12n, pc), U32.add(pc, 48), acc, io, most,
          m2 => SameSizes(m1, m2), pc.step.add(12n, pc),
          exec.no(n, top, two, s, vs, cs, bank, rxs, c1, m1, pc.step(11n, pc), kc11, acc, io, most,
            (hgs, (hvs, hsp)), hi1,
            Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11), hat1))))

# Branch 2 (generic for b=1 and b=2): x < 65536 and p + x >= 65536 -> None64 in <= 8 steps
def grow.big_sum.gen(+z: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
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
  hQ: HoldsQ(z, b, q_nat, q, m),
  hi5: Sp.Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => SameSizes(m, m2)):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hb1 = tail.s01(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = tail.s211(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfsum = fits32.add16(pv, xv, hpv_lt, hx_lt)
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, Nms.n65536()), False{}, u32.lt.p65536(sum, hfsum), hsum_ge)
  +pc2 = pc.step(2n, pc)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), U32.add(pc2, 36), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), False{}, elt2),
      pc.jump(2n, 11n, Nms.n36(), pc, {==}))
  +st01 = exec.p01(z, n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
    ep, okp, hge6_q, hq64, hfq, hx_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(4n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc2, acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1)),
    m3 => SameSizes(m, m3), st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hss1 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hb2_1 = Bl.block.same3(GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hb11_1 = Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11)
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      +st2 = step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), pc.step(11n, pc), acc, io, most,
        m2 => SameSizes(m, m2), epc11,
        step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, io, most,
          (hgs, (hvs_le, hsp)), htop, m2 => SameSizes(m, m2), hss1, +m2 => +ws2 => +lw2 => hss0 => same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2)),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(two, n, top, cs, bank, b, p, q_r, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
              Bl.block.same3(GrowTail2(b, p, q_r, Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc2, kc2, Bl.same3.low(ws2, m1, m2, lw2), hb2_1),
              holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, b, q_nat, q, m1), hp1)))))
      step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc.step(11n, pc), acc, U32.add(pc, 48), acc, Sp.grants(io), io, most,
        m2 => SameSizes(m, m2), m3 => SameSizes(m, m3), st2,
        +c2 => +m2 => s3_2 => _ => hi2 => hss02 => hat2 =>
          step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, U32.add(pc, 48), acc, io, most,
            m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss23 => same_sizes.trans(m, m2, m3, hss02, hss23),
            step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, pc.step(12n, pc), U32.add(pc, 48), acc, io, most,
              m3 => SameSizes(m2, m3), pc.step.add(12n, pc),
              exec.no(n, top, two, s, vs, cs, bank, rxs, c2, m2, pc.step(11n, pc), kc11, acc, io, most,
                (hgs, (hvs, hsp)), hi2,
                Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m1, m2, pc.step(11n, pc), kc11, s3_2, hb11_1), hat2)))))

# Unified branches for cell memory (fl=False, b=1) and flat arrays (fl=True, b=2)
# -------------------------------------------------------------------------------

# LAW: Grow.put cached branch (pv + xv <= q < 65536) succeeds with Wd.num{pv} and pv -> xv + pv in <= 14 steps (no host call)
def grow.gen.cached(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Dry(fl, n, most),
  +hex: Gb.Extra(fl, pg),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hle_sum_q: Li.Le(Nat.add(Gb.pg(fl, ws, pg), xv), q),
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(14n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, Gb.pg(fl, ws, pg))), Nt.Wds.snoc(vs, Nt.Wd.num{Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => SameSizes(m, m2)):
  +pv = Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0)
  +hb0g = gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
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
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), False{}, u32.lt.nat(q, sum, hfq32, hfsum32), nat.lt.no(q, sum, hle_sum_q))
  +pc3 = pc.step(3n, pc)
  +epc8 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc.step(8n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), U32.add(pc3, 20), pc.step(8n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), False{}, elt3),
      pc.jump(3n, 8n, Nms.n20(), pc, {==}))
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Gb.st(fl, ws, gs, pg, cap, ok, sum) == Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)) : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Gb.st(fl, ws, gs, pg, cap, ok, p2), sum, Nat.add(xv, pv), K.add.comm(pv, xv))
  +st012 = exec.p012(U32.mul(U32.from_nat(q), 16384), n, top, two, s, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), Gb.pn(fl), Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    gb.p.ep(fl), gb.p.may(two, fl), gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi, hsp))), hQ, hi5, hb0g, hat,
    +m1 => hi1 => gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1)
  step.state(14n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
    m3 => SameSizes(m, m3), es_comm,
    step.trans(6n, 8n, n, top, two, s, vs, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc3, acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h, xs, qs}, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1)),
      m3 => SameSizes(m, m3), st012,
      +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
        +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all)
        +hb3_1 = Bl.block.same3(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc3, kc3, s3_1, hb3)
        +hb8_1 = Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
        +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
        +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc.step(8n, pc), acc, Sp.Streams{gs_h, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2)), SameSizes(m, m2)), epc8,
          step.lt.q(fl, False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c1, m1, pc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry,
            (hgs, (hvs_le, hsp)), htop,
            m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2)), SameSizes(m, m2)),
            hp1_all,
            +m2 => +ws2 => +lw2 => +hp0_all =>
              +hp0 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp0_all)
              +hss0 = K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp0_all)
              ((holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp0)),
               holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws2, m1, m2, Gb.buf(fl), Gb.qn(fl), q, lw2, gb.q.ge6(fl), gb.q.fits(fl),
                K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp0))),
               same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2))),
            hi1, hat1, 0,
            +m2 => +ws2 => +lw2 => _ =>
              dec.ins3.q(two, fl, n, top, cs, bank, q, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m2, pc3, kc3, Ms.local.loads(m1, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1)), hr1, hsp, ht_hi),
                Bl.block.same3(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc3, kc3, Bl.same3.low(ws2, m1, m2, lw2), hb3_1),
                K.p2.snd({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0),
                  holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws2, m1, m2, Gb.buf(fl), Gb.qn(fl), q, lw2, gb.q.ge6(fl), gb.q.fits(fl), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1))),
                holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                  K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1)))))
        step.trans(2n, 6n, n, top, two, s, vs, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c1, m1, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2)), SameSizes(m, m2)),
          m3 => SameSizes(m, m3), st3,
          +c2 => +m2 => s3_2 => _ => hi2 => +hp2_all => hat2 =>
            +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2)), SameSizes(m, m2), hp2_all)
            +hss02 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2)), SameSizes(m, m2), hp2_all)
            step.mapP(6n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
              m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss23 => same_sizes.trans(m, m2, m3, hss02, hss23),
              step.pc(6n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{gs_h, xs, qs}, most,
                m3 => SameSizes(m2, m3), epc_end,
                exec.yes.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c2, m2, pc.step(8n, pc), kc8, acc, Sp.Streams{gs_h, xs, qs}, most,
                  hex, hle_sum_q, hlt_q, hpv_fit, hw, hgs, hdt, ht_hi, hsp,
                  K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2), hp2),
                  K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m2), hp2),
                  hi2, Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1), hat2))))))

# LAW: Grow.put host-grant branch (q < pv + xv <= q2 < 65536) succeeds with Wd.num{pv}, pv -> xv + pv, and gs_h -> rest in <= 23 steps
def grow.gen.host_ok(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Dry(fl, n, most),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hex: Gb.Extra(fl, pg),
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Gb.pg(fl, ws, pg), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Gb.pg(fl, ws, pg), xv), Nms.n65536()) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hle_sum_q2: Li.Le(Nat.add(Gb.pg(fl, ws, pg), xv), q2),
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Gb.pg(fl, ws, pg), xv), q)), Md.Cap(most)) : U32},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(Nms.n23(), n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, Gb.pg(fl, ws, pg))), Nt.Wds.snoc(vs, Nt.Wd.num{Gb.pg(fl, ws, pg)}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  +pv = Gb.pg(fl, ws, pg)
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc8 = U32.add(kc7, 0)
  +hb0g = gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc7, hb7)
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
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), False{}, u32.lt.nat(q2, sum, hfq2, hfsum), nat.lt.no(q2, sum, hle_sum_q2))
  +pc7 = pc.step(7n, pc)
  +epc8 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(8n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), False{}, elt7)
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Gb.st(fl, ws, gs, pg, cap, ok, sum) == Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)) : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Gb.st(fl, ws, gs, pg, cap, ok, p2), sum, Nat.add(xv, pv), K.add.comm(pv, xv))
  +st012 = exec.p012(U32.mul(U32.from_nat(q), 16384), n, top, two, s, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), Gb.pn(fl), Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    gb.p.ep(fl), gb.p.may(two, fl), gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi0, hsp))), hQ, hi5, hb0g, hat,
    +m1 => hi1 => gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1)
  step.state(Nms.n23(), n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
    m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), es_comm,
    step.trans(6n, Nms.n17(), n, top, two, s, vs, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h2, xs, qs}, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1)),
      m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), st012,
      +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
        +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all)
        +eszo_01 = gb.same_sizes.ob(fl, m, m1, K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all))
        +hb3_1 = Bl.block.same3(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
        +hb7_1 = Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
        +hb8_1 = Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +sth = exec.host.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hlt_q, hlt_qsum, hsum_lt, hgs, ht_lo, ht_hi, hsp, K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m1), hp1), hi1, hb3_1, 
        host.own(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hm, hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hw, hgs, hvs_le, ht_hi0, hsp), hat1)
        step.trans(9n, 8n, n, top, two, s, vs, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}),
          m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), sth,
          +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
            +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all)
            +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Gb.obuf(fl)), W.Size(m1, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)),
              K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all), eszo_01)
            +hb7_2 = Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
            +hb8_2 = Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1)
            +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
            +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
            +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(8n, pc), acc, Sp.Streams{gs_h2, xs, qs}, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), epc8,
              step.lt.q(fl, True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, Sp.Streams{gs_h2, xs, qs}, most, dry,
                (hgs, (hvs_le, hsp)), htop,
                m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
                (hp2, eszo_02),
                +m3 => +ws3 => +lw3 => +hp0_all =>
                  +hp0 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
                  +esz0 = K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp0_all)
                  ((holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2), hp0)),
                   holdsQ.low(U32.mul(U32.from_nat(q2), 16384), ws3, m2, m3, Gb.buf(fl), Gb.qn(fl), q2, lw3, gb.q.ge6(fl), gb.q.fits(fl),
                    K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2), hp0))),
                   Equal.trans(Maybe<&2, U32>, W.Size(m3, Gb.obuf(fl)), W.Size(m2, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), Lo.size(ws3, m2, m3, Gb.obuf(fl), lw3), esz0)),
                hi2, hat2, 0,
                +m3 => +ws3 => +lw3 => _ =>
                  dec.ins7.q(two, fl, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi0),
                    Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                    K.p2.snd({W.Size(m3, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0),
                      holdsQ.low(U32.mul(U32.from_nat(q2), 16384), ws3, m2, m3, Gb.buf(fl), Gb.qn(fl), q2, lw3, gb.q.ge6(fl), gb.q.fits(fl), K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2), hp2))),
                    holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                      K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m2), hp2)))))
            step.trans(2n, 6n, n, top, two, s, vs, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c2, m2, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
              m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), st7,
              +c3 => +m3 => s3_3 => _ => hi3 => +hp3_all => hat3 =>
                +hp3 = K.p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp3_all)
                +eszo_03 = K.p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3)), {W.Size(m3, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp3_all)
                +hQ3 = K.p2.snd(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3), hp3)
                +hszb_3 = K.p2.fst({W.Size(m3, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0), hQ3)
                step.mapP(6n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c3, m3, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                  m4 => SameSizes(m3, m4),
                  m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
                  +m4 => +hss34 =>
                    (Equal.trans(Maybe<&2, U32>, W.Size(m4, Gb.buf(fl)), W.Size(m3, Gb.buf(fl)), Some{U32.mul(U32.from_nat(q2), 16384)}, gb.same_sizes.b(fl, m3, m4, hss34), hszb_3),
                     Equal.trans(Maybe<&2, U32>, W.Size(m4, Gb.obuf(fl)), W.Size(m3, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), gb.same_sizes.ob(fl, m3, m4, hss34), eszo_03)),
                  step.pc(6n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c3, m3, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                    m4 => SameSizes(m3, m4), epc_end,
                    exec.yes.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q2, t, rc, rxs, c3, m3, pc.step(8n, pc), kc8, acc, Sp.Streams{gs_h2, xs, qs}, most,
                      hex, hle_sum_q2, hlt_q2, hpv_fit, hw, hgs, hdt, ht_hi0, hsp,
                      K.p2.fst(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), Gb.buf(fl), Gb.qn(fl), q2, m3), hp3),
                      hQ3,
                      hi3, Bl.block.same3(GrowTail8(Gb.p(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc.step(8n, pc), kc8, s3_3, hb8_2), hat3)))))))

# LAW: Grow.put host-refuse branch (q <= q2 < pv + xv < 65536) fails with None64, state unchanged, and gs_h -> rest in <= 19 steps
def grow.gen.host_fail(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pv: Nat, +q: Nat, +q2: Nat, +z: U32, +z2: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +dry: Dry(fl, n, most),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pv, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool},
  +hlt_q2_sum: {Nat.is_lt(q2, Nat.add(pv, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hQ: HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  host: HostStep(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pv, xv), q, q2, z, z2, t, acc, Sp.Streams{gs_h, xs, qs}, most),
  fhp: @+m1: Mm.Buffers -> Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(Gb.pn(fl)), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most,
    m2 => K.P2({W.Size(m2, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})):
  +sp = Fr.Depth(cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pv, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc11 = U32.add(U32.add(U32.add(U32.add(kc7, 0), 0), 0), 0)
  +hb0g = gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = tail.s711(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([Nv.Wds.length(vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq2 = N.fits.more(Nms.n16(), Nms.n16(), q2, Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), hlt_q2)))
  +hfsum = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), True{}, u32.lt.nat(q2, sum, hfq2, hfsum), hlt_q2_sum)
  +pc7 = pc.step(7n, pc)
  +epc11 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), U32.add(pc7, 16), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), True{}, elt7),
      pc.jump(7n, 11n, Nms.n16(), pc, {==}))
  +st012 = exec.p012(z, n, top, two, s, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), Gb.pn(fl), Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    gb.p.ep(fl), gb.p.may(two, fl), gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hsum_lt, (hgs, (ht_lo, (ht_hi0, hsp))), hQ, hi5, hb0g, hat,
    fhp, hx0, hx1)
  step.trans(6n, 13n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, Sp.Streams{gs_h2, xs, qs}, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1)),
    m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), st012,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = K.p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all)
      +eszo_01 = gb.same_sizes.ob(fl, m, m1, K.p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1)), SameSizes(m, m1), hp1_all))
      +hb3_1 = Bl.block.same3(GrowTail3(Gb.buf(fl), Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
      +hb7_1 = Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
      +hb11_1 = Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11)
      +sth = exec.host.gen(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, z, z2, t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, Sp.Streams{gs_h, xs, qs}, most, dry, hlt_q, hlt_qsum, hsum_lt, hgs, ht_lo, ht_hi, hsp, K.p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1), hp1), K.p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z, Gb.buf(fl), Gb.qn(fl), q, m1), hp1), hi1, hb3_1, 
        host, hat1)
      step.trans(9n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}),
        m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), sth,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all)
          +eszo_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, Gb.obuf(fl)), W.Size(m1, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)),
            K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2)), {W.Size(m2, Gb.obuf(fl)) == W.Size(m1, Gb.obuf(fl)) : Maybe<&2, U32>}, hp2_all), eszo_01)
          +hszb_2 = K.p2.fst({W.Size(m2, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0),
            K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2), hp2))
          +hb7_2 = Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
          +hb11_2 = Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m1, m2, pc.step(11n, pc), kc11, s3_2, hb11_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
          +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(11n, pc), acc, Sp.Streams{gs_h2, xs, qs}, most,
            m3 => SameSizes(m2, m3), epc11,
            step.lt.q(fl, True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, Sp.Streams{gs_h2, xs, qs}, most, dry,
              (hgs, (hvs_le, hsp)), htop, m3 => SameSizes(m2, m3), same_sizes.refl(m2), +m3 => +ws3 => +lw3 => _ => same_sizes.low(ws3, m2, m3, lw3), hi2, hat2, 0,
              +m3 => +ws3 => +lw3 => _ =>
                dec.ins7.q(two, fl, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, Ms.local.loads(m2, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, s, vs, cs, bank, m2, K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m2), Ov.Reads(m2, 0, 5, 0), hi2)), hr2, hsp, ht_hi0),
                  Bl.block.same3(GrowTail7(Gb.p(fl), Gb.q(fl), Nv.Wds.length(vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                  K.p2.snd({W.Size(m3, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(Gb.qn(fl)), U32.from_nat(q2), 0),
                    holdsQ.low(z2, ws3, m2, m3, Gb.buf(fl), Gb.qn(fl), q2, lw3, gb.q.ge6(fl), gb.q.fits(fl), K.p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2), hp2))),
                  holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    K.p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(z2, Gb.buf(fl), Gb.qn(fl), q2, m2), hp2)))))
          step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h2, Sp.Streams{gs_h2, xs, qs}, most,
            m3 => SameSizes(m2, m3),
            m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), st7,
            +c3 => +m3 => s3_3 => _ => hi3 => hss23 => hat3 =>
              step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                m4 => SameSizes(m3, m4),
                m4 => K.P2({W.Size(m4, Gb.buf(fl)) == Some{z2} : Maybe<&2, U32>}, {W.Size(m4, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
                +m4 => hss34 =>
                  +hss24 = same_sizes.trans(m2, m3, m4, hss23, hss34)
                  (Equal.trans(Maybe<&2, U32>, W.Size(m4, Gb.buf(fl)), W.Size(m2, Gb.buf(fl)), Some{z2}, gb.same_sizes.b(fl, m2, m4, hss24), hszb_2),
                   Equal.trans(Maybe<&2, U32>, W.Size(m4, Gb.obuf(fl)), W.Size(m2, Gb.obuf(fl)), W.Size(m, Gb.obuf(fl)), gb.same_sizes.ob(fl, m2, m4, hss24), eszo_02)),
                step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, pc.step(12n, pc), U32.add(pc, 48), acc, Sp.Streams{gs_h2, xs, qs}, most,
                  m4 => SameSizes(m3, m4), pc.step.add(12n, pc),
                  exec.no(n, top, two, s, vs, cs, bank, rxs, c3, m3, pc.step(11n, pc), kc11, acc, Sp.Streams{gs_h2, xs, qs}, most,
                    (hgs, (hvs, hsp)), hi3,
                    Bl.block.same3(GrowTail11(Nv.Wds.length(vs), rxs), n, m2, m3, pc.step(11n, pc), kc11, s3_3, hb11_2), hat3))))))

# Complete 4-branch dispatcher matching Native's State.grow and State.flat.grow
# -----------------------------------------------------------------------------

def GrowGenResult(fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +pv = Gb.pg(fl, ws, pg)
  Sigma<&2, &2, Bool, grew =>
    Sigma<&2, &2, Bool, asked =>
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h)
      K.P2(Bool.pick(Data, grew, Li.Le(Nat.add(xv, pv), Md.Max(most)), Unit),
        K.P2(GrantsKept(gs_h, gs_out),
          K.P2(OpenGrew(gs_h, pv, xv, most, grew),
            StepP(Nms.n23(), n, top, two,
              Bool.pick(Nt.State, grew, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.State{ws, gs, pg, cap, ok}),
              Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pv}, Nt.Wd.none{})),
              cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{gs_out, xs, qs}, most,
              m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>})))))>>

def GrowMemResult(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  GrowGenResult(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

def GrowFlatResult(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  GrowGenResult(True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most)

# Decide the growth path once. The evidence records only the arithmetic and
# host answer, so these cases are independent of the machine and frame.
type Growth<-xv: Nat, -pv: Nat, -q: Nat, -gs: List<&2, Maybe<&2, Nat>>, -most: U32> is Data:
  Growth.large{x: {Nat.is_lt(xv, 65536n) == False{} : Bool}}
  Growth.overflow{x: {Nat.is_lt(xv, 65536n) == True{} : Bool}, sum: {Nat.is_lt(Nat.add(pv, xv), 65536n) == False{} : Bool}}
  Growth.cached{covered: {Nat.is_lt(q, Nat.add(pv, xv)) == False{} : Bool}}
  Growth.asked{need: {Nat.is_lt(q, Nat.add(pv, xv)) == True{} : Bool},
    fits: {Nat.is_lt(Nat.add(pv, xv), 65536n) == True{} : Bool},
    q2: Nat, kept: Li.Le(q, q2), bounded: Li.Le(q2, U32.to_nat(most)), small: {Nat.is_lt(q2, 65536n) == True{} : Bool},
    answer: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pv, xv), q)), most) : U32},
    short: Bool, check: {Nat.is_lt(q2, Nat.add(pv, xv)) == short : Bool}}

def growth.host(+xv: Nat, +pv: Nat, +q: Nat, +gs_h: List<&2, Maybe<&2, Nat>>, +most: U32,
  need: {Nat.is_lt(q, Nat.add(pv, xv)) == True{} : Bool}, fits: {Nat.is_lt(Nat.add(pv, xv), Nms.n65536()) == True{} : Bool},
  gb: Sigma<&2, &2, Nat, q2 =>
    K.P2({Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pv, xv), q)), most) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>) ->
  Growth<xv, pv, q, gs_h, most>:
  (+q2, (eg, (hle_qq2, (hq2_m, hlt_q2)))) = gb
  +eq2 = Equal.sym(U32, Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pv, xv), q)), most), U32.from_nat(q2), eg)
  Growth.asked{need, fits, q2, hle_qq2, hq2_m, hlt_q2, eq2, Nat.is_lt(q2, Nat.add(pv, xv)), {==}}

def decide(-A: Data, b: Bool, yes: @+e: {b == True{} : Bool} -> A, no: @+e: {b == False{} : Bool} -> A) -> A:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def growth(+xv: Nat, +pv: Nat, +q: Nat, +gs_h: List<&2, Maybe<&2, Nat>>, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(most))) ->
  Growth<xv, pv, q, gs_h, most>:
  -R = Growth<xv, pv, q, gs_h, most>
  decide(R, Nat.is_lt(xv, Nms.n65536()),
    hx => decide(R, Nat.is_lt(Nat.add(pv, xv), Nms.n65536()),
      +hsum_lt => decide(R, Nat.is_lt(q, Nat.add(pv, xv)),
        +hlt_qsum =>
          +hle_qsum = Li.le([q, Nat.add(pv, xv)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, Nat.add(pv, xv), hlt_qsum), Unit{}), {==})
          +hneed_lt : {Nat.is_lt(Nat.sub(Nat.add(pv, xv), q), Nms.n65536()) == True{} : Bool} =
            K.le.lt(Nat.sub(Nat.add(pv, xv), q), Nms.n65536(),
              Li.le([Nat.sub(Nat.add(pv, xv), q), q, Nms.n65536()], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
                Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n},
                ((%Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(pv, xv), q), q), Nat.add(pv, xv), nat.sub.add(Nat.add(pv, xv), q, hle_qsum)) : Li.Le(1n+_, Nms.n65536()); K.lt.le(Nat.add(pv, xv), Nms.n65536(), hsum_lt)), Unit{}), {==}))
          growth.host(xv, pv, q, gs_h, most, hlt_qsum, hsum_lt,
            grown.bounds(Sv.Spirv.answer(gs_h), q, Nat.sub(Nat.add(pv, xv), q), most, hmost, hqm, hneed_lt)),
        covered => Growth.cached{covered}),
      large => Growth.overflow{hx, large}),
    large => Growth.large{large})

def grow.gen.large(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +hx_ge: {Nat.is_lt(xv, Nms.n65536()) == False{} : Bool}) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  +pv = Gb.pg(fl, ws, pg)
  +hszb = K.p2.fst({W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0), hQ)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hgt : Li.Le(1n+U32.to_nat(Md.Cap(most)), Nat.add(xv, pv)) =
    Li.le([U32.to_nat(Md.Cap(most)), xv, pv, Nms.n65536()],
      [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}},
      (K.lt.le(U32.to_nat(Md.Cap(most)), Nms.n65536(), hmost), (K.lt.not(xv, Nms.n65536(), hx_ge), Unit{})), {==})
  (False{}, (False{}, (Unit{}, (grants.kept.same(Sp.grants(io)),
    (open.grew.own(Sp.grants(io), pv, xv, most, most.host(most, hmost), False{}, open.grew.no_le(Sp.grants(io), pv, xv, Md.Cap(most), hgt)),
    step.weaken(4n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
      m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
      step.mapP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
        m2 => SameSizes(m, m2),
        m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
        +m2 => +hss =>
          (size.bound.same(m, m2, Gb.buf(fl), most, gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, bound.own(most, most.host(most, hmost), q, hqm))))), gb.same_sizes.ob(fl, m, m2, hss)),
        grow.big_x.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
          hfx, hx_ge, (hgs, (hvs, hsp)), hi5, gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0))))))))

def grow.gen.over(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +hx_lt: {Nat.is_lt(xv, Nms.n65536()) == True{} : Bool}, +hsum_ge: {Nat.is_lt(Nat.add(Gb.pg(fl, ws, pg), xv), Nms.n65536()) == False{} : Bool}) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  +pv = Gb.pg(fl, ws, pg)
  +hszb = K.p2.fst({W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0), hQ)
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hpv_lt : {Nat.is_lt(pv, Nms.n65536()) == True{} : Bool} =
    K.le.lt(pv, Nms.n65536(), K.le.trans(1n+pv, 1n+q, Nms.n65536(), hle_pq, K.lt.le(q, Nms.n65536(), hlt_q)))
  +hgt : Li.Le(1n+U32.to_nat(Md.Cap(most)), Nat.add(xv, pv)) =
    (%K.add.comm(pv, xv) : Li.Le(1n+U32.to_nat(Md.Cap(most)), _);
     K.le.trans(1n+U32.to_nat(Md.Cap(most)), Nms.n65536(), Nat.add(pv, xv), K.lt.le(U32.to_nat(Md.Cap(most)), Nms.n65536(), hmost), K.lt.not(Nat.add(pv, xv), Nms.n65536(), hsum_ge)))
  (False{}, (False{}, (Unit{}, (grants.kept.same(Sp.grants(io)),
    (open.grew.own(Sp.grants(io), pv, xv, most, most.host(most, hmost), False{}, open.grew.no_le(Sp.grants(io), pv, xv, Md.Cap(most), hgt)),
    step.weaken(8n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
      m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
      step.mapP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
        m2 => SameSizes(m, m2),
        m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
        +m2 => +hss =>
          (size.bound.same(m, m2, Gb.buf(fl), most, gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, bound.own(most, most.host(most, hmost), q, hqm))))), gb.same_sizes.ob(fl, m, m2, hss)),
        grow.big_sum.gen(U32.mul(U32.from_nat(q), 16384), n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), Gb.pn(fl), Gb.qn(fl), pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
          gb.p.ep(fl), gb.p.may(two, fl), gb.q.ge6(fl), gb.q.lt64(fl), gb.q.fits(fl), hpv_lt, hx_lt, hsum_ge, hgs, hdt, ht_hi0, hsp, hQ, hi5,
          gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat,
          +m1 => hi1 => gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1))))))))

def grow.gen.dispatch(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hle_pq: Li.Le(Gb.pg(fl, ws, pg), q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  decision: Growth<xv, Gb.pg(fl, ws, pg), q, Sp.grants(io), Md.Cap(most)>,
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), Gb.buf(fl), Gb.qn(fl), q, m),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match decision:
    case Growth.large{+hx_ge}:
      grow.gen.large(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, hle_pq, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1, hx_ge)
    case Growth.overflow{+hx_lt, +hsum_ge}:
      grow.gen.over(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, hle_pq, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1, hx_lt, hsum_ge)
    case Growth.cached{+hge_cached}:
      +pv = Gb.pg(fl, ws, pg)
      +hszb = K.p2.fst({W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hle_sum_q = K.lt.not(q, Nat.add(pv, xv), hge_cached)
      +hle_most : Li.Le(Nat.add(xv, pv), U32.to_nat(Md.Cap(most))) =
        (%K.add.comm(pv, xv) : Li.Le(_, U32.to_nat(Md.Cap(most))); K.le.trans(Nat.add(pv, xv), q, U32.to_nat(Md.Cap(most)), hle_sum_q, hqm))
      (True{}, (False{}, ((%Md.max.host(most, most.host(most, hmost)) : Li.Le(Nat.add(xv, pv), _); hle_most), (grants.kept.same(Sp.grants(io)),
        (open.grew.own(Sp.grants(io), pv, xv, most, most.host(most, hmost), True{}, open.grew.yes(Sp.grants(io), pv, xv, Md.Cap(most))),
        step.weaken(14n, Nms.n23(), n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
          m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(14n, n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, io, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, Gb.buf(fl), most, gb.same_sizes.b(fl, m, m2, hss), (q, (hszb, (hlt_q, bound.own(most, most.host(most, hmost), q, hqm))))), gb.same_sizes.ob(fl, m, m2, hss)),
            grow.gen.cached(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry,
              hex, hlt_q, hle_sum_q, hw, hgs, hdt, ht_hi0, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))
    case Growth.asked{+hlt_qsum, +hsum_lt, +q2, +hle_qq2, +hq2_m, +hlt_q2, +eq2, True{}, +hlt_fail}:
      +pv = Gb.pg(fl, ws, pg)
      (False{}, (True{}, (Unit{}, (grants.kept.rest(Sp.grants(io)),
        (open.grew.own(Sp.grants(io), pv, xv, most, most.host(most, hmost), False{}, open.grew.host_fail(Sp.grants(io), pv, xv, q, q2, Md.Cap(most), hmost, hqm, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2)),
        step.weaken(Nms.n19(), Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
          m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m2 => K.P2({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hp =>
              ((q2, (K.p2.fst({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q2, bound.own(most, most.host(most, hmost), q2, hq2_m)))),
               K.p2.snd({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
            grow.gen.host_fail(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, pv, q, q2, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384), x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, hlt_q, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, 
              host.own(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pv, xv), q, q2, t, acc, Sp.Streams{Sp.grants(io), Sp.inputs(io), Sp.replies(io)}, most, dry, most.host(most, hmost), hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hw, hgs,
                Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}),
                Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==}), hsp), 
              +m1 => hi1 => gb.inv.holds_p(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx0, hx1))))))))
    case Growth.asked{+hlt_qsum, +hsum_lt, +q2, +hle_qq2, +hq2_m, +hlt_q2, +eq2, False{}, +hge_ok}:
      +pv = Gb.pg(fl, ws, pg)
      +hle_sum_q2 = K.lt.not(q2, Nat.add(pv, xv), hge_ok)
      +hle_most : Li.Le(Nat.add(xv, pv), U32.to_nat(Md.Cap(most))) =
        (%K.add.comm(pv, xv) : Li.Le(_, U32.to_nat(Md.Cap(most))); K.le.trans(Nat.add(pv, xv), q2, U32.to_nat(Md.Cap(most)), hle_sum_q2, hq2_m))
      (True{}, (True{}, ((%Md.max.host(most, most.host(most, hmost)) : Li.Le(Nat.add(xv, pv), _); hle_most), (grants.kept.rest(Sp.grants(io)),
        (open.grew.own(Sp.grants(io), pv, xv, most, most.host(most, hmost), True{}, open.grew.yes(Sp.grants(io), pv, xv, Md.Cap(most))),
        step.mapP(Nms.n23(), n, top, two, Gb.st(fl, ws, gs, pg, cap, ok, Nat.add(xv, pv)), Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
          m2 => K.P2({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
          m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
          +m2 => +hp =>
            ((q2, (K.p2.fst({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q2, bound.own(most, most.host(most, hmost), q2, hq2_m)))),
             K.p2.snd({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
          grow.gen.host_ok(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry, most.host(most, hmost),
            hex, hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hle_sum_q2, eq2, hw, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1)))))))

def grow.gen.own(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +dry: Dry(fl, n, most),
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  hc: St.Counts(True{}, m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg)),
  hq_most: @+q: Nat -> {W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, Nms.n65536()) == True{} : Bool} -> Li.Le(q, U32.to_nat(Md.Cap(most))),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+hle_pq, (+hlt_q, (+hsz, (_, hq))))) = hc
  +hqm = hq_most(q)(hsz)(hlt_q)
  grow.gen.dispatch(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, dry,
    hex, hfx, hle_pq, hlt_q, growth(xv, Gb.pg(fl, ws, pg), q, Sp.grants(io), Md.Cap(most), hmost, hqm), hw, hgs, hdt, ht_hi, hsp, hmost, hqm, (hsz, hq), hi5, hb, hat, hx0, hx1)


def shown.none(+w: Bool, +hw: {w == False{} : Bool}, +m: Mm.Buffers, +i: Nat, +p: Nat, h: W.Holds(m, 0, St.At(i), St.Shown(w, p), 0)) -> W.Holds(m, 0, St.At(i), 0, 0):
  %hw : W.Holds(m, 0, St.At(i), St.Shown(_, p), 0)
  h

def counts.q(+w: Bool, +hw: {w == False{} : Bool}, +m: Mm.Buffers, +b: U32, +i: Nat, +p: Nat, hc: St.Counts(w, m, b, i, p)) ->
  Sigma<&2, &2, Nat, q => K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(1n+i), 0, 0)))>:
  (+q, (_, (lt, (sz, (_, hq))))) = hc
  (q, (lt, (sz, shown.none(w, hw, m, 1n+i, q, hq))))

def gb.pq(fl: Bool) -> {1n+Gb.pn(fl) == Gb.qn(fl) : Nat}:
  match fl:
    case False{}:
      {==}
    case True{}:
      {==}

def most.nat.if(b: Bool, +most: U32, h: {(Md.Plain(most) || b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Bool.pick(U32, b, 65535, most)), Nms.n65536()) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      (%Na.lt.to(most, 65536) : {_ == True{} : Bool}; (%K.or.f(Md.Plain(most)) : {_ == True{} : Bool}; h))

def most.nat(+most: U32, h: {Md.Has.host(most) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}:
  most.nat.if(Md.Gives(most), most, h)

# under no host there is no bound but that of a buffer
def bound.lane(+most: U32, +hm: {Md.Has.host(most) == False{} : Bool}, +q: Nat) -> Bool.pick(Data, Md.Has.host(most), Li.Le(q, U32.to_nat(Md.Cap(most))), Unit):
  %Equal.sym(Bool, Md.Has.host(most), False{}, hm) : Bool.pick(Data, _, Li.Le(q, U32.to_nat(Md.Cap(most))), Unit)
  Unit{}

def dry.none(fl: Bool, +n: Re.Nums, +most: U32, +hm: {Md.Has.host(most) == False{} : Bool}) -> Dry(fl, n, most):
  match fl:
    case False{}:
      Md.none.gives(Md.Plain(most), Md.Gives(most), hm)
    case True{}:
      Inl{Md.none.gives(Md.Plain(most), Md.Gives(most), hm)}

def grow.gen.lane(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool}, +some: {Nat.is_lt(0n, xv) == True{} : Bool},
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsz: {W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, hq: W.Holds(m, 0, St.At(Gb.qn(fl)), U32.from_nat(0n), 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  small: Bool, +e: {Nat.is_lt(xv, Nms.n65536()) == small : Bool}) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match hq hb hat hx0 hx1 small e:
    case _ +hb0 hat0 hx00 _ False{} +e0:
      +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
      (False{}, (False{}, (Unit{}, (grants.kept.same(Sp.grants(io)), (open.grew.lane(Sp.grants(io), Gb.pg(fl, ws, pg), xv, most, hm),
        step.weaken(4n, Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, io, most, m2 => SameSizes(m, m2), m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hss => (size.bound.same(m, m2, Gb.buf(fl), most, gb.same_sizes.b(fl, m, m2, hss), (q, (hsz, (hlt_q, bound.lane(most, hm, q))))), gb.same_sizes.ob(fl, m, m2, hss)),
            grow.big_x.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, Gb.buf(fl), Gb.p(fl), Gb.q(fl), x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
              hfx, e0, (hgs, (hvs, hsp)), hi5, gb.hb0(fl, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb0), hat0, hx00))))))))
    case hq0 +hb0 hat0 hx00 hx10 True{} +e0:
      (False{}, (True{}, (Unit{}, (grants.kept.rest(Sp.grants(io)), (open.grew.lane(Sp.grants(io), Gb.pg(fl, ws, pg), xv, most, hm),
        step.weaken(Nms.n19(), Nms.n23(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most, m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), {==},
          step.mapP(Nms.n19(), n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, Sp.grants(io)), Sp.inputs(io), Sp.replies(io)}, most,
            m2 => K.P2({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}), m2 => K.P2(SizeBound(m2, Gb.buf(fl), most), {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}),
            +m2 => +hp => ((q, (K.p2.fst({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp), (hlt_q, bound.lane(most, hm, q)))),
              K.p2.snd({W.Size(m2, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, {W.Size(m2, Gb.obuf(fl)) == W.Size(m, Gb.obuf(fl)) : Maybe<&2, U32>}, hp)),
            grow.gen.host_fail(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 0n, 0n, 0n, U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q), 16384), x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, dry.none(fl, n, most, hm),
              {==}, some, e0, {==}, some, hgs, hdt, ht_hi, hsp, (hsz, hq0), hi5, hb0, hat0,
              host.lane(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, U32.mul(U32.from_nat(q), 16384), t, acc, Sp.Streams{Sp.grants(io), Sp.inputs(io), Sp.replies(io)}, most, hm, hw, hgs,
                Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}),
                Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==}), hsp),
              +m1 => hi1 => shown.none(Re.Nums.has_host(n), hw, m1, Gb.pn(fl), Gb.pg(fl, ws, pg), counts.p(Re.Nums.has_host(n), m1, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), gb.inv.counts(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))),
              hx00, hx10))))))))

def grow.gen.none(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hm: {Md.Has.host(most) == False{} : Bool}, +hw: {Re.Nums.has_host(n) == False{} : Bool}, +some: {Nat.is_lt(0n, xv) == True{} : Bool},
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  hc: Sigma<&2, &2, Nat, q => K.P2({Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, K.P2({W.Size(m, Gb.buf(fl)) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(1n+Gb.pn(fl)), 0, 0)))>,
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+lt, (+sz, hq))) = hc
  grow.gen.lane(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hm, hw, some, hfx, hgs, hdt, ht_hi, hsp, lt, sz, (%gb.pq(fl) : W.Holds(m, 0, St.At(_), 0, 0); hq), hi5, hb, hat, hx0, hx1, Nat.is_lt(xv, Nms.n65536()), {==})

# Pages that come unasked while the memory grows
# ---------------------------------------------
#
# The first of many lanes: each turn here that looks, at the word 34 or with a question, may find more pages than the one before.

def Grown(+q: Nat, +q2: Nat, +most: U32) -> Data:
  K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}))

# u has q2 pages, where m has q
def Gift(+m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat) -> Data:
  Either<&2, &2, K.P2({u == m : Mm.Buffers}, {q2 == q : Nat}), Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
    K.P2({Mm.Buffers.at(m, 1) == Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}, W.Put(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), 0, St.At(Nms.n17()), U32.from_nat(q2), 0, u))>>>

def told.of(+m: Mm.Buffers, +q: Nat, +lq: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +r34: Ov.Reads(m, 0, 34, U32.from_nat(q)), +r35: Ov.Reads(m, 0, 35, 0),
  h: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m, 1) == Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) -> {Sure.Told(m) == True{} : Bool}:
  (+tws, (+tcs, +e)) = h
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 1), Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, e) : {Sure.Told.at(_, Sv.Spirv.control(m, 34), Sv.Spirv.control(m, 35)) == True{} : Bool}
  %Equal.sym(U32, Sv.Spirv.control(m, 34), U32.from_nat(q), Lo.control(m, 34, U32.from_nat(q), r34)) : {Sure.Told.at(Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, _, Sv.Spirv.control(m, 35)) == True{} : Bool}
  %Equal.sym(U32, Sv.Spirv.control(m, 35), 0, Lo.control(m, 35, 0, r35)) : {Sure.Told.at(Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, U32.from_nat(q), _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q), 16384)), True{}, Q.eq.same(U32.mul(U32.from_nat(q), 16384))) : {(U32.is_lt(U32.from_nat(q), 65536) && (_ && True{})) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(q), 65536), True{}, page.small(q, lq)) : {(_ && True{}) == True{} : Bool}
  {==}

def told(+m: Mm.Buffers, +q: Nat, +lq: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, h: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m)) -> {Sure.Told(m) == True{} : Bool}:
  (+hsz, (r34, r35)) = h
  told.of(m, q, lq, r34, r35, Hs.buf.split(Mm.Buffers.at(m, 1), U32.mul(U32.from_nat(q), 16384), hsz))

def gift.paged(+m: Mm.Buffers, +big: Lo.Big(m), +q2: Nat, +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +p: U32, ep: {p == U32.from_nat(q2) : U32}) ->
  W.Put(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), 0, St.At(Nms.n17()), U32.from_nat(q2), 0, Sv.Spirv.with_control(Sv.Spirv.with_control(Mm.Buffers.with(m, 1, Mm.Buffer{U32.mul(p, 16384), tws, tcs}), 34, p), 35, 0)):
  +x = U32.from_nat(q2)
  %Equal.sym(U32, p, x, ep) : W.Put(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), 0, St.At(Nms.n17()), x, 0, Sv.Spirv.with_control(Sv.Spirv.with_control(Mm.Buffers.with(m, 1, Mm.Buffer{U32.mul(_, 16384), tws, tcs}), 34, _), 35, 0))
  +mr = Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs)
  +g = Lo.big.move(m, mr, big, Hs.resize.size.other(m, 1, 0, U32.mul(U32.from_nat(q2), 16384), tws, tcs, {==}))
  +w1 = Lo.wrote(mr, 34, x, g, {==})
  +m1 = Sv.Spirv.with_control(mr, 34, x)
  +w2 = Lo.wrote(m1, 35, 0, Lo.big.move(mr, m1, g, W.size(mr, 0, 34, x, m1, 0, w1)), {==})
  +u = Sv.Spirv.with_control(m1, 35, 0)
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(mr, 0, 34, x), Some{m1}, w1) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, +c => Me.Write(c, 0, U32.add(34, 1), 0)) == Some{u} : Maybe<&2, Mm.Buffers>}
  w2

def gift.at(+m: Mm.Buffers, +big: Lo.Big(m), +q: Nat, +g: Nat, +most: U32, +fq: {N.fits(Nms.n16(), q) == True{} : Bool},
  h: Sigma<&2, &2, Tr.Tree<Word(Nms.n32())>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m, 1) == Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}>>,
  k: Sigma<&2, &2, Nat, q2 => K.P2({Sv.Spirv.grown(Some{g}, U32.from_nat(q), U32.from_nat(0n), Md.Cap(most)) == U32.from_nat(q2) : U32}, K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>) ->
  Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), Gift(m, Sure.Given.at(Mm.Buffers.at(m, 1), m, g, most), q, q2))>:
  (+tws, (+tcs, +hat)) = h
  (+q2, (+eg, gr)) = k
  (q2, (gr, Inr{(tws, (tcs, (hat,
    (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 1), Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}}, hat) : W.Put(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), 0, St.At(Nms.n17()), U32.from_nat(q2), 0, Sure.Given.at(_, m, g, most));
     gift.paged(m, big, q2, tws, tcs, Sv.Spirv.grown(Some{g}, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), 0, Md.Cap(most)),
       (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), div.mul.page(q, fq)) : {Sv.Spirv.grown(Some{g}, _, 0, Md.Cap(most)) == U32.from_nat(q2) : U32}; eg))))))}))

def gift.if(b: Bool, +m: Mm.Buffers, +big: Lo.Big(m), +q: Nat, +g: Nat, +most: U32, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}) ->
  Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), Gift(m, Sure.Given.if(b, m, g, most), q, q2))>:
  match b:
    case False{}:
      (q, ((K.le.refl(q), (hqm, hlt_q)), Inl{({==}, {==})}))
    case True{}:
      gift.at(m, big, q, g, most, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q)), Hs.buf.split(Mm.Buffers.at(m, 1), U32.mul(U32.from_nat(q), 16384), hsz), grown.bounds(Some{g}, q, 0n, Md.Cap(most), hmost, hqm, {==}))

# what the turn finds
def gift.more(+m: Mm.Buffers, +u: Mm.Buffers, +big: Lo.Big(m), +q: Nat, +most: U32, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, mo: Ac.More(m, u, most)) ->
  Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), Gift(m, u, q, q2))>:
  match mo:
    case Inl{e}:
      (q, ((K.le.refl(q), (hqm, hlt_q)), Inl{(e, {==})}))
    case Inr{Tuple{+g, +e}}:
      %Equal.sym(Mm.Buffers, u, Sure.Given(m, g, most), e) : Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), Gift(m, _, q, q2))>
      gift.if(Bool.not(Nat.is_eq(g, 0n)), m, big, q, g, most, hmost, hqm, hlt_q, hsz)

# another word stays
def gift.hold(+m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat, +j: Nat, +lo: U32, +hi: U32, +hf: {N.fits(Nms.n31(), j) == True{} : Bool}, +ne: {Nat.is_eq(j, Nms.n17()) == False{} : Bool}, g: Gift(m, u, q, q2), h: W.Holds(m, 0, St.At(j), lo, hi)) -> W.Holds(u, 0, St.At(j), lo, hi):
  match g:
    case Inl{Tuple{+e, _}}:
      %Equal.sym(Mm.Buffers, u, m, e) : W.Holds(_, 0, St.At(j), lo, hi)
      h
    case Inr{Tuple{+tws, Tuple{+tcs, Tuple{_, +p}}}}:
      holds.put.ctl.other(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), Nms.n17(), U32.from_nat(q2), 0, u, j, lo, hi, p, {==}, hf, ne, holds.resize.other(m, 1, 0, St.At(j), lo, hi, U32.mul(U32.from_nat(q2), 16384), tws, tcs, {==}, h))

# the program finds what it left there
def Found(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q2: Nat) -> Data:
  K.P2(Bl.Same3(m, u), K.P2(Bf.SameBuf2(m, u), K.P2({W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>}, K.P2(Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), K.P2(W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, u))))))

def gift.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +le_p: Li.Le(pg, q), +le_q: Li.Le(q, q2), +lt_q2: {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0),
  +tws: Tr.Tree<Word(Nms.n32())>, +tcs: Tr.Tree<Mm.Cell>, +hat: {Mm.Buffers.at(m, 1) == Some{Mm.Buffer{U32.mul(U32.from_nat(q), 16384), tws, tcs}} : Maybe<&2, Mm.Buffer>}, +p: W.Put(Hs.Resize(m, 1, U32.mul(U32.from_nat(q2), 16384), tws, tcs), 0, St.At(Nms.n17()), U32.from_nat(q2), 0, u),
  sp: K.P2(Aw.Calm(m, two), K.P2(Ov.Reads(m, 0, 5, 0), Gb.Mid(False{}, n, top, ws, gs, pg, vs, cs, bank, m)))) -> Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2):
  ((+big, (r0, (r1, r4))), (r5, mid)) = sp
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +st = Nat.add(t, fp)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +mr = Hs.Resize(m, 1, sz2, tws, tcs)
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +fq2 = Wr.lt.fits.of(Nms.n16(), q2, K.lt.le(q2, Q.times2(Nms.n16(), 1n), lt_q2))
  +hp0 = holds.resize.other(m, 1, 0, St.At(Nms.n16()), U32.from_nat(pg), 0, sz2, tws, tcs, {==}, gb.inv.holds_p(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hw, hi5))
  +res = gb.mid.setq(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, sz2, t, lv, mr, u, p, Hs.resize.size.same(m, 1, sz2, tws, tcs),
    ready.own(Re.Nums.has_host(n), hw, mr, 1, Nms.n16(), pg, q2, K.le.trans(pg, q, q2, le_p, le_q), lt_q2, Hs.resize.size.same(m, 1, sz2, tws, tcs), hp0), hgs, hvs, ht1, hsp,
    (Lo.big.move(m, mr, big, Hs.resize.size.other(m, 1, 0, sz2, tws, tcs, {==})),
      (Equal.trans(Maybe<&2, U32>, Me.Read(mr, 0, 0), Me.Read(m, 0, 0), Some{0}, Hs.resize.read.other(m, 1, 0, 0, sz2, tws, tcs, {==}), r0),
        (Equal.trans(Maybe<&2, U32>, Me.Read(mr, 0, 1), Me.Read(m, 0, 1), Some{0}, Hs.resize.read.other(m, 1, 0, 1, sz2, tws, tcs, {==}), r1),
          Equal.trans(Maybe<&2, U32>, Me.Read(mr, 3, 4), Me.Read(m, 3, 4), Some{two}, Hs.resize.read.other(m, 1, 3, 4, sz2, tws, tcs, {==}), r4)))),
    gb.mid.resize(False{}, n, top, ws, gs, pg, vs, cs, bank, m, U32.mul(U32.from_nat(q), 16384), sz2, tws, tcs, hat, mul16384.le(q, q2, le_q, fq2), mid),
    Equal.trans(Maybe<&2, U32>, Me.Read(mr, 0, 5), Me.Read(m, 0, 5), Some{0}, Hs.resize.read.other(m, 1, 0, 5, sz2, tws, tcs, {==}), r5),
    holds.resize.other(m, 1, 0, St.At(st), lv, 0, sz2, tws, tcs, {==}, hlt))
  (Bf.trans(3, u, mr, m, Bl.same3.put(mr, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, u, p, {==}), Hs.resize.at.other(m, 1, 3, sz2, tws, tcs, {==})),
    (Bf.same2.trans(m, mr, u, Hs.same2.resize(m, 1, U32.mul(U32.from_nat(q), 16384), sz2, tws, tcs, hat), Bf.same2.put(mr, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, u, p, {==})),
      (Equal.trans(Maybe<&2, U32>, W.Size(u, 2), W.Size(mr, 2), W.Size(m, 2), W.puts.size(mr, 0, St.At(Nms.n17()), U32.from_nat(q2), 0, u, 2, p), Hs.resize.size.other(m, 1, 2, sz2, tws, tcs, {==})), res)))

def gift.found(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat, +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +le_p: Li.Le(pg, q), gr: Grown(q, q2, most), +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), g: Gift(m, u, q, q2)) -> Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2):
  match gr g:
    case _ Inl{Tuple{+e, +eq}}:
      %Equal.sym(Mm.Buffers, u, m, e) : Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, _, q2)
      %Equal.sym(Nat, q2, q, eq) : Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, m, _)
      ({==}, (({==}, {==}), ({==}, (hi5, (hlt, hQ)))))
    case Tuple{+le, Tuple{_, +lt}} Inr{Tuple{+tws, Tuple{+tcs, Tuple{+hat, +p}}}}:
      gift.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q, q2, hw, hgs, hdt, ht_hi, hsp, le_p, le, lt, hi5, hlt, tws, tcs, hat, p, gb.inv5.split(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5))

# A turn that looks
# -----------------

# before the turn that looks the machine may wake; u: the buffers that it finds, with q2 pages
def Seen(+c: Md.Cfg, +m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat) -> Data:
  Sigma<&2, &2, List<&2, Lo.Low>, ws1 => Sigma<&2, &2, Mm.Buffers, m1 => K.P2(Lo.Lows(ws1, m, m1), Gift(m1, u, q, q2))>>

def Look(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Type:
  Sigma<&2, &1, Mm.Buffers, u => Sigma<&2, &1, Nat, q2 => Sigma<&2, &1, Nat, k => K.P2(K.P2(L.Le(k, 1n), Grown(q, q2, most)), K.P2(Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2), Seen(c, m, u, q, q2))) &
    Aw.Takes(Sure.Steps(k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most)>>>

def found.low(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +m: Mm.Buffers, +m1: Mm.Buffers, +u: Mm.Buffers, +q2: Nat, +ws1: List<&2, Lo.Low>, +lw: Lo.Lows(ws1, m, m1), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m1, u, q2)) -> Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2):
  (s3, (s2, (sz, rest))) = f
  (Bf.trans(3, u, m1, m, s3, Bl.same3.low(ws1, m, m1, lw)), (Bf.same2.trans(m, m1, u, Bf.same2.low(ws1, m, m1, lw), s2), (Equal.trans(Maybe<&2, U32>, W.Size(u, 2), W.Size(m1, 2), W.Size(m, 2), sz, Lo.size(ws1, m, m1, 2, lw)), rest)))

def calm.big(+m: Mm.Buffers, +two: U32, h: Aw.Calm(m, two)) -> Lo.Big(m):
  (g, _) = h
  g

def look.by(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +le_p: Li.Le(pg, q), +k: Nat, +hk: L.Le(k, 1n), +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +lw: Lo.Lows(ws1, m, m1), +hi1: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ1: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1), +u: Mm.Buffers,
  tk: Aw.Takes(Sure.Steps(k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most),
  g: Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), Gift(m1, u, q, q2))>) -> Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, (+gr, +gi)) = g
  +f = gift.found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m1, u, q, q2, most, hw, hgs, hdt, ht_hi, hsp, le_p, gr, hi1, hlt1, hQ1, gi)
  (u, (q2, (k, (((hk, gr), (found.low(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, m1, u, q2, ws1, lw, f), (ws1, (m1, (lw, gi))))), tk))))

def look.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +k: Nat, +hk: L.Le(k, 1n), +m1: Mm.Buffers, +ws1: List<&2, Lo.Low>, +lw: Lo.Lows(ws1, m, m1), +hi1: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ1: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1), +left: U32, +b: Nat, +ts: List<&2, Sv.Spirv.Round>,
  h: Aw.Looked(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, b, ts, gs_h, xs, qs, most)) -> Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+u, (mo, (_, tk))) = h
  look.by(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, le_p, k, hk, m1, ws1, lw, hi1, hlt1, hQ1, u, tk,
    gift.more(m1, u, calm.big(m1, two, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), Ov.Reads(m1, 0, 5, 0), hi1))), q, most, hmost, hqm, hlt_q,
      K.p2.fst({W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ1), mo))

def look.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m),
  woke: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Sp.Streams{gs_h, xs, qs}, most)) -> Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +hvs = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +hroom = Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi)
  +hfit = Fr.room.fits(m, top, Nat.add(t, fp), hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, t, hsp, ht1)))
  +ge6 = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(Fr.Depth(cs), top, bank), Unit{}), {==})
  +hQ1 = holdsQ.low(U32.mul(U32.from_nat(q), 16384), ws1, m, m1, 1, Nms.n17(), q, lw, {==}, {==}, hQ)
  look.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, k, hk, m1, ws1, lw,
    (Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi), r5_1), holds.low.ctl(ws1, m, m1, Nat.add(t, fp), lv, 0, lw, ge6, hfit, hlt), hQ1, left, b, ts,
    Aw.looks(Sure.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, m1, b, ts, gs_h, xs, qs, most, hup, told(m1, q, hlt_q, hQ1)))

# LEMMA: a turn that looks finds the state as it was, with the pages that there were or more
def look(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most):
  (+hi, r5) = hi5
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  look.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi, hlt, hQ,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs, most, Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), r5,
      Fr.fp.ne0(m, Fr.Depth(cs), top, bank, Sp.inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), hsp, htop), hat))

# it compares
def gift.lt.at(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Grown(q, q2, most), sn: Seen(c, m, u, q, q2),
  tk: Aw.Takes(Sure.Steps(k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3, (+s2, (+sz, (+hi, (+hl, +hQ))))) = f
  +pc2 = Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off)
  (q2, (gr, (1n+k, (u, (hk, (s3, (s2, (hi, (((hl, hQ), sz),
    %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) : Aw.At(_, u, pc2, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs);
        tk(False{})(pc2)(U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(u)(lt.turn.q(False{}, neg, U32.from_nat(q2), lv, off, 0, u, two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, fins(u)(q2)(s3)(K.p2.snd({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ))(hl)))(Unit{}))))))))))

def gift.lt.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0), h: Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.lt.at(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, neg, off, fins, u, q2, k, hk, gr, sn, tk, f)

def gift.lt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), +neg: Bool, +off: U32, fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), Ts.Test(1, neg), 0, off, U32.from_nat(q2), 0, lv, 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(U32.from_nat(q2), lv), pc, off), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.lt.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, neg, off, fins, look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

# it subtracts
def gift.sub.at(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Grown(q, q2, most), sn: Seen(c, m, u, q, q2),
  tk: Aw.Takes(Sure.Steps(k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3, (+s2, (+sz, (+hi, (+hl, +hQ))))) = f
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +st = Nat.add(t, fp)
  +st1 = Nat.add(1n+t, fp)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht1_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hdt, Unit{}), {==})
  +hr1 = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u, hi)
  +end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, t, hsp, ht1)) : Li.Le(1n+st, Fr.Frame.end(top))}
  +end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
  +diff = U32.sub(lv, U32.from_nat(q2))
  step.sub.put(False{}, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1n+t, lv, U32.from_nat(q2), u, pc, acc, (hgs, (ht1_lo, (ht_hi, hsp))), hi, fins(u)(q2)(s3)(K.p2.snd({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ))(hl),
    Fr.room.can(u, top, st1, diff, 0, hr1, end_t1), Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>,
    +m2 => +s3_2 => +s2_2 => +hi2 => +hp => turn =>
      +all = sub.q.holds(U32.mul(U32.from_nat(q2), 16384), u, u, st, st1, lv, diff, m2, 1, Nms.n17(), q2, Fr.room.fits(u, top, st, hr1, end_t), Fr.room.fits(u, top, st1, hr1, end_t1), {==},
        K.lt.ne(st, st1, K.le.lt(st, st1, K.le.refl(1n+st))), ne.below64(Nms.n17(), 1n+t, fp, {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank)), hl, hQ, same_sizes.refl(u), hp)
      (q2, (gr, (1n+k, (m2, (hk, (Bf.trans(3, m2, u, m, s3_2, s3), (Bf.same2.trans(m, u, m2, s2, s2_2), (hi2,
        ((K.p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), diff, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), SameSizes(u, m2), all), Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(u, 2), W.Size(m, 2), same_sizes.e2(u, m2, K.p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), diff, 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), SameSizes(u, m2), all)), sz)),
        %Equal.sym(Md.Cfg, Sure.Steps(1n+k, c, most), Sure.Step(Sure.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) : Aw.At(_, m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs);
        tk(False{})(U32.add(pc, 4))(U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)))(U32.from_nat(Fr.Depth(cs)))(acc)(m2)(turn)(Unit{})))))))))))

def gift.sub.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0), h: Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.sub.at(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, fins, u, q2, k, hk, gr, sn, tk, f)

def gift.sub(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fins: @+u: Mm.Buffers -> @+q2: Nat -> Bl.Same3(m, u) -> W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0) -> W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0) -> Pa.step_Ins(two, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q2), 0),
  hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(lv, U32.from_nat(q2)), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.sub.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, fins, look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

# The answer to any number of pages: a program that finds more pages than it computed with may ask for a number below 0
def grown.big(+k: Nat, +q: Nat, +need: U32, +most: U32, +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(most)), +big: {Nat.is_lt(U32.to_nat(need), Nms.n65536()) == False{} : Bool}) ->
  {Sv.Spirv.grown(Some{k}, U32.from_nat(q), need, most) == U32.from_nat(q) : U32}:
  +m_n = U32.to_nat(most)
  +rm = Nat.sub(m_n, q)
  +esub : {Nat.add(rm, q) == m_n : Nat} = nat.sub.add(m_n, q, hqm)
  +le_rm : Li.Le(rm, m_n) = (%esub : Li.Le(rm, _); Li.le([rm, q], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}))
  +fm = N.fits.more(Nms.n16(), Nms.n16(), m_n, Wr.lt.fits.of(Nms.n16(), m_n, K.lt.le(m_n, Q.times2(Nms.n16(), 1n), hmost)))
  +eroom : {U32.sub(most, U32.from_nat(q)) == U32.from_nat(rm) : U32} = (%Na.from.to(most) : {U32.sub(_, U32.from_nat(q)) == U32.from_nat(rm) : U32}; u32.sub.nat(m_n, q, hqm))
  +small : {U32.is_lt(U32.sub(most, U32.from_nat(q)), need) == True{} : Bool} =
    (%Equal.sym(U32, U32.sub(most, U32.from_nat(q)), U32.from_nat(rm), eroom) : {U32.is_lt(_, need) == True{} : Bool};
     Equal.trans(Bool, U32.is_lt(U32.from_nat(rm), need), Nat.is_lt(U32.to_nat(U32.from_nat(rm)), U32.to_nat(need)), True{}, Na.lt.to(U32.from_nat(rm), need),
       (%Equal.sym(Nat, U32.to_nat(U32.from_nat(rm)), rm, nat.to_nat.from(rm, N.fits.le(Nms.n32(), rm, m_n, le_rm, fm))) : {Nat.is_lt(_, U32.to_nat(need)) == True{} : Bool};
        K.le.lt(rm, U32.to_nat(need), K.le.trans(1n+rm, 1n+m_n, U32.to_nat(need), le_rm, K.le.trans(1n+m_n, Nms.n65536(), U32.to_nat(need), K.lt.le(m_n, Nms.n65536(), hmost), K.lt.not(U32.to_nat(need), Nms.n65536(), big)))))))
  %Equal.sym(Bool, U32.is_le(U32.from_nat(q), most), True{}, u32.le.most(q, most, hmost, hqm)) :
    {Bool.pick(U32, _, Bool.pick(U32, U32.is_lt(U32.sub(most, U32.from_nat(q)), need), U32.from_nat(q), U32.add(U32.from_nat(q), U32.add(need, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), need))))))), U32.from_nat(q)) == U32.from_nat(q) : U32}
  %Equal.sym(Bool, U32.is_lt(U32.sub(most, U32.from_nat(q)), need), True{}, small) :
    {Bool.pick(U32, _, U32.from_nat(q), U32.add(U32.from_nat(q), U32.add(need, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), need))))))) == U32.from_nat(q) : U32}
  {==}

def grown.any(ans: Maybe<&2, Nat>, +q: Nat, +need: U32, +most: U32, +hmost: {Nat.is_lt(U32.to_nat(most), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(most)), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool},
  b: Bool, +e: {Nat.is_lt(U32.to_nat(need), Nms.n65536()) == b : Bool}) -> Sigma<&2, &2, Nat, q2 => K.P2({Sv.Spirv.grown(ans, U32.from_nat(q), need, most) == U32.from_nat(q2) : U32}, K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>:
  match ans b e:
    case +a True{} e0:
      %Na.from.to(need) : Sigma<&2, &2, Nat, q2 => K.P2({Sv.Spirv.grown(a, U32.from_nat(q), _, most) == U32.from_nat(q2) : U32}, K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool})))>
      grown.bounds(a, q, U32.to_nat(need), most, hmost, hqm, e0)
    case None{} False{} _:
      (q, ({==}, (K.le.refl(q), (hqm, hlt_q))))
    case Some{+k} False{} e0:
      (q, (grown.big(k, q, need, most, hmost, hqm, e0), (K.le.refl(q), (hqm, hlt_q))))

# the machine asks
def ask.turn(+need: U32, +u: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +ins: Pa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0),
  +hw1: {Me.Write(u, 0, 3, 1) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hw2: {Me.Write(m2, 0, 4, need) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw3: {Me.Write(m3, 0, 0, 4) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  Pa.step_Turns(two, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, m4):
  Pa.does_none(70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, 4, 1, 0, fp, m4, ins, Pa.changes_host(two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, m2, m3, m4, hw1, hw2, hw3), ({==}, {==}))

# it does not read how many pages there are
def ask.turn.dry(+need: U32, +u: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +ins: Aa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0),
  +hw1: {Me.Write(u, 0, 3, 1) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hw2: {Me.Write(m2, 0, 4, need) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw3: {Me.Write(m3, 0, 0, 4) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  Aa.step_Turns(two, pc, fp, alt, sp, acc, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, m4):
  Aa.does_none(70, two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, True{}, U32.add(pc, 4), fp, alt, sp, acc, 4, 1, 0, fp, m4, ins, Aa.changes_host(two, pc, fp, alt, sp, acc, 0, 4, 1, 0, need, 0, u, m2, m3, m4, hw1, hw2, hw3), ({==}, {==}))

def ask.served(+c: Md.Cfg, +u: Mm.Buffers, +k: Nat, +hk: L.Le(k, 1n), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +need: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  tk: Aw.Takes(Sure.Steps(k, c, most), two, pc, fp, alt, sp, acc, u, gs_h, xs, qs, most), +ins: K.P2(Pa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0)), +r5_1: Ov.Reads(u, 0, 5, 0), h: Aw.Calm(u, two), +nz: Ov.Yes(U32.is_ne(fp, 0))) ->
  Hs.HostServed(c, u, pc, fp, alt, sp, two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most):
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
  Hs.host.serve.over(c, u, u, Nil{}, k, pc, fp, alt, sp, two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most, hk, {==}, m4, l14, g4, one4, r5_4, r4_4, r0_4, r3_4, r4c_4,
    tk(True{})(U32.add(pc, 4))(fp)(alt)(sp)(acc)(m4)(ask.turn(need, u, two, pc, fp, alt, sp, acc, m2, m3, m4, K.p2.fst(Pa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0), ins), hw1, hw2, hw3))(ask.turn.dry(need, u, two, pc, fp, alt, sp, acc, m2, m3, m4, K.p2.snd(Pa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, u, pc, fp, 70, 0, 4, 1, 0, need, 0), ins), hw1, hw2, hw3)))

def step.from(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +bound: Nat, +t: Nat, +lv: U32, +q3: Nat, +c: Md.Cfg, +m: Mm.Buffers, +u: Mm.Buffers, +pc2: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +s3: Bl.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  st: StepP(bound, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, u, pc2, acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(u, 2) : Maybe<&2, U32>}))) -> StepP(bound, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, pc2, acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (+k, (+m2, (hk, (s3_2, (s2_2, (hi, ((hp, sz2), hat))))))) = st
  (k, (m2, (hk, (Bf.trans(3, m2, u, m, s3_2, s3), (Bf.same2.trans(m, u, m2, s2, s2_2), (hi, ((hp, Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(u, 2), W.Size(m, 2), sz2, sz)), hat)))))))

def gift.served(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +need: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +le_p: Li.Le(pg, q), fq: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2),
  +u: Mm.Buffers, +q2: Nat, gr: Grown(q, q2, most), +s3: Bl.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>}, +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), hl: W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, u),
  hs: Hs.HostServed(c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most), sp: K.P2(Aw.Calm(u, two), K.P2(Ov.Reads(u, 0, 5, 0), Gb.Mid(False{}, n, top, ws, gs, pg, vs, cs, bank, u))),
  g: Sigma<&2, &2, Nat, q3 => K.P2({Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q2), need, Md.Cap(most)) == U32.from_nat(q3) : U32}, K.P2(Li.Le(q2, q3), K.P2(Li.Le(q3, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q3, Nms.n65536()) == True{} : Bool})))>) -> Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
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
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q2), 16384), 16384), U32.from_nat(q2), div.mul.page(q2, fq2)) : {U32.from_nat(q3) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, need, Md.Cap(most)) : U32};
     Equal.sym(U32, Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q2), need, Md.Cap(most)), U32.from_nat(q3), eg))
  +nz = Fr.fp.ne0(u, Fr.Depth(cs), top, bank, gb.mid.room(False{}, n, top, ws, gs, pg, vs, cs, bank, u, mid), hsp, htop)
  (q3, ((K.le.trans(q, q2, q3, le, le3), (hm3, lt3)),
    step.from(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, 5n, t, lv, q3, c, m, u, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, s3, s2, sz,
      step.host.grow.gen.of(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q2, q3, t, lv, De.Pack(58, 3, 1, 0), 2, c, u, pc, acc, Sp.Streams{gs_h, xs, qs}, most, le_p2, le3, lt3, mul16384.le(q2, q3, le3, fq3), hw, hgs, hvs, ht1, hsp,
        gb.inv.holds_p(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, u, hw, hi5), mid, hl, +m1 => s3_1 => r4 => r5 => fq(m1)(Bf.trans(3, m1, u, m, s3_1, s3))(q3)(r4)(r5),
        serve.grow.con(c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 1, need, U32.mul(U32.from_nat(q2), 16384), U32.from_nat(q3), Sp.Streams{gs_h, xs, qs}, most, hm, {==}, {==}, {==}, K.p2.fst({W.Size(u, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(u, 0, St.At(Nms.n17()), U32.from_nat(q2), 0), hQ), eq, nz, hs)))))

def seen.hold(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +c: Md.Cfg, +m: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +q2: Nat, +need: U32, +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hr: Fr.Room(m, top), sn: Seen(c, m, u, q, q2), h: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0)) -> W.Holds(u, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0):
  (+ws1, (+m1, (+lw, gi))) = sn
  +fp = Fr.Fp(Fr.Depth(cs), top, bank)
  +hf = Fr.room.fits(m, top, Nat.add(1n+t, fp), hr, (%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(Fr.Depth(cs), top, bank, 1n+t, hsp, ht_hi)))
  +ge6 = Li.le([t, fp], [Li.Two{Li.E.k{Nms.n64()}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (Fr.fp.ge64(Fr.Depth(cs), top, bank), Unit{}), {==})
  gift.hold(m1, u, q, q2, Nat.add(1n+t, fp), need, 0, hf, Equal.trans(Bool, Nat.is_eq(Nat.add(1n+t, fp), Nms.n17()), Nat.is_eq(Nms.n17(), Nat.add(1n+t, fp)), False{}, Q.neq.sym(Nat.add(1n+t, fp), Nms.n17()), ne.below64(Nms.n17(), 1n+t, fp, {==}, Fr.fp.ge64(Fr.Depth(cs), top, bank))), gi,
    holds.low.ctl(ws1, m, m1, Nat.add(1n+t, fp), need, 0, lw, ge6, hf, h))

def gift.ask.on(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +need: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fq: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2),
  +u: Mm.Buffers, +q2: Nat, +gr: Grown(q, q2, most), +s3: Bl.Same3(m, u), +s2: Bf.SameBuf2(m, u), +sz: {W.Size(u, 2) == W.Size(m, 2) : Maybe<&2, U32>}, +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), hl: W.Holds(u, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, u),
  hs: Hs.HostServed(c, u, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, 4, 1, need, Sp.Streams{gs_h, xs, qs}, most)) -> Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  +g2 = K.p2.snd(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}), gr)
  gift.served(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, need, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, le_p, fq, u, q2, gr, s3, s2, sz, hi5, hl, hQ, hs, gb.inv5.split(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, u, hi5),
    grown.any(Sv.Spirv.answer(gs_h), q2, need, Md.Cap(most), hmost, K.p2.fst(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, g2), K.p2.snd(Li.Le(q2, U32.to_nat(Md.Cap(most))), {Nat.is_lt(q2, Nms.n65536()) == True{} : Bool}, g2),
      Nat.is_lt(U32.to_nat(need), Nms.n65536()), {==}))

def gift.ask.at(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +need: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fh: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Pa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hr: Fr.Room(m, top), hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), +u: Mm.Buffers, +q2: Nat, +k: Nat, +hk: L.Le(k, 1n), +gr: Grown(q, q2, most), sn: Seen(c, m, u, q, q2),
  tk: Aw.Takes(Sure.Steps(k, c, most), two, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), acc, u, gs_h, xs, qs, most), f: Found(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, m, u, q2)) -> Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+s3, (+s2, (+sz, (+hi, (+hl, +hQ))))) = f
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  gift.ask.on(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, need, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, le_p, fq, u, q2, gr, s3, s2, sz, hi, hl, hQ,
    ask.served(c, u, k, hk, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, need, gs_h, xs, qs, most, tk, fh(u)(s3)(seen.hold(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, c, m, u, q, q2, need, ht_hi, hsp, hr, sn, hneed)),
      K.p2.snd(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), Ov.Reads(u, 0, 5, 0), hi), Sp.inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, u), Ov.Reads(u, 0, 5, 0), hi)), Fr.fp.ne0(m, Fr.Depth(cs), top, bank, hr, hsp, htop)))

def gift.ask.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +need: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), fh: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Pa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hr: Fr.Room(m, top), hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), h: Look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most)) -> Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  (+u, (+q2, (+k, (((+hk, +gr), (+f, +sn)), tk)))) = h
  gift.ask.at(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, need, hm, hmost, le_p, fh, fq, hr, hneed, u, q2, k, hk, gr, sn, tk, f)

def gift.ask(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +t: Nat, +lv: U32, +q: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q), +need: U32, fh: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0) -> K.P2(Pa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0), Aa.step_Ins(two, m1, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 70, 0, 4, 1, 0, need, 0)), fq: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+q3: Nat -> Ov.Reads(m1, 0, 4, U32.from_nat(q3)) -> Ov.Reads(m1, 0, 5, 0) -> An.step_Ins(two, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), 58, 0, 17, U32.from_nat(q3), 0, De.Pack(58, 3, 1, 0), 2), +hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), lv, 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>:
  gift.ask.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, need, hm, hmost, le_p, fh, fq, inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5), hneed, look(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, lv, q, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hlt_q, le_p, hi5, hlt, hQ, hat))

# The end of the growth, from any place on its way on: grew, whether the program got the pages; asked, whether it took an answer
def Res(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +bound: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Bool, grew => Sigma<&2, &2, Bool, asked => K.P2(Bool.pick(Data, grew, Li.Le(sum, U32.to_nat(Md.Cap(most))), Unit),
    StepP(bound, n, top, two, Bool.pick(Nt.State, grew, Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>>

def res.lift(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +b1: Nat, +b2: Nat, +bt: Nat, +hle: Li.Le(Nat.add(b1, b2), bt), +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +k1: Nat, +m1: Mm.Buffers, +hk1: L.Le(k1, b1), +s3: Bl.Same3(m, m1), +s2: Bf.SameBuf2(m, m1), +sz: {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  r: Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b2, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, bt, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  +s2_ = Bool.pick(Nt.State, grew, Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok})
  +vs2 = Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{}))
  +io2 : Sp.Streams = Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}
  (grew, (asked, (le, step.weaken(Nat.add(b1, b2), bt, n, top, two, s2_, vs2, cs, bank, c, m, U32.add(pc, 48), acc, io2, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), hle,
    step.mapP(Nat.add(b1, b2), n, top, two, s2_, vs2, cs, bank, c, m, U32.add(pc, 48), acc, io2, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}), m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
      +m2 => +h => (K.p2.fst(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, h), Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), K.p2.snd(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, h), sz)),
      step.trans.fin(b1, b2, n, top, two, s2_, vs2, cs, bank, c, m, m1, k1, U32.add(pc, 48), acc, io2, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}), hk1, s3, s2, st))))))

# there are enough pages
def stage.yes(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), +le_sum: Li.Le(sum, q), hat: Aw.At(c, m, pc.step(8n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hpv_lt = K.le.lt(pg, Nms.n65536(), K.le.trans(1n+pg, 1n+q, Nms.n65536(), le_p, K.lt.le(q, Nms.n65536(), hlt_q)))
  +hpv_fit = N.fits.more(Nms.n16(), Nms.n16(), pg, Wr.lt.fits.of(Nms.n16(), pg, K.lt.le(pg, Q.times2(Nms.n16(), 1n), hpv_lt)))
  +hb7 = tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  (True{}, (asked, (K.le.trans(sum, q, U32.to_nat(Md.Cap(most)), le_sum, hqm),
    step.mapP(6n, n, top, two, Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => SameSizes(m, m2), m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), +m2 => +ss => ((q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, same_sizes.e1(m, m2, ss), K.p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ)), (hlt_q, bound.own(most, hm, q, hqm)))), same_sizes.e2(m, m2, ss)),
      step.pc(6n, n, top, two, Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => SameSizes(m, m2), epc_end,
        exec.yes.gen(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c, m, pc.step(8n, pc), U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, Unit{}, le_sum, hlt_q, hpv_fit, hw, hgs, hdt, ht1, hsp, hlt, hQ, hi5, hb8, hat))))))

# or not
def stage.no(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), hat: Aw.At(c, m, pc.step(11n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  +hvs1 = Li.le([Nv.Wds.length(vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hb7 = tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = tail.s711(16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  (False{}, (asked, (Unit{}, step.weaken(2n, 6n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
    step.mapP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => SameSizes(m, m2), m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), +m2 => +ss => ((q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, same_sizes.e1(m, m2, ss), K.p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(Nms.n17()), U32.from_nat(q), 0), hQ)), (hlt_q, bound.own(most, hm, q, hqm)))), same_sizes.e2(m, m2, ss)),
      step.pc(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(12n, pc), U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => SameSizes(m, m2), pc.step.add(12n, pc),
        exec.no(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, rxs, c, m, pc.step(11n, pc), U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0), 0), 0), 0), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, (hgs, (hvs1, hsp)), hi5, hb11, hat)))))))

def enough(+q: Nat, +sum: Nat, +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, e: {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == False{} : Bool}) -> Li.Le(sum, q):
  +fq = N.fits.more(Nms.n16(), Nms.n16(), q, Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), hlt_q)))
  +fs = N.fits.more(Nms.n16(), Nms.n16(), sum, Wr.lt.fits.of(Nms.n16(), sum, K.lt.le(sum, Q.times2(Nms.n16(), 1n), hsum)))
  K.lt.not(q, sum, Equal.trans(Bool, Nat.is_lt(q, sum), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), False{}, Equal.sym(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), u32.lt.nat(q, sum, fq, fs)), e))

# the last comparison
def stage.last.at(b: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), +e: {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == b : Bool}, hat: Aw.At(c, m, Ts.Next(True{}, b, pc.step(7n, pc), 16), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, c, m, pc, acc, gs_h, xs, qs, most):
  match b e hat:
    case True{} _ hat0:
      stage.no(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, (%pc.jump(7n, 11n, Nms.n16(), pc, {==}) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs); hat0))
    case False{} +e0 hat0:
      stage.yes(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, enough(q, sum, hlt_q, hsum, e0), hat0)

def stage.last.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc.step(7n, pc), 16), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 8n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 6n, 8n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.last.at(U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3, hb3), {==}, hat1))

def stage.last(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +asked: Bool, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), hat: Aw.At(c, m, pc.step(7n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 8n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  +hb7 = tail.s37(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc3, hb3)
  stage.last.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, asked, q, le_p, hb3,
    gift.lt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, pc.step(7n, pc), acc, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, True{}, 16,
      +u => +q2 => +s3 => hq => hl => dec.ins7.q(two, False{}, n, top, cs, bank, U32.from_nat(q2), Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, pc.step(7n, pc), U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), okt, Bl.block.same3(GrowTail7(16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, pc.step(7n, pc), U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), s3, hb7), hq, hl),
      hi5, hlt, hQ, hat))

def stage.ask.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q3 => K.P2(Grown(q, q3, most), StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc.step(5n, pc), 4), 4), acc, Sp.Streams{Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q3), 16384), 1, Nms.n17(), q3, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 13n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 5n, 8n, 13n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.last(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, True{}, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3, hb3), hat1))

# the program asks for need pages, whatever number that is
def stage.ask(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +need: U32, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), +hneed: W.Holds(m, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), need, 0), hat: Aw.At(c, m, pc.step(5n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 13n, c, m, pc, acc, gs_h, xs, qs, most):
  +hb5 = tail.any45(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc.step(4n, pc), U32.add(kc3, 0), tail.any34(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc.step(3n, pc), kc3, hb3))
  +hb6 = tail.any56(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), hb5)
  +hroom = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, 1n+t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht_hi)
  stage.ask.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.ask(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, pc.step(5n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, need,
      +u => +s3 => hn => dec.ins5.both(two, n, top, cs, bank, 1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, need, u, pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), okt, Bl.block.same3(GrowTail5(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, pc.step(5n, pc), U32.add(U32.add(kc3, 0), 0), s3, hb5), hn),
      +u => +s3 => +q3 => r4 => r5 => dec.ins6(two, n, top, cs, bank, 16, 17, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(q3), u, pc.step(6n, pc), U32.add(U32.add(U32.add(kc3, 0), 0), 2), Bl.block.same3(GrowTail6(16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, pc.step(6n, pc), U32.add(U32.add(U32.add(kc3, 0), 0), 2), s3, hb6), r4, r5),
      hneed, hi5, hlt, hQ, hat))

def stage.sub.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc.step(4n, pc), 4), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.sub(U32.from_nat(sum), U32.from_nat(q2)), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2))), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, (+hn1, +hQ1)), +sz), hat1))))))))) = r
  res.lift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 13n, 15n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.ask(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, U32.sub(U32.from_nat(sum), U32.from_nat(q2)), q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3, hb3), hn1, hat1))

def stage.sub(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), hat: Aw.At(c, m, pc.step(4n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  +hb4 = tail.any34(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc.step(3n, pc), kc3, hb3)
  stage.sub.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.sub(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, pc.step(4n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p,
      +u => +q2 => +s3 => hq => hl => dec.ins4.q(two, False{}, n, top, cs, bank, q2, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, pc.step(4n, pc), U32.add(kc3, 0), okt, Bl.block.same3(GrowTail4(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, pc.step(4n, pc), U32.add(kc3, 0), s3, hb4), hl, hq),
      hi5, hlt, hQ, hat))

def res.more(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +b1: Nat, +b2: Nat, +hle: Li.Le(b1, b2), +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, r: Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b1, c, m, pc, acc, gs_h, xs, qs, most)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, b2, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  (grew, (asked, (le, step.weaken(b1, b2, n, top, two, Bool.pick(Nt.State, grew, Gb.st(False{}, ws, gs, pg, cap, ok, sum), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), hle, st))))

def stage.first.at(b: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), +e: {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == b : Bool}, hat: Aw.At(c, m, Ts.Next(False{}, b, pc.step(3n, pc), 20), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 15n, c, m, pc, acc, gs_h, xs, qs, most):
  match b e hat:
    case True{} _ hat0:
      stage.sub(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, hat0)
    case False{} +e0 hat0:
      res.more(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, 15n, {==}, c, m, pc, acc, gs_h, xs, qs, most, stage.yes(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, False{}, q, hqm, hlt_q, le_p, hi5, hlt, hQ, hb3, enough(q, sum, hlt_q, hsum, e0), (%pc.jump(3n, 8n, Nms.n20(), pc, {==}) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs); hat0)))

def stage.first.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), r: Sigma<&2, &2, Nat, q2 => K.P2(Grown(q, q2, most), StepP(2n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc.step(3n, pc), 20), acc, Sp.Streams{gs_h, xs, qs}, most, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q2), 16384), 1, Nms.n17(), q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))>) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 17n, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, ((+le, (+hm2, +lt2)), (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +sz), hat1))))))))) = r
  res.lift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 2n, 15n, 17n, {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.first.at(U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q2, hm2, lt2, K.le.trans(pg, q, q2, le_p, le), hi1, hl1, hQ1, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3, hb3), {==}, hat1))

def stage.first(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +le_p: Li.Le(pg, q),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), hat: Aw.At(c, m, pc.step(3n, pc), U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs)) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 17n, c, m, pc, acc, gs_h, xs, qs, most):
  +hroom = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi5)
  +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +okt = Ms.local.loads(m, top, two, Fr.Depth(cs), bank, t, Sp.inv.r4(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, K.p2.fst(Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0), hi5)), hroom, hsp, ht1)
  stage.first.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, c, m, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, le_p, hb3,
    gift.lt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, t, U32.from_nat(sum), q, c, m, pc.step(3n, pc), acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hqm, hlt_q, le_p, False{}, 20,
      +u => +q2 => +s3 => hq => hl => dec.ins3.q(two, False{}, n, top, cs, bank, q2, Nv.Wds.length(vs), t, rc, rxs, U32.from_nat(sum), u, pc.step(3n, pc), kc3, okt, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, u, pc.step(3n, pc), kc3, s3, hb3), hq, hl),
      hi5, hlt, hQ, hat))

def stage.all.go(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +sum: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>, +kc3: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool}, +hsum: {Nat.is_lt(sum, Nms.n65536()) == True{} : Bool}, +q: Nat, +le_p: Li.Le(pg, q), +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hb3: Bl.Block(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, pc.step(3n, pc), kc3), r: StepP(6n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, pc.step(3n, pc), acc, Sp.Streams{gs_h, xs, qs}, most, m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(Fr.Depth(cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m1)), SameSizes(m, m1)))) -> Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, Nms.n23(), c, m, pc, acc, gs_h, xs, qs, most):
  (+k1, (+m1, (+hk1, (+s3, (+s2, (+hi1, (((+hl1, +hQ1), +ss), hat1))))))) = r
  +sz = same_sizes.e2(m, m1, ss)
  res.lift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, 6n, 17n, Nms.n23(), {==}, c, m, pc, acc, gs_h, xs, qs, most, k1, m1, hk1, s3, s2, sz, 
    stage.first(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, kc3, Sure.Steps(k1, c, most), m1, pc, acc, gs_h, xs, qs, most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, hsum, q, hqm, hlt_q, le_p, hi1, hl1, hQ1, Bl.block.same3(GrowTail3(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3, hb3), hat1))

def gift.kept(asked: Bool, +gs_h: List<&2, Maybe<&2, Nat>>) -> GrantsKept(gs_h, Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h)):
  match asked:
    case True{}:
      grants.kept.rest(gs_h)
    case False{}:
      grants.kept.same(gs_h)

def gift.most(grew: Bool, +pg: Nat, +xv: Nat, +most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, h: Bool.pick(Data, grew, Li.Le(Nat.add(pg, xv), U32.to_nat(Md.Cap(most))), Unit)) -> Bool.pick(Data, grew, Li.Le(Nat.add(xv, pg), Md.Max(most)), Unit):
  match grew h:
    case True{} h0:
      %Md.max.host(most, hm) : Li.Le(Nat.add(xv, pg), _)
      %K.add.comm(pg, xv) : Li.Le(_, U32.to_nat(Md.Cap(most)))
      h0
    case False{} _:
      Unit{}

def gift.result(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32, +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, r: Res(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nat.add(pg, xv), Nms.n23(), c, m, pc, acc, gs_h, xs, qs, most)) ->
  GrowGenResult(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+grew, (+asked, (le, st))) = r
  (grew, (asked, (gift.most(grew, pg, xv, most, hm, le), (gift.kept(asked, gs_h), (open.grew.gives(gs_h, pg, xv, most, gv, grew),
    (%K.add.comm(pg, xv) : StepP(Nms.n23(), n, top, two, Bool.pick(Nt.State, grew, Gb.st(False{}, ws, gs, pg, cap, ok, _), Nt.State{ws, gs, pg, cap, ok}), Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})), cs, bank, c, m, U32.add(pc, 48), acc, Sp.Streams{Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h), xs, qs}, most, m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})); st))))))

# LEMMA: a growth of the memory, when pages may come unasked
def grow.gift.at(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool}, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  +le_p: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hqm: Li.Le(q, U32.to_nat(Md.Cap(most))), +hQ: HoldsQ(U32.mul(U32.from_nat(q), 16384), 1, Nms.n17(), q, m), +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(False{}), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc), hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  bx: Bool, +ex: {Nat.is_lt(xv, Nms.n65536()) == bx : Bool}, bs: Bool, +es: {Nat.is_lt(Nat.add(pg, xv), Nms.n65536()) == bs : Bool}) -> GrowGenResult(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match hat hx0 hx1 bx ex bs es:
    case hat0 hx00 hx10 False{} e0 _ _:
      grow.gen.large(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Unit{}, hfx, le_p, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat0, hx00, hx10, e0)
    case hat0 hx00 hx10 True{} e0 False{} e1:
      grow.gen.over(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Unit{}, hfx, le_p, hlt_q, hw, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat0, hx00, hx10, e0, e1)
    case hat0 hx00 hx10 True{} _ True{} +e1:
      +sum = Nat.add(pg, xv)
      +kc1 = Kc1(x, pc, kc)
      +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
      +hb0g = gb.hb0(False{}, x, Nv.Wds.length(vs), t, rc, rtop, rxs, n, m, pc, kc, hb)
      +hb3 = tail.s23(1, 16, 17, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc2, tail.s12(1, 16, 17, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, tail.s01(1, 16, 17, x, Nv.Wds.length(vs), t, rc, rxs, n, m, pc, kc, hb0g)))
      +ht_lo = Li.le([Nv.Wds.length(vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
      +ht1 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      gift.result(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hm, gv,
        stage.all.go(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, t, rc, rxs, U32.add(kc2, 2), c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most, hw, hgs, hdt, ht_hi, hsp, hm, hmost, e1, q, le_p, hqm, hlt_q, hb3,
          exec.p012(U32.mul(U32.from_nat(q), 16384), n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1, 16, 17, Nms.n16(), Nms.n17(), pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, io, most,
            {==}, {==}, {==}, {==}, {==}, e1, (hgs, (ht_lo, (ht1, hsp))), hQ, hi5, hb0g, hat0, +m1 => hi1 => gb.inv.holds_p(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hw, hi1), hx00, hx10)))

def grow.gift(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32, +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool}, +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs), +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top), +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()), +hm: {Md.Has.host(most) == True{} : Bool}, +gv: {Md.Gives(most) == True{} : Bool}, +hmost: {Nat.is_lt(U32.to_nat(Md.Cap(most)), Nms.n65536()) == True{} : Bool},
  hc: St.Counts(True{}, m, 1, Nms.n16(), pg), hq_most: @+q: Nat -> {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, Nms.n65536()) == True{} : Bool} -> Li.Le(q, U32.to_nat(Md.Cap(most))), +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(False{}), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc), hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) -> GrowGenResult(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  (+q, (+le_p, (+hlt_q, (+hsz, (_, +hq))))) = hc
  grow.gift.at(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hfx, hw, hgs, hdt, ht_hi, hsp, hm, gv, hmost, le_p, hlt_q, hq_most(q)(hsz)(hlt_q), (hsz, hq), hi5, hb, hat, hx0, hx1, Nat.is_lt(xv, Nms.n65536()), {==}, Nat.is_lt(Nat.add(pg, xv), Nms.n65536()), {==})

def grow.gen.host(b: Bool, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hw: {Re.Nums.has_host(n) == True{} : Bool}, +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hm: {Md.Has.host(most) == True{} : Bool},
  +hc: St.Counts(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg)),
  +sb: SizeBound(m, Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  +e: {(Bool.not(fl) && Md.Gives(most)) == b : Bool}) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match b fl hex hc sb hb hx0 hx1 e:
    case False{} +f hex0 +hc0 +sb0 hb0 hx00 hx10 +dry:
      grow.gen.own(f, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, dry.own(f, n, most, hw, dry), hex0, hfx, hw, hgs, hdt, ht_hi, hsp, most.nat(most, hm), St.counts.mine(Re.Nums.has_host(n), hw, m, Gb.buf(f), Gb.pn(f), Gb.pg(f, ws, pg), hc0), +q => hsz => hlt => size.bound.at(m, Gb.buf(f), most, hm, q, sb0, hsz, hlt), hi5, hb0, hat, hx00, hx10)
    case True{} False{} _ +hc0 +sb0 hb0 hx00 hx10 +gv:
      grow.gift(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hfx, hw, hgs, hdt, ht_hi, hsp, hm, gv, most.nat(most, hm), St.counts.mine(Re.Nums.has_host(n), hw, m, 1, Nms.n16(), pg, hc0), +q => hsz => hlt => size.bound.at(m, Gb.buf(False{}), most, hm, q, sb0, hsz, hlt), hi5, hb0, hat, hx00, hx10)
    case True{} True{} _ _ _ _ _ _ no:
      K.ff(GrowGenResult(True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most), no)

# LAW: a growth, in a program with a host and in a lane without one
def grow.gen.by(w: Bool, +fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hc: St.Counts(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg)),
  +sb: SizeBound(m, Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc), +e: {Re.Nums.has_host(n) == w : Bool}) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  match w hb hat hx0 hx1 e:
    case True{} hb0 hat0 hx00 hx10 +e0:
      +hm = Equal.trans(Bool, Md.Has.host(most), Re.Nums.has_host(n), True{}, tie, e0)
      grow.gen.host(Bool.not(fl) && Md.Gives(most), fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, e0, hgs, hdt, ht_hi, hsp, hm, hc, sb, hi5, hb0, hat0, hx00, hx10, {==})
    case False{} hb0 hat0 hx00 hx10 +e0:
      grow.gen.none(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, Equal.trans(Bool, Md.Has.host(most), Re.Nums.has_host(n), False{}, tie, e0), e0, (%e0 : {Bool.or(_, Nat.is_lt(0n, xv)) == True{} : Bool}; some), hfx, hgs, hdt, ht_hi, hsp,
        counts.q(Re.Nums.has_host(n), e0, m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg), hc), hi5, hb0, hat0, hx00, hx10)

def grow.gen.of(+fl: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +io: Sp.Streams, +most: U32,
  +hex: Gb.Extra(fl, pg),
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +hc: St.Counts(Re.Nums.has_host(n), m, Gb.buf(fl), Gb.pn(fl), Gb.pg(fl, ws, pg)),
  +sb: SizeBound(m, Gb.buf(fl), most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(Gb.buf(fl), x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Sp.InFrame(c, m, pc, Fr.Depth(cs), top, bank, two, acc, io),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowGenResult(fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, Sp.grants(io), Sp.inputs(io), Sp.replies(io), most):
  grow.gen.by(Re.Nums.has_host(n), fl, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, io, most, hex, hfx, tie, some, hgs, hdt, ht_hi, hsp, hc, sb, hi5, hb, hat, hx0, hx1, {==})

# LAW: complete 4-branch simulation of Cd.Grow.put(1, ...) matching Native's Nt.State.grow
def grow.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(Nms.n32(), xv) == True{} : Bool},
  +hgs: St.Regs(gs),
  +hdt: Li.Le(1n+Nv.Wds.length(vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+Fr.Depth(cs), Nms.n16()),
  +tie: {Md.Has.host(most) == Re.Nums.has_host(n) : Bool}, +some: {Bool.or(Re.Nums.has_host(n), Nat.is_lt(0n, xv)) == True{} : Bool},
  +sb: SizeBound(m, 1, most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.gen.of(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    Unit{}, hfx, tie, some, hgs, hdt, ht_hi, hsp, gb.inv.counts(False{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), sb, hi5,
    (%gb.buf.mem() : Bl.Block(Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb), hat, hx0, hx1)

# LAW: complete 4-branch simulation of Cd.Grow.put(2, ...) matching Native's Nt.State.flat.grow
def grow.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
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
  +sb: SizeBound(m, 2, most),
  +hi5: Sp.Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Alt(Fr.Depth(cs), top, bank)), U32.from_nat(Fr.Depth(cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.gen.of(True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, Sp.Streams{gs_h, xs, qs}, most,
    hpg1, hfx, tie, some, hgs, hdt, ht_hi, hsp, gb.inv.counts(True{}, n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), sb, hi5,
    (%gb.buf.flat() : Bl.Block(Out.xs(Cd.Grow.put(_, x, Nv.Wds.length(vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc); hb), hat, hx0, hx1)
