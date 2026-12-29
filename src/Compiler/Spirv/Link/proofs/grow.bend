import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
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
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./host_step.bend as Hs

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

# Sp.Inv paired with control word 5 == 0 (required so Ref.reg{2} reads (word 4, 0))
def Inv5(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers) -> Data:
  K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m), Ov.Reads(m, 0, 5, 0))

def inv.calm(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Aw.Calm(m, two):
  (calm, _) = hi
  calm

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

def inv5.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Inv5(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  ((_, (hr, _)), _) = hi5
  hr

def p2.fst(-A: Data, -B: Data, h: K.P2(A, B)) -> A:
  (a, _) = h
  a

def p2.snd(-A: Data, -B: Data, h: K.P2(A, B)) -> B:
  (_, b) = h
  b

def Buf.words(buf: Mm.Buffer) -> Tr.Tree<Word(32n)>:
  match buf:
    case Mm.Buffer{_, ws, _}:
      ws

def BufWords(m: Mm.Buffers, b: U32) -> Maybe<&2, Tr.Tree<Word(32n)>>:
  Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), Mm.Buffers.at(m, b))

# Buffer 2's word tree is unchanged (preserved by Lows, buffer-0 writes, and Resize(b, ...))
def SameBuf2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {BufWords(m2, 2) == BufWords(m, 2) : Maybe<&2, Tr.Tree<Word(32n)>>}

def same2.refl(+m: Mm.Buffers) -> SameBuf2(m, m):
  {==}

def same2.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameBuf2(m, m1), h2: SameBuf2(m1, m2)) -> SameBuf2(m, m2):
  Equal.trans(Maybe<&2, Tr.Tree<Word(32n)>>, BufWords(m2, 2), BufWords(m1, 2), BufWords(m, 2), h2, h1)

def same2.of.at(+m: Mm.Buffers, +m2: Mm.Buffers,
  e: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}) -> SameBuf2(m, m2):
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(32n)>>,
    mb => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), mb),
    Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e)

def same2.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +d: Mm.Buffer, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  (_, em) = hm
  %em : {Mm.Buffers.at(_, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), 2, hne)

def same2.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}:
  match a w:
    case None{} w0:
      K.none.some(Mm.Buffers, {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, m2, w0)
    case Some{+d} w0:
      same2.write.made(m, b, j, v, d, m2, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w0))

def same2.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(2, b) == False{} : Bool}) ->
  SameBuf2(m, m2):
  same2.of.at(m, m2, same2.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, hne, w))

def same2.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  f: W.First(m, b, j, l0, h0, m2)) -> SameBuf2(m, m2):
  (+c, (w1, w2)) = f
  same2.trans(m, c, m2, same2.write(m, b, j, l0, c, w1, hne), same2.write(c, b, U32.add(j, 1), h0, m2, w2, hne))

def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(2, b) == False{} : Bool}) -> SameBuf2(m, m2):
  same2.put.of(m, b, j, l0, h0, m2, hne, W.first(m, b, j, l0, h0, m2, p))

def same2.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> SameBuf2(m, m2):
  match vs l:
    case Nil{} e:
      %e : SameBuf2(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      same2.trans(m, m1, m2, same2.write(m, 0, i, x, m1, w, {==}), same2.low(rest, m1, m2, more))

def same2.resize.other(+m: Mm.Buffers, +b: U32, +sz: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne: {U32.is_eq(2, b) == False{} : Bool}) -> SameBuf2(m, Hs.Resize(m, b, sz, tws, tcs)):
  same2.of.at(m, Hs.Resize(m, b, sz, tws, tcs), Hs.resize.at.other(m, b, 2, sz, tws, tcs, hne))

def same2.resize.same(+m: Mm.Buffers, +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hat: {Mm.Buffers.at(m, 2) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}) ->
  SameBuf2(m, Hs.Resize(m, 2, sz2, tws, tcs)):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Hs.Resize(m, 2, sz2, tws, tcs), 2), Some{Mm.Buffer{sz2, tws, tcs}},
    Hs.resize.at.same(m, 2, sz2, tws, tcs)) :
    {Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), _) == BufWords(m, 2) : Maybe<&2, Tr.Tree<Word(32n)>>}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 2), Some{Mm.Buffer{sz1, tws, tcs}}, hat) :
    {Some{tws} == Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(32n)>, buf => Buf.words(buf), _) : Maybe<&2, Tr.Tree<Word(32n)>>}
  {==}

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

def r5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool},
  +hge6: Li.Le(6n, k), r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  +hne : {Nat.is_eq(2n, k) == False{} : Bool} = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hge6, Unit{}), {==})))
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p,
      St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, hne)), r5)

# Multi-step execution result with extra invariant P(m2)
def StepP(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  -gs_h2: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32,
  -P: Mm.Buffers -> Data) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, bound),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameBuf2(m, m2),
          K.P2(Inv5(n, top, two, s2, vs2, cs, bank, m2),
            K.P2(P(m2),
              Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs_h2, xs, qs))))))>>

def StepTo(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  -gs_h2: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, _ => Unit)

def step.trans.fin(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k1: Nat, +pc2: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P2: Mm.Buffers -> Data,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s2_1: SameBuf2(m, m1),
  st2: StepP(b2, n, top, two, s2, vs2, cs, bank, Md.Steps(k1, c, most), m1, pc2, acc2, gs_h2, xs, qs, most, P2)) ->
  StepP(Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P2):
  (+k2, (+m2, (+hk2, (+s3_2, (+s2_2, (hi2, (hp2, hat2))))))) = st2
  +sp = List.length(&2, Fr.Saved, cs)
  +hk = Li.le([k1, k2, b1, b2], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==})
  (Nat.add(k1, k2), (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same2.trans(m, m1, m2, s2_1, s2_2),
       (hi2,
        (hp2,
         %Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), Hs.steps.add(k1, k2, c, most)) :
           Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs_h2, xs, qs);
         hat2)))))))

def step.trans(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32,
  +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +gs_h1: List<&2, Maybe<&2, Nat>>, +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  st1: StepP(b1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, gs_h1, xs, qs, most, P1),
  f: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> SameBuf2(m, m1) ->
     Inv5(n, top, two, s1, vs1, cs, bank, m1) -> P1(m1) ->
     Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc1, gs_h1, xs, qs) ->
     StepP(b2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, gs_h2, xs, qs, most, P2)) ->
  StepP(Nat.add(b1, b2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P2):
  (+k1, (+m1, (+hk1, (+s3_1, (+s2_1, (hi1, (hp1, hat1))))))) = st1
  step.trans.fin(b1, b2, n, top, two, s2, vs2, cs, bank, c, m, m1, k1, pc2, acc2, gs_h2, xs, qs, most, P2, hk1, s3_1, s2_1,
    f(Md.Steps(k1, c, most))(m1)(s3_1)(s2_1)(hi1)(hp1)(hat1))

# Continuation for a single machine turn preserving Inv5, Same3, SameBuf2, and P
def TurnCont(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32, -P: Mm.Buffers -> Data, -R: Data) -> Type:
  @+m2: Mm.Buffers -> Bl.Same3(m1, m2) -> SameBuf2(m1, m2) -> Inv5(n, top, two, s2, vs2, cs, bank, m2) -> P(m2) ->
  S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2) -> R

def wake.turn.go(+n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s1)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs1), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s1, vs1, cs, bank, m),
  -P: Mm.Buffers -> Data,
  woke: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs, most),
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = woke
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +s2_1 = same2.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s1, vs1, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  f(m1)(ws1)(lw)((hi1, r5_1))(+m2 => s3_2 => s2_2 => hi2 => hp2 => turn =>
    (1n+k, (m2,
      (hk,
       (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
        (same2.trans(m, m1, m2, s2_1, s2_2),
         (hi2,
          (hp2,
           %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
             Aw.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc2, gs_h, xs, qs);
           Aw.going(Md.Steps(k, c, most), left, two, pc, fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc2, m2, b, ts, gs_h, xs, qs, most, hup, turn)))))))))

def wake.turn(+n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s1)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs1), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s1, vs1, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  -P: Mm.Buffers -> Data,
  f: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
     TurnCont(n, top, two, s2, vs2, cs, bank, m1, pc, acc, pc2, acc2, P,
       StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P)) ->
     StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P)) ->
  StepP(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, P):
  (+hi, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s1, vs1, cs, bank, m, hi), hsp, htop)
  wake.turn.go(n, top, two, s1, vs1, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, gs_h, xs, qs, most, hgs, hvs, hsp, hi, P,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most,
      inv.calm(n, top, two, s1, vs1, cs, bank, m, hi), r5, nz, hat), f)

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

def pc.add.k(+pc: U32, +a: Nat, +b: Nat) -> {U32.add(U32.add(pc, Gr.U(a)), Gr.U(b)) == U32.add(pc, Gr.U(Nat.add(a, b))) : U32}:
  Gr.eq([a, b], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})

# 3. Single-instruction steps and invariant updates
# -------------------------------------------------

# 3a. Scratch local writes at slot t >= len(vs), t < top (preserves Inv5, Same3, SameBuf2, and any other scratch local != t)

def inv.put.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m)) ->
  Inv5(n, top, two, s, vs, cs, bank, m2):
  ((calm, (+hr, (his, (hloc, hcalls)))), r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(t, fp)
  +hlt_end = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), t, fp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (ht_lo, Unit{}), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  ((St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
    (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
     (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
      (St.words.put.above(vs, m, 0, k, rl, rh, m2, n, fp, p, hk, hvs_k, hloc),
       Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls))))),
   r5.put.ctl(m, k, rl, rh, m2, p, hk, hge6, r5))

def nat.lt.no(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+_ hf:
      K.ff({True{} == False{} : Bool}, hf)
    case 1n+p 1n++q h0:
      nat.lt.no(p, q, h0)

def holds.low.ctl(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +lo: U32, +hi: U32,
  +l: Lo.Lows(ws, m, m2), +hge6: Li.Le(6n, k), +hfk: {N.fits(31n, k) == True{} : Bool},
  h: W.Holds(m, 0, St.At(k), lo, hi)) -> W.Holds(m2, 0, St.At(k), lo, hi):
  St.holds.low(ws, m, m2, 0, St.At(k), lo, hi, l, St.at.far.lo(k, hfk, hge6), St.at.far.hi(k, hfk, hge6), h)

def holds.put.ctl.other(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +j: Nat, +lo: U32, +hi: U32,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hfk: {N.fits(31n, k) == True{} : Bool}, +hfj: {N.fits(31n, j) == True{} : Bool},
  +hne: {Nat.is_eq(j, k) == False{} : Bool},
  h: W.Holds(m, 0, St.At(j), lo, hi)) -> W.Holds(m2, 0, St.At(j), lo, hi):
  St.holds.put.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(j), lo, hi, p,
    St.apart.at.ll(0, k, j, hfk, hfj, hne), St.apart.at.hl(0, k, j, hfk, hfj),
    St.apart.at.lh(0, k, j, hfk, hfj), St.apart.at.hh(0, k, j, hfk, hfj, hne), h)

# 3b. Step for Test(Ma.Op.lt{}) (op 1) and Test(Ma.Op.no{Ma.Op.lt{}}) (op 129)

def step.lt(+neg: Bool, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: U32, +b: U32, +off: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  -P: Mm.Buffers -> Data,
  hp: P(m),
  fp: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> P(m) -> P(m1),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  +e0: U32,
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), Ts.Test(1, neg), e0, off, a, 0, b, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, gs_h, xs, qs, most, P):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, Ts.Next(neg, U32.is_lt(a, b), pc, off), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, P, +m1 => +ws1 => +lw => +hi1 => cont =>
      cont(m1)({==})({==})(hi1)(fp(m1)(ws1)(lw)(hp))(
        Ts.turn(1, neg, U32.is_lt(a, b), a, 0, b, 0, m1, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off,
          fins(m1)(ws1)(lw)(hi1), Ts.lt(a, 0, b, 0, m1, neg, two, pc, fp0, alt0, U32.from_nat(sp), acc, e0, off), ({==}, ({==}, ({==}, {==}))))))

# 3c. Step for Go (Ma.Op.go, op 61)

def step.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +off: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 61, 0, off, x1, x2, y1, y2)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, off), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp0 = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt0 = U32.from_nat(Fr.Alt(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, off), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => hi1 => cont =>
      cont(m1)({==})({==})(hi1)(same_sizes.low(ws1, m, m1, lw))(
        D.none(61, two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1, False{}, U32.add(pc, off), fp0, alt0, U32.from_nat(sp), acc, off, x1, x2, fp0, m1,
          fins(m1)(ws1)(lw), Ch.go(two, pc, fp0, alt0, U32.from_nat(sp), acc, 0, off, x1, x2, y1, y2, m1), ({==}, {==}))))

# 3d. Step for Give(Ma.Op.add{} / Ma.Op.sub{}) writing to scratch local t >= len(vs)

def step.val.scratch.put(+op: U32, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +e0: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), op, e0, U32.from_nat(t), x1, x2, y1, y2),
  val: V.Value(op, x1, x2, y1, y2, m1, rl, rh),
  op_bounds: S.Plain(op),
  can: W.Can.two(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Put(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2), R)) -> R:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(t, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(t)), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(t)), St.At(slot), Sp.place.comm(fp, t)) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    inv.put.scratch(n, top, two, s, vs, cs, bank, t, rl, rh, m1, m2, hgs, ht_lo, ht_hi, hsp, hp, hi5))(hp)(
    D.one(op, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, e0, U32.from_nat(t), x1, x2, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(t), rl, rh, U32.from_nat(fp), m1, m2,
      ins, val(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(e0)(U32.from_nat(t)), op_bounds, hp2))

def step.add.scratch.body(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +e0: U32, +x1: U32, +y1: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e0, U32.from_nat(t), x1, 0, y1, 0),
  -R: Data,
  cont: TurnCont(n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(x1, y1), 0), R)) -> R:
  ((_, (+hr1, _)), _) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(t, fp)
  +hlt_end = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  step.val.scratch.put(7, n, top, two, s, vs, cs, bank, t, e0, x1, 0, y1, 0, U32.add(x1, y1), 0, m1, pc, acc, hgs, ht_lo, ht_hi, hsp, hi5, ins, V.add(x1, 0, y1, 0, m1), ({==}, {==}),
    Fr.room.can(m1, top, slot, U32.add(x1, y1), 0, hr1, hlt_end), R,
    +m2 => s3 => s2 => hi2 => hp => turn =>
      cont(m2)(s3)(s2)(hi2)(W.puts.there(m1, 0, St.At(slot), U32.add(x1, y1), 0, m2, St.at.ne.next(slot, hfit), hp))(turn))

def step.add.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +e0: U32, +x1: U32, +y1: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e0, U32.from_nat(t), x1, 0, y1, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(x1, y1), 0)):
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(x1, y1), 0),
    +m1 => +ws1 => lw => hi1 => cont =>
      step.add.scratch.body(n, top, two, s, vs, cs, bank, t, e0, x1, y1, m1, pc, acc, hgs, ht_lo, ht_hi, hsp, hi1, fins(m1)(ws1)(lw),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(x1, y1), 0)), cont))

def sub.holds(+m1: Mm.Buffers, +st: Nat, +st1: Nat, +lv: U32, +diff: U32, +m2: Mm.Buffers,
  +hfit_t: {N.fits(31n, st) == True{} : Bool}, +hfit_t1: {N.fits(31n, st1) == True{} : Bool},
  +hne: {Nat.is_eq(st, st1) == False{} : Bool},
  hlt: W.Holds(m1, 0, St.At(st), lv, 0),
  +hp: W.Put(m1, 0, St.At(st1), diff, 0, m2)) ->
  K.P2(W.Holds(m2, 0, St.At(st), lv, 0), W.Holds(m2, 0, St.At(st1), diff, 0)):
  (holds.put.ctl.other(m1, st1, diff, 0, m2, st, lv, 0, hp, hfit_t1, hfit_t, hne, hlt),
   W.puts.there(m1, 0, St.At(st1), diff, 0, m2, St.at.ne.next(st1, hfit_t1), hp))

def step.sub.scratch.body(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +lv: U32, +qv: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, qv, 0),
  -R: Data,
  cont: TurnCont(n, top, two, s, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
               W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.sub(lv, qv), 0)), R)) -> R:
  ((_, (+hr1, _)), _) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +st1 = Nat.add(1n+t, fp)
  +ht1_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (ht_lo, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hlt_end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)) : Li.Le(1n+st, Fr.Frame.end(top))}
  +hlt_end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
  +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_end_t)
  +hfit_t1 = Fr.room.fits(m1, top, st1, hr1, hlt_end_t1)
  +hne = K.lt.ne(st, st1, K.le.lt(st, st1, K.le.refl(1n+st)))
  step.val.scratch.put(8, n, top, two, s, vs, cs, bank, 1n+t, 0, lv, 0, qv, 0, U32.sub(lv, qv), 0, m1, pc, acc, hgs, ht1_lo, ht_hi, hsp, hi5, ins, V.sub(lv, 0, qv, 0, m1), ({==}, {==}),
    Fr.room.can(m1, top, st1, U32.sub(lv, qv), 0, hr1, hlt_end_t1), R,
    +m2 => s3 => s2 => hi2 => hp => turn =>
      cont(m2)(s3)(s2)(hi2)(sub.holds(m1, st, st1, lv, U32.sub(lv, qv), m2, hfit_t, hfit_t1, hne, hlt, hp))(turn))

def step.sub.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nat, +lv: U32, +qv: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, qv, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
               W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.sub(lv, qv), 0))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat,
    m2 => K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), lv, 0), W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(lv, qv), 0)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
      step.sub.scratch.body(n, top, two, s, vs, cs, bank, t, lv, qv, m1, pc, acc, hgs, ht_lo, ht_hi, hsp,
        holds.low.ctl(ws1, m, m1, Nat.add(t, fp), lv, 0, lw, hge6_t, hfit_t, hlt), hi1, fins(m1)(ws1)(lw),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
          m2 => K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), lv, 0), W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(lv, qv), 0))), cont))

# 3e. Step for Give(Ma.Op.move{}) writing result word w to local d = len(vs)

def step.move.snoc.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +y1: U32, +y2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfit: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == True{} : Bool},
  rw: Re.Is(n, w, rl, rh),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, y1, y2),
  can: W.Can.two(m1, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh),
  -R: Data,
  cont: TurnCont(n, top, two, s, Nt.Wds.snoc(vs, w), cs, bank, m1, pc, acc, U32.add(pc, 4), acc,
    m2 => W.Put(m1, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2), R)) -> R:
  (+hi1, r5_1) = hi5
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hge6 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), St.At(slot), Sp.place.comm(fp, List.length(&2, Nt.Wd, vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  cont(m2)(Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(same2.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}))(
    (Sp.inv.put.snoc(n, top, two, s, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
     r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)))(hp)(
    D.one(6, two, pc, U32.from_nat(fp), alt, U32.from_nat(sp), acc, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, y1, y2, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), alt, U32.from_nat(sp), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, U32.from_nat(fp), m1, m2,
      ins, V.move(rl, rh, y1, y2, m1)(two)(pc)(U32.from_nat(fp))(alt)(U32.from_nat(sp))(acc)(0)(U32.from_nat(List.length(&2, Nt.Wd, vs))), ({==}, {==}), hp2))

def none.is(n: Re.Nums) -> Re.Is(n, Nt.Wd.none{}, 4294967295, 4294967295):
  match n:
    case Re.Nums{_, _}:
      (({==}, Unit{}), ({==}, {==}))

def num.is(n: Re.Nums, +k: Nat, +hk: {N.fits(32n, k) == True{} : Bool}) -> Re.Is(n, Nt.Wd.num{k}, U32.from_nat(k), 0):
  match n:
    case Re.Nums{_, _}:
      +ef : {Nt.Nat.fits(k) == True{} : Bool} = Equal.trans(Bool, Nt.Nat.fits(k), N.fits(32n, k), True{}, Rf.fits.u32.nat(k), hk)
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.num{k}), Nt.Nat.fits(k), True{}, ef), Unit{}), ({==}, {==}))

def step.move.snoc.none(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), 4294967295, 4294967295, y1, y2)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
      +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      step.move.snoc.put(n, top, two, s, vs, cs, bank, Nt.Wd.none{}, 4294967295, 4294967295, y1, y2, m1, pc, acc, hgs, hvs, hsp, hfit,
        none.is(n), hi1, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, 4294967295, 4294967295, hr1, hlt_end),
        StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(same_sizes.trans(m, m1, m2, same_sizes.low(ws1, m, m1, lw), same_sizes.put(m1, slot, 4294967295, 4294967295, m2, hp)))(turn)))

def step.move.snoc.num(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pv: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hpv: {N.fits(32n, pv) == True{} : Bool},
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), U32.from_nat(pv), 0, y1, y2)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +sd = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +st = Nat.add(t, fp)
  +hne = Equal.trans(Bool, Nat.is_eq(st, sd), Nat.is_eq(sd, st), False{}, Q.neq.sym(st, sd),
    K.lt.ne(sd, st, K.le.lt(sd, st, Li.le([List.length(&2, Nt.Wd, vs), t, fp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hdt, Unit{}), {==}))))
  wake.turn(n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => W.Holds(m2, 0, St.At(st), lv, 0),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_d = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+sd, Fr.Frame.end(top))}
      +hlt_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hfit_d = Fr.room.fits(m1, top, sd, hr1, hlt_d)
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_t)
      +hlt1 = holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      step.move.snoc.put(n, top, two, s, vs, cs, bank, Nt.Wd.num{pv}, U32.from_nat(pv), 0, y1, y2, m1, pc, acc, hgs, hvs, hsp, hfit_d,
        num.is(n, pv, hpv), hi1, fins(m1)(ws1)(lw), Fr.room.can(m1, top, sd, U32.from_nat(pv), 0, hr1, hlt_d),
        StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => W.Holds(m2, 0, St.At(st), lv, 0)),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(holds.put.ctl.other(m1, sd, U32.from_nat(pv), 0, m2, st, lv, 0, hp, hfit_d, hfit_t, hne, hlt1))(turn)))

# 3f. Updating page-count slots 16..19 via Ma.Op.set (op 58)

def counts.put.other(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +j: Nat, +pg: Nat,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hk: {N.fits(31n, k) == True{} : Bool}, +hj: {N.fits(31n, 1n+j) == True{} : Bool},
  +ne0: {Nat.is_eq(j, k) == False{} : Bool}, +ne1: {Nat.is_eq(1n+j, k) == False{} : Bool},
  h: St.Counts(m, b, j, pg)) -> St.Counts(m2, b, j, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  +hj0 = N.fits.le(31n, j, 1n+j, Li.le([j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hj)
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), l0, h0, m2, b, p), sz),
    (holds.put.ctl.other(m, k, l0, h0, m2, j, U32.from_nat(pg), 0, p, hk, hj0, ne0, hp),
     holds.put.ctl.other(m, k, l0, h0, m2, 1n+j, U32.from_nat(q), 0, p, hk, hj, ne1, hq))))))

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
  +hpg1: Li.Le(1n, pg), hcnt1: St.Counts(m2, 1, 16n, pg),
  h: St.Words(ws, n, m2, 1, 0n)) ->
  St.Words(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), n, m2, 1, 0n):
  (+q1, (+hle_pq1, (+hlt_q1, (+hsz1, _)))) = hcnt1
  +hq1_ge1 = K.le.trans(1n, pg, q1, hpg1, hle_pq1)
  +fq1 = Wr.lt.fits.of(16n, q1, K.lt.le(q1, Q.times2(16n, 1n), hlt_q1))
  +h2_lt : Li.Le(2n, Q.times2(13n, q1)) =
    (%Fr.mul.times2(13n, q1) : Li.Le(2n, _);
     K.le.trans(2n, 8192n, Nat.mul(q1, 8192n), {==},
       (%K.add.zero(8192n) : Li.Le(_, Nat.mul(q1, 8192n)); Fr.mul.le.l(1n, q1, 8192n, hq1_ge1))))
  +h1_lt : Li.Le(1n, Q.times2(13n, q1)) =
    Li.le([Q.times2(13n, q1)], [Li.Two{Li.E.k{2n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (h2_lt, Unit{}), {==})
  +hraw0 = Rf.raw.nil.in(n, m2, 1, 0n, Rf.buf.in.slot(m2, 1, q1, 0n, hsz1, fq1, h1_lt))
  +hflat1 = has.flat.of(n, m2, fws, fpg2, Rf.raw.nil.in(n, m2, 1, 1n, Rf.buf.in.slot(m2, 1, q1, 1n, hsz1, fq1, h2_lt)))
  words.set.flat.of(ws, n, m2, fws, fpg2, hraw0, hflat1, h)

def inv.put.ctl16.p(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pg2: Nat, +q: Nat, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(16n), U32.from_nat(pg2), 0, m2),
  +hle_pq: Li.Le(pg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m, 0, St.At(17n), U32.from_nat(q), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Inv5(n, top, two, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, m2):
  ((hcalm, (+hroom, ((hgs_w, (hmem, (_, harr))), (hvs_w, hcalls)))), r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hgs_k = Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==})
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{17n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hcnt2 : St.Counts(m2, 1, 16n, pg2) =
    (q, (hle_pq, (hlt_q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(16n), U32.from_nat(pg2), 0, m2, 1, p), hsz),
      (W.puts.there(m, 0, St.At(16n), U32.from_nat(pg2), 0, m2, {==}, p),
       holds.put.ctl.other(m, 16n, U32.from_nat(pg2), 0, m2, 17n, U32.from_nat(q), 0, p, {==}, {==}, {==}, hq))))))
  ((St.calm.put.ctl(m, 16n, U32.from_nat(pg2), 0, m2, two, p, {==}, {==}, hcalm),
    (Fr.room.put(m, 0, St.At(16n), U32.from_nat(pg2), 0, m2, top, p, hroom),
     ((St.words.put.above(gs, m, 0, 16n, U32.from_nat(pg2), 0, m2, n, 8n, p, {==}, hgs_k, hgs_w),
       (St.words.put.buf(ws, m, 0, St.At(16n), U32.from_nat(pg2), 0, m2, n, 1, 0n, p, {==}, hmem),
        (hcnt2,
         St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
           +fws => fa => St.words.put.buf(fws, m, 0, St.At(16n), U32.from_nat(pg2), 0, m2, n, 2, 0n, p, {==}, fa),
           +fpg => fc => counts.put.other(m, 16n, U32.from_nat(pg2), 0, m2, 2, 18n, fpg, p, {==}, {==}, {==}, {==}, fc))))),
      (Rf.words.put.below(vs, m, 0, 16n, U32.from_nat(pg2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
       Wr.calls.put.below(cs, n, top, m, 16n, U32.from_nat(pg2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
   r5.put.ctl(m, 16n, U32.from_nat(pg2), 0, m2, p, {==}, {==}, r5))

def inv.put.ctl18.p(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fpg2: Nat, +q: Nat, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hpg1: Li.Le(1n, pg),
  +p: W.Put(m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2),
  +hle_pq: Li.Le(fpg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m, 0, St.At(19n), U32.from_nat(q), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), fpg2}), gs, pg, cap, ok}, vs, cs, bank, m2):
  ((hcalm, (+hroom, ((hgs_w, (hmem, (hcnt, (hfmem, _)))), (hvs_w, hcalls)))), r5) = hi5
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hgs_k = Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{18n}, (hgs, Unit{}), {==})
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{19n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hcnt2 = counts.put.other(m, 18n, U32.from_nat(fpg2), 0, m2, 1, 16n, pg, p, {==}, {==}, {==}, {==}, hcnt)
  +hfcnt2 : St.Counts(m2, 2, 18n, fpg2) =
    (q, (hle_pq, (hlt_q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m, 2), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, 2, p), hsz),
      (W.puts.there(m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, {==}, p),
       holds.put.ctl.other(m, 18n, U32.from_nat(fpg2), 0, m2, 19n, U32.from_nat(q), 0, p, {==}, {==}, {==}, hq))))))
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), Nt.Flat.at()), Nt.Wd.flat{fws, fpg2},
      Wr.mem.get.set.at1(ws, Nt.Wd.flat{fws, fpg2})) : St.Arrays(_, n, m2);
     (St.words.put.buf(fws, m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, n, 2, 0n, p, {==}, hfmem), hfcnt2))
  ((St.calm.put.ctl(m, 18n, U32.from_nat(fpg2), 0, m2, two, p, {==}, {==}, hcalm),
    (Fr.room.put(m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, top, p, hroom),
     ((St.words.put.above(gs, m, 0, 18n, U32.from_nat(fpg2), 0, m2, n, 8n, p, {==}, hgs_k, hgs_w),
       (words.set.flat.any(ws, n, m2, pg, fws, fpg2, hpg1, hcnt2, St.words.put.buf(ws, m, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, n, 1, 0n, p, {==}, hmem)),
        (hcnt2,
         harr2))),
      (Rf.words.put.below(vs, m, 0, 18n, U32.from_nat(fpg2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
       Wr.calls.put.below(cs, n, top, m, 18n, U32.from_nat(fpg2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
   r5.put.ctl(m, 18n, U32.from_nat(fpg2), 0, m2, p, {==}, {==}, r5))

def step.set.p.mem.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pg2: Nat, +q: Nat, +y1: U32, +y2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hle_pq: Li.Le(pg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsz: {W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m1, 0, St.At(17n), U32.from_nat(q), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 16, U32.from_nat(pg2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(16n), U32.from_nat(pg2), 0),
  -R: Data,
  cont: TurnCont(n, top, two, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc, m2 => SameSizes(m1, m2), R)) -> R:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  cont(m2)(Bl.same3.put(m1, 0, St.At(16n), U32.from_nat(pg2), 0, m2, hp, {==}))(same2.put(m1, 0, St.At(16n), U32.from_nat(pg2), 0, m2, hp, {==}))(
    inv.put.ctl16.p(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, pg2, q, m1, m2, hp, hle_pq, hlt_q, hsz, hq, hgs, hvs, hsp, hi5))(same_sizes.put(m1, 16n, U32.from_nat(pg2), 0, m2, hp))(
    D.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, 0, 16, U32.from_nat(pg2), 0, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 16, U32.from_nat(pg2), 0, fp, m2,
      ins, Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, 0, 16, U32.from_nat(pg2), 0, y1, y2, m1, m2, hp), ({==}, {==})))

def step.set.p.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pg2: Nat, +q: Nat, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hle_pq: Li.Le(pg2, q),
  +hcnt_q: K.P2({Nat.is_lt(q, 65536n) == True{} : Bool}, K.P2({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(17n), U32.from_nat(q), 0))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 16, U32.from_nat(pg2), 0, y1, y2)) ->
  StepP(2n, n, top, two, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (+hlt_q, (+hsz, hq)) = hcnt_q
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
      +h16_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{17n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
      +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws1, m, m1, 1, lw), hsz)
      +hq1 = holds.low.ctl(ws1, m, m1, 17n, U32.from_nat(q), 0, lw, {==}, {==}, hq)
      step.set.p.mem.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, pg2, q, y1, y2, m1, pc, acc, hle_pq, hlt_q, hsz1, hq1, hgs, hvs, hsp, hi1, fins(m1)(ws1)(lw),
        Fr.room.can(m1, top, 16n, U32.from_nat(pg2), 0, hr1, h16_end),
        StepP(2n, n, top, two, Nt.State{ws, gs, pg2, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hss => turn => cont(m2)(s3)(s2)(hi2)(same_sizes.trans(m, m1, m2, same_sizes.low(ws1, m, m1, lw), hss))(turn)))

def step.set.p.flat.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fpg2: Nat, +q: Nat, +y1: U32, +y2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(fpg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsz: {W.Size(m1, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hq: W.Holds(m1, 0, St.At(19n), U32.from_nat(q), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 18, U32.from_nat(fpg2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(18n), U32.from_nat(fpg2), 0),
  -R: Data,
  cont: TurnCont(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), fpg2}), gs, pg, cap, ok}, vs, cs, bank, m1, pc, acc, U32.add(pc, 4), acc, m2 => SameSizes(m1, m2), R)) -> R:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  cont(m2)(Bl.same3.put(m1, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, hp, {==}))(same2.put(m1, 0, St.At(18n), U32.from_nat(fpg2), 0, m2, hp, {==}))(
    inv.put.ctl18.p(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fpg2, q, m1, m2, hpg1, hp, hle_pq, hlt_q, hsz, hq, hgs, hvs, hsp, hi5))(same_sizes.put(m1, 18n, U32.from_nat(fpg2), 0, m2, hp))(
    D.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, 0, 18, U32.from_nat(fpg2), 0, y1, y2, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 18, U32.from_nat(fpg2), 0, fp, m2,
      ins, Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, 0, 18, U32.from_nat(fpg2), 0, y1, y2, m1, m2, hp), ({==}, {==})))

def step.set.p.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fpg2: Nat, +q: Nat, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hle_pq: Li.Le(fpg2, q),
  +hcnt_q: K.P2({Nat.is_lt(q, 65536n) == True{} : Bool}, K.P2({W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(19n), U32.from_nat(q), 0))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 18, U32.from_nat(fpg2), 0, y1, y2)) ->
  StepP(2n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), fpg2}), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (+hlt_q, (+hsz, hq)) = hcnt_q
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => SameSizes(m, m2), +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
      +h18_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{19n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
      +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 2), W.Size(m, 2), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws1, m, m1, 2, lw), hsz)
      +hq1 = holds.low.ctl(ws1, m, m1, 19n, U32.from_nat(q), 0, lw, {==}, {==}, hq)
      step.set.p.flat.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fpg2, q, y1, y2, m1, pc, acc, hpg1, hle_pq, hlt_q, hsz1, hq1, hgs, hvs, hsp, hi1, fins(m1)(ws1)(lw),
        Fr.room.can(m1, top, 18n, U32.from_nat(fpg2), 0, hr1, h18_end),
        StepP(2n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)),
        +m2 => s3 => s2 => hi2 => hss => turn => cont(m2)(s3)(s2)(hi2)(same_sizes.trans(m, m1, m2, same_sizes.low(ws1, m, m1, lw), hss))(turn)))

# 4. Host status-4 grow, buffer resize, and Reg.put(q_reg, Ref.reg{2})
# --------------------------------------------------------------------

# 4a. Arithmetic: (q * 16384) / 16384 == q, Nat.sub in U32, Spirv.grown bounds

def div.mul.page.of(+q: Nat, +fq: {N.fits(16n, q) == True{} : Bool},
  +hdm: K.P2({Nat.div(Nat.mul(q, 16384n), 16384n) == q : Nat}, {Nat.mod(Nat.mul(q, 16384n), 16384n) == 0n : Nat})) ->
  {U32.div(U32.mul(U32.from_nat(q), 16384), 16384) == U32.from_nat(q) : U32}:
  (+ediv, _) = hdm
  +fq32 : {N.fits(32n, q) == True{} : Bool} = N.fits.more(16n, 16n, q, fq)
  +f30q : {N.fits(30n, Q.times2(14n, q)) == True{} : Bool} = Fr.fits.times2(14n, 16n, q, fq)
  +f32mul : {N.fits(32n, Nat.mul(q, 16384n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q, 16384n), Q.times2(14n, q), Fr.mul.times2(14n, q)) : {N.fits(32n, _) == True{} : Bool};
     N.fits.more(30n, 2n, Q.times2(14n, q), f30q))
  +emul : {U32.mul(U32.from_nat(q), 16384) == U32.from_nat(Nat.mul(q, 16384n)) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Nat.mul(q, 16384n)), U32.from_nat(Nat.mul(q, 16384n)),
      Wr.u32.mul.nat(q, 16384n, fq32), Equal.sym(U32, U32.from_nat(Nat.mul(q, 16384n)), Gr.U(Nat.mul(q, 16384n)), N.u32.from(Nat.mul(q, 16384n))))
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), U32.from_nat(Nat.mul(q, 16384n)), emul) : {U32.div(_, 16384) == U32.from_nat(q) : U32}
  Equal.trans(U32, U32.div(U32.from_nat(Nat.mul(q, 16384n)), 16384), U32.from_nat(Nat.div(Nat.mul(q, 16384n), 16384n)), U32.from_nat(q),
    Dv.u32.div(Nat.mul(q, 16384n), 16384n, f32mul, {==}),
    Equal.cong(Nat, U32, x => U32.from_nat(x), Nat.div(Nat.mul(q, 16384n), 16384n), q, ediv))

def div.mul.page(+q: Nat, +fq: {N.fits(16n, q) == True{} : Bool}) ->
  {U32.div(U32.mul(U32.from_nat(q), 16384), 16384) == U32.from_nat(q) : U32}:
  div.mul.page.of(q, fq,
    Dv.divmod.of(Nat.mul(q, 16384n), q, 16383n, 0n,
      (Equal.sym(Nat, Nat.add(Nat.mul(q, 16384n), 0n), Nat.mul(q, 16384n), K.add.zero(Nat.mul(q, 16384n))), {==})))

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

def u32.lt.nat(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.is_lt(_, U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), Gr.U(b), N.u32.from(b)) : {U32.is_lt(Gr.U(a), _) == Nat.is_lt(a, b) : Bool}
  Nu.lt(a, b, fa, fb)

def fits.times2(+k: Nat, +w: Nat, +n: Nat, h: {N.fits(w, n) == True{} : Bool}) ->
  {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      %Q.times2.out(p, n) : {N.fits(1n+Nat.add(p, w), _) == True{} : Bool}
      Q.fits.double(Q.times2(p, n), Nat.add(p, w), fits.times2(p, w, n, h))

def p65536.eq() -> {Q.times2(16n, 1n) == 65536n : Nat}:
  {==}

def fits32.p65536() -> {N.fits(32n, 65536n) == True{} : Bool}:
  %p65536.eq() : {N.fits(32n, _) == True{} : Bool}
  N.fits.more(17n, 15n, Q.times2(16n, 1n), fits.times2(16n, 1n, 1n, {==}))

def u32.from_nat.p65536() -> {U32.from_nat(65536n) == 65536 : U32}:
  %p65536.eq() : {U32.from_nat(_) == 65536 : U32}
  Equal.sym(U32, 65536, U32.from_nat(Q.times2(16n, 1n)), Q.u32.shl(16n, 1n))

def u32.lt.p65536(+a: Nat, +fa: {N.fits(32n, a) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), 65536) == Nat.is_lt(a, 65536n) : Bool}:
  %Equal.sym(U32, U32.from_nat(65536n), 65536, u32.from_nat.p65536()) : {U32.is_lt(U32.from_nat(a), _) == Nat.is_lt(a, 65536n) : Bool}
  u32.lt.nat(a, 65536n, fa, fits32.p65536())

def nat.not.lt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> Li.Le(b, a):
  match a b h:
    case _ 0n _:
      {==}
    case 0n 1n+q hf:
      K.ft(Li.Le(1n+q, 0n), hf)
    case 1n+p 1n++q h0:
      nat.not.lt.le(p, q, h0)

def nat.to_nat.from(+a: Nat, +fa: {N.fits(32n, a) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(a)) == a : Nat}:
  %Equal.sym(U32, U32.from_nat(a), Gr.U(a), N.u32.from(a)) : {U32.to_nat(_) == a : Nat}
  N.fits.eq(32n, a, fa)

def grown.some.if(small: Bool, +k: Nat, +q: Nat, +need: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, 65536n) == True{} : Bool},
  +esmall: {U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == small : Bool}) ->
  Sigma<&2, &2, Nat, q2 =>
    K.P2({Bool.pick(U32, small, U32.from_nat(q), U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, 65536n) == True{} : Bool})))>:
  match small esmall:
    case True{} _:
      (q, ({==}, (K.le.refl(q), (hq_most, K.le.lt(q, 65536n, K.le.trans(1n+q, 1n+U32.to_nat(most), 65536n, hq_most, K.lt.le(U32.to_nat(most), 65536n, hmost)))))))
    case False{} +ef:
      +m_n = U32.to_nat(most)
      +rm = Nat.sub(m_n, q)
      +fm = N.fits.more(16n, 16n, m_n, Wr.lt.fits.of(16n, m_n, K.lt.le(m_n, Q.times2(16n, 1n), hmost)))
      +fneed = N.fits.more(16n, 16n, need, Wr.lt.fits.of(16n, need, K.lt.le(need, Q.times2(16n, 1n), hneed)))
      +esub1 : {Nat.add(rm, q) == m_n : Nat} = nat.sub.add(m_n, q, hq_most)
      +frm : {N.fits(32n, rm) == True{} : Bool} =
        N.fits.le(32n, rm, m_n, (%esub1 : Li.Le(rm, _); Li.le([rm, q], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), fm)
      +eroom : {U32.sub(most, U32.from_nat(q)) == U32.from_nat(rm) : U32} =
        (%Na.from.to(most) : {U32.sub(_, U32.from_nat(q)) == U32.from_nat(rm) : U32}; u32.sub.nat(m_n, q, hq_most))
      +hlt_f : {Nat.is_lt(rm, need) == False{} : Bool} =
        Equal.trans(Bool, Nat.is_lt(rm, need), U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), False{},
          Equal.sym(Bool, U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), Nat.is_lt(rm, need), u32.lt.nat(rm, need, frm, fneed)),
          (%eroom : {U32.is_lt(_, U32.from_nat(need)) == False{} : Bool}; ef))
      +hle_nr : Li.Le(need, rm) = nat.not.lt.le(rm, need, hlt_f)
      +rem = Nat.sub(rm, need)
      +esub2 : {Nat.add(rem, need) == rm : Nat} = nat.sub.add(rm, need, hle_nr)
      +frem : {N.fits(32n, rem) == True{} : Bool} =
        N.fits.le(32n, rem, rm, (%esub2 : Li.Le(rem, _); Li.le([rem, need], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), frm)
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
         (hle_q2_m, K.le.lt(q2, 65536n, K.le.trans(1n+q2, 1n+m_n, 65536n, hle_q2_m, K.lt.le(m_n, 65536n, hmost)))))))

def u32.le.most(+q: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most))) -> {U32.is_le(U32.from_nat(q), most) == True{} : Bool}:
  +m_n = U32.to_nat(most)
  +fm = N.fits.more(16n, 16n, m_n, Wr.lt.fits.of(16n, m_n, K.lt.le(m_n, Q.times2(16n, 1n), hmost)))
  +fq = N.fits.le(32n, q, m_n, hq_most, fm)
  %Na.from.to(most) : {U32.is_le(U32.from_nat(q), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_le(U32.from_nat(q), U32.from_nat(m_n)), Nat.is_le(q, m_n), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(U32.from_nat(q), U32.from_nat(m_n)), Nat.cmp(q, m_n), Su.cmp(q, m_n, fq, fm)),
    hq_most)

def grown.bounds(ans: Maybe<&2, Nat>, +q: Nat, +need: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, 65536n) == True{} : Bool}) ->
  Sigma<&2, &2, Nat, q2 =>
    K.P2({Sv.Spirv.grown(ans, U32.from_nat(q), U32.from_nat(need), most) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, 65536n) == True{} : Bool})))>:
  match ans:
    case None{}:
      (q, ({==}, (K.le.refl(q), (hq_most, K.le.lt(q, 65536n, K.le.trans(1n+q, 1n+U32.to_nat(most), 65536n, hq_most, K.lt.le(U32.to_nat(most), 65536n, hmost)))))))
    case Some{+k}:
      +hold : {U32.is_le(U32.from_nat(q), most) == True{} : Bool} = u32.le.most(q, most, hmost, hq_most)
      %Equal.sym(Bool, U32.is_le(U32.from_nat(q), most), True{}, hold) :
        Sigma<&2, &2, Nat, q2 =>
          K.P2({Bool.pick(U32, _,
            Bool.pick(U32, U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), U32.from_nat(q),
              U32.add(U32.from_nat(q), U32.add(U32.from_nat(need), U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)))))))),
            U32.from_nat(q)) == U32.from_nat(q2) : U32},
            K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, 65536n) == True{} : Bool})))>
      grown.some.if(U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)), k, q, need, most, hmost, hq_most, hneed, {==})

# Buffer b has size q*16384 for some q < 65536 with q <= most
def SizeBound(+m: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Sigma<&2, &2, Nat, q =>
    K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
      K.P2({Nat.is_lt(q, 65536n) == True{} : Bool}, Li.Le(q, U32.to_nat(most))))>

def size.bound.same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +most: U32,
  +e: {W.Size(m2, b) == W.Size(m, b) : Maybe<&2, U32>},
  sb: SizeBound(m, b, most)) -> SizeBound(m2, b, most):
  (+q, (hsz, (hlt, hle))) = sb
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, e, hsz), (hlt, hle)))

# LAW: SizeBound(m, b, most) implies q <= most for any q < 65536 witnessing W.Size(m, b) == Some{q*16384}
def size.bound.at(+m: Mm.Buffers, +b: U32, +most: U32, +q: Nat,
  sb: SizeBound(m, b, most),
  +hsz: {W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +hlt: {Nat.is_lt(q, 65536n) == True{} : Bool}) -> Li.Le(q, U32.to_nat(most)):
  (+q0, (hsz0, (+hlt0, hle0))) = sb
  +es : {Some{U32.mul(U32.from_nat(q), 16384)} == Some{U32.mul(U32.from_nat(q0), 16384)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Some{U32.mul(U32.from_nat(q), 16384)}, W.Size(m, b), Some{U32.mul(U32.from_nat(q0), 16384)},
      Equal.sym(Maybe<&2, U32>, W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, hsz), hsz0)
  +em : {U32.mul(U32.from_nat(q), 16384) == U32.mul(U32.from_nat(q0), 16384) : U32} =
    Equal.cong(Maybe<&2, U32>, U32, x => Maybe.default(&2, U32, x, 0),
      Some{U32.mul(U32.from_nat(q), 16384)}, Some{U32.mul(U32.from_nat(q0), 16384)}, es)
  +fq16 = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt))
  +fq0_16 = Wr.lt.fits.of(16n, q0, K.lt.le(q0, Q.times2(16n, 1n), hlt0))
  +eu : {U32.from_nat(q) == U32.from_nat(q0) : U32} =
    Equal.trans(U32, U32.from_nat(q), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q0),
      Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), div.mul.page(q, fq16)),
      Equal.trans(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.div(U32.mul(U32.from_nat(q0), 16384), 16384), U32.from_nat(q0),
        Equal.cong(U32, U32, u => U32.div(u, 16384), U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q0), 16384), em),
        div.mul.page(q0, fq0_16)))
  +eq_n : {q == q0 : Nat} =
    Equal.trans(Nat, q, U32.to_nat(U32.from_nat(q)), q0,
      Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, nat.to_nat.from(q, N.fits.more(16n, 16n, q, fq16))),
      Equal.trans(Nat, U32.to_nat(U32.from_nat(q)), U32.to_nat(U32.from_nat(q0)), q0,
        Equal.cong(U32, Nat, u => U32.to_nat(u), U32.from_nat(q), U32.from_nat(q0), eu),
        nat.to_nat.from(q0, N.fits.more(16n, 16n, q0, fq0_16))))
  %Equal.sym(Nat, q, q0, eq_n) : Li.Le(_, U32.to_nat(most))
  hle0

# Open-driver grants preservation and non-failure witnesses (in Data)

def GrantsKept(+gs_h: List<&2, Maybe<&2, Nat>>, +gs_out: List<&2, Maybe<&2, Nat>>) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs_h), {Sv.Spirv.grants(gs_out) == True{} : Bool}, Unit)

def OpenGrew(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool) -> Data:
  Bool.pick(Data, Sv.Spirv.grants(gs_h),
    Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {grew == True{} : Bool}, Unit),
    Unit)

def grants.kept(+gs_h: List<&2, Maybe<&2, Nat>>, +gs_out: List<&2, Maybe<&2, Nat>>,
  hk: GrantsKept(gs_h, gs_out),
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool}) -> {Sv.Spirv.grants(gs_out) == True{} : Bool}:
  %hgr : Bool.pick(Data, _, {Sv.Spirv.grants(gs_out) == True{} : Bool}, Unit)
  hk

def open.grew(+gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +most: U32, +grew: Bool,
  ho: OpenGrew(gs_h, pg, xv, most, grew),
  +hgr: {Sv.Spirv.grants(gs_h) == True{} : Bool},
  +hle: Li.Le(Nat.add(xv, pg), U32.to_nat(most))) -> {grew == True{} : Bool}:
  +h1 : Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {grew == True{} : Bool}, Unit) =
    (%hgr : Bool.pick(Data, _, Bool.pick(Data, Nat.is_le(Nat.add(xv, pg), U32.to_nat(most)), {grew == True{} : Bool}, Unit), Unit); ho)
  %hle : Bool.pick(Data, _, {grew == True{} : Bool}, Unit)
  h1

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
  OpenGrew(gs_h, pg, xv, most, True{}):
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
  +hgt: Li.Le(1n+U32.to_nat(most), Nat.add(xv, pg))) -> OpenGrew(gs_h, pg, xv, most, False{}):
  open.grew.no_le.if(Sv.Spirv.grants(gs_h), pg, xv, most, le.from.gt(Nat.add(xv, pg), U32.to_nat(most), hgt))

def grown.open.some(+k: Nat, +q: Nat, +need: Nat, +q2: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, 65536n) == True{} : Bool},
  +hle_qn: Li.Le(Nat.add(q, need), U32.to_nat(most)),
  +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Some{k}, U32.from_nat(q), U32.from_nat(need), most) : U32}) ->
  Li.Le(Nat.add(q, need), q2):
  +m_n = U32.to_nat(most)
  +rm = Nat.sub(m_n, q)
  +esub1 : {Nat.add(rm, q) == m_n : Nat} = nat.sub.add(m_n, q, hq_most)
  +hle_nr : Li.Le(need, rm) =
    Li.le([q, need, rm], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}],
      Li.E.v{1n}, Li.E.v{2n}, ((%Equal.sym(Nat, Nat.add(rm, q), m_n, esub1) : Li.Le(Nat.add(q, need), _); hle_qn), Unit{}), {==})
  +fm = N.fits.more(16n, 16n, m_n, Wr.lt.fits.of(16n, m_n, K.lt.le(m_n, Q.times2(16n, 1n), hmost)))
  +fneed = N.fits.more(16n, 16n, need, Wr.lt.fits.of(16n, need, K.lt.le(need, Q.times2(16n, 1n), hneed)))
  +frm : {N.fits(32n, rm) == True{} : Bool} =
    N.fits.le(32n, rm, m_n, (%esub1 : Li.Le(rm, _); Li.le([rm, q], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), fm)
  +eroom : {U32.sub(most, U32.from_nat(q)) == U32.from_nat(rm) : U32} =
    (%Na.from.to(most) : {U32.sub(_, U32.from_nat(q)) == U32.from_nat(rm) : U32}; u32.sub.nat(m_n, q, hq_most))
  +esmall : {U32.is_lt(U32.sub(most, U32.from_nat(q)), U32.from_nat(need)) == False{} : Bool} =
    (%Equal.sym(U32, U32.sub(most, U32.from_nat(q)), U32.from_nat(rm), eroom) : {U32.is_lt(_, U32.from_nat(need)) == False{} : Bool};
     Equal.trans(Bool, U32.is_lt(U32.from_nat(rm), U32.from_nat(need)), Nat.is_lt(rm, need), False{},
       u32.lt.nat(rm, need, frm, fneed), nat.lt.no(rm, need, hle_nr)))
  +rem = Nat.sub(rm, need)
  +esub2 : {Nat.add(rem, need) == rm : Nat} = nat.sub.add(rm, need, hle_nr)
  +frem : {N.fits(32n, rem) == True{} : Bool} =
    N.fits.le(32n, rem, rm, (%esub2 : Li.Le(rem, _); Li.le([rem, need], [], Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==})), frm)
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
  +fq2 = N.fits.more(16n, 16n, q2, Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2)))
  +fqexp = N.fits.le(32n, q_exp, m_n, hle_qexp_m, fm)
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
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hneed: {Nat.is_lt(need, 65536n) == True{} : Bool},
  +hle_qn: Li.Le(Nat.add(q, need), U32.to_nat(most)),
  +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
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
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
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
      +hneed_lt : {Nat.is_lt(need, 65536n) == True{} : Bool} =
        K.le.lt(need, 65536n,
          Li.le([need, q, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
            Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n},
            ((%Equal.sym(Nat, Nat.add(need, q), sum, nat.sub.add(sum, q, hle_qsum)) : Li.Le(1n+_, 65536n); K.lt.le(sum, 65536n, hsum_lt)), Unit{}), {==}))
      +hle_qn : Li.Le(Nat.add(q, need), U32.to_nat(most)) =
        (%Equal.sym(Nat, Nat.add(q, need), sum, eq_qn) : Li.Le(_, U32.to_nat(most));
         %Equal.sym(Nat, sum, Nat.add(xv, pg), K.add.comm(pg, xv)) : Li.Le(_, U32.to_nat(most)); hle_m)
      +hle_sum_q2 : Li.Le(sum, q2) =
        (%eq_qn : Li.Le(_, q2); grown.open(gs_h, q, need, q2, most, hgr, hmost, hq_most, hneed_lt, hle_qn, hlt_q2, eq2))
      Equal.trans(Bool, False{}, Nat.is_lt(q2, sum), True{},
        Equal.sym(Bool, Nat.is_lt(q2, sum), False{}, nat.lt.no(q2, sum, hle_sum_q2)), hlt_fail)

def open.grew.host_fail.if1(b: Bool, +gs_h: List<&2, Maybe<&2, Nat>>, +pg: Nat, +xv: Nat, +q: Nat, +q2: Nat, +most: U32,
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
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
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hq_most: Li.Le(q, U32.to_nat(most)),
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hlt_fail: {Nat.is_lt(q2, Nat.add(pg, xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32}) ->
  OpenGrew(gs_h, pg, xv, most, False{}):
  open.grew.host_fail.if1(Sv.Spirv.grants(gs_h), gs_h, pg, xv, q, q2, most,
    hmost, hq_most, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2, {==})

def mul16384.le(+q1: Nat, +q2: Nat, +hle: Li.Le(q1, q2), +fq2: {N.fits(16n, q2) == True{} : Bool}) ->
  {U32.is_le(U32.mul(U32.from_nat(q1), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool}:
  +fq1 = N.fits.le(16n, q1, q2, hle, fq2)
  +em1 : {U32.mul(U32.from_nat(q1), 16384) == U32.from_nat(Nat.mul(q1, 16384n)) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q1), 16384), Gr.U(Nat.mul(q1, 16384n)), U32.from_nat(Nat.mul(q1, 16384n)),
      Wr.u32.mul.nat(q1, 16384n, N.fits.more(16n, 16n, q1, fq1)),
      Equal.sym(U32, U32.from_nat(Nat.mul(q1, 16384n)), Gr.U(Nat.mul(q1, 16384n)), N.u32.from(Nat.mul(q1, 16384n))))
  +em2 : {U32.mul(U32.from_nat(q2), 16384) == U32.from_nat(Nat.mul(q2, 16384n)) : U32} =
    Equal.trans(U32, U32.mul(U32.from_nat(q2), 16384), Gr.U(Nat.mul(q2, 16384n)), U32.from_nat(Nat.mul(q2, 16384n)),
      Wr.u32.mul.nat(q2, 16384n, N.fits.more(16n, 16n, q2, fq2)),
      Equal.sym(U32, U32.from_nat(Nat.mul(q2, 16384n)), Gr.U(Nat.mul(q2, 16384n)), N.u32.from(Nat.mul(q2, 16384n))))
  +fm1 : {N.fits(32n, Nat.mul(q1, 16384n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q1, 16384n), Q.times2(14n, q1), Fr.mul.times2(14n, q1)) : {N.fits(32n, _) == True{} : Bool};
     N.fits.more(30n, 2n, Q.times2(14n, q1), Fr.fits.times2(14n, 16n, q1, fq1)))
  +fm2 : {N.fits(32n, Nat.mul(q2, 16384n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(q2, 16384n), Q.times2(14n, q2), Fr.mul.times2(14n, q2)) : {N.fits(32n, _) == True{} : Bool};
     N.fits.more(30n, 2n, Q.times2(14n, q2), Fr.fits.times2(14n, 16n, q2, fq2)))
  %Equal.sym(U32, U32.mul(U32.from_nat(q1), 16384), U32.from_nat(Nat.mul(q1, 16384n)), em1) : {U32.is_le(_, U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(U32.from_nat(q2), 16384), U32.from_nat(Nat.mul(q2, 16384n)), em2) : {U32.is_le(U32.from_nat(Nat.mul(q1, 16384n)), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_le(U32.from_nat(Nat.mul(q1, 16384n)), U32.from_nat(Nat.mul(q2, 16384n))), Nat.is_le(Nat.mul(q1, 16384n), Nat.mul(q2, 16384n)), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(U32.from_nat(Nat.mul(q1, 16384n)), U32.from_nat(Nat.mul(q2, 16384n))), Nat.cmp(Nat.mul(q1, 16384n), Nat.mul(q2, 16384n)),
      Su.cmp(Nat.mul(q1, 16384n), Nat.mul(q2, 16384n), fm1, fm2)),
    Fr.mul.le.l(q1, q2, 16384n, hle))

# 4b. Preserving St.Words, St.Counts, Fr.Room, Fr.Calls, W.Holds across Hs.Resize

def words.resize.same(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +i: Nat,
  +sz1: U32, +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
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
  +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne: {U32.is_eq(c, b) == False{} : Bool},
  h: W.Holds(m, c, k, lo, hi)) -> W.Holds(Hs.Resize(m, b, sz2, tws, tcs), c, k, lo, hi):
  (rlo, rhi) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m, b, sz2, tws, tcs), c, k), Me.Read(m, c, k), Some{lo},
     Hs.resize.read.other(m, b, c, k, sz2, tws, tcs, hne), rlo),
   Equal.trans(Maybe<&2, U32>, Me.Read(Hs.Resize(m, b, sz2, tws, tcs), c, U32.add(k, 1)), Me.Read(m, c, U32.add(k, 1)), Some{hi},
     Hs.resize.read.other(m, b, c, U32.add(k, 1), sz2, tws, tcs, hne), rhi))

def words.resize.other(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m: Mm.Buffers, +b: U32, +c: U32, +i: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne: {U32.is_eq(c, b) == False{} : Bool},
  h: St.Words(ws, n, m, c, i)) -> St.Words(ws, n, Hs.Resize(m, b, sz2, tws, tcs), c, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, hh}}}, more}:
      ((lo, (hi, (hr, holds.resize.other(m, b, c, St.At(i), lo, hi, sz2, tws, tcs, hne, hh)))),
       words.resize.other(rest, n, m, b, c, 1n+i, sz2, tws, tcs, hne, more))

def counts.resize.other(+m: Mm.Buffers, +b: U32, +c: U32, +j: Nat, +pg: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool}, +hnec: {U32.is_eq(c, b) == False{} : Bool},
  h: St.Counts(m, c, j, pg)) -> St.Counts(Hs.Resize(m, b, sz2, tws, tcs), c, j, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(Hs.Resize(m, b, sz2, tws, tcs), c), W.Size(m, c), Some{U32.mul(U32.from_nat(q), 16384)},
     Hs.resize.size.other(m, b, c, sz2, tws, tcs, hnec), sz),
    (holds.resize.other(m, b, 0, St.At(j), U32.from_nat(pg), 0, sz2, tws, tcs, hne0, hp),
     holds.resize.other(m, b, 0, St.At(1n+j), U32.from_nat(q), 0, sz2, tws, tcs, hne0, hq))))))

def room.resize.other(+m: Mm.Buffers, +b: U32, +top: Nat,
  +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool},
  hr: Fr.Room(m, top)) -> Fr.Room(Hs.Resize(m, b, sz2, tws, tcs), top):
  (+q, (sz, (fq, le))) = hr
  (q, (Equal.trans(Maybe<&2, U32>, W.Size(Hs.Resize(m, b, sz2, tws, tcs), 0), W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)},
    Hs.resize.size.other(m, b, 0, sz2, tws, tcs, hne0), sz), (fq, le)))

def calls.resize.other(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b: U32,
  +sz2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +hne0: {U32.is_eq(0, b) == False{} : Bool},
  h: Fr.Calls(cs, n, top, m)) -> Fr.Calls(cs, n, top, Hs.Resize(m, b, sz2, tws, tcs)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d = List.length(&2, Fr.Saved, rest)
      ((hwle,
        (holds.resize.other(m, b, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), sz2, tws, tcs, hne0, hh),
         words.resize.other(ws, n, m, b, 0, Fr.Fp(d, top, bank), sz2, tws, tcs, hne0, hw))),
       calls.resize.other(rest, n, top, m, b, sz2, tws, tcs, hne0, more))

# 4c. Waking while preserving control words 4 and 5 (for Reg.put(q_reg, Ref.reg{2}))

def Woke45(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2(Ov.Reads(m2, 0, 4, ans), K.P2(Ov.Reads(m2, 0, 5, 0),
          Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}))))))>>>>>>

def idle45.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +g_r = Lo.big.move(m5, m_r, g5, Lo.size(Ov.Given(t), m5, m_r, 0, lr))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4c5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 4, ans, l, {==}, r4c)
  +r5_5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 5, 0, l, {==}, r5)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r0_r = Ov.stays(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), m_r, 0, 0,
    Lo.wrote(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), Lo.big.move(m5, Sv.Spirv.with_control(m5, 0, 0), g5, W.size(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), 0, Lo.wrote(m5, 0, 0, g5, {==}))), {==}),
    {==}, W.there(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), Lo.wrote(m5, 0, 0, g5, {==})))
  +one_r = Ov.after(m5, t, 1, 0, g5, {==}, {==}, one5)
  +r4c_r = Ov.after(m5, t, 4, ans, g5, {==}, {==}, r4c5)
  +r5_r = Ov.after(m5, t, 5, 0, g5, {==}, {==}, r5_5)
  +r4_r = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 3, 4), Me.Read(m5, 3, 4), Some{two}, Lo.other(Ov.Given(t), m5, m_r, 3, 4, lr, {==}), r4_5)
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (lall, ((g_r, (r0_r, (one_r, r4_r))), (r4c_r, (r5_r,
      (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
        Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t)))))))))))))

def idle45.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+m5, (e, (k, l))) = h
  idle45.of(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, n, g, nz, one, r4, r4c, r5, m5, e, k, l)

def idle45.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (+a, i) = h3
  idle45.in(c, m, pc, fp, alt, sp, two, acc, ans, ts, gs, xs, qs, most, a, ans, g, nz, one, r4, r4c, r5,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, ans, g, l, st, i, r4c))

def wake45.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  match up:
    case True{}:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), (r4c, (r5, (l, h))))))))))))
    case False{}:
      idle45.at(c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4, r4c, r5, l, Aw.word(m, 3, g, {==}))

def wake45(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +ans: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  k: Aw.Calm(m, two), r4c: Ov.Reads(m, 0, 4, ans), r5: Ov.Reads(m, 0, 5, 0), nz: Ov.Yes(U32.is_ne(fp, 0)),
  h: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  Woke45(c, m, pc, fp, alt, sp, two, acc, ans, gs, xs, qs, most):
  (g, (st, (one, r4))) = k
  (+up, (+left, (+b, (+ts, (l, h5))))) = h
  wake45.of(up, c, m, pc, fp, alt, sp, two, acc, ans, left, b, ts, gs, xs, qs, most, g, st, one, r4, r4c, r5, nz, l, h5)

# 4d. Host status-4 grow preserving concrete Resize(m5, b, q2*16384, tws, tcs) for b in {1, 2}

def GrowConcrete(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m5 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, Tr.Tree<Word(32n)>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs =>
      Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws_post =>
        K.P2(L.Le(k, 3n),
          K.P2(Lo.Lows(ws, m, m5),
            K.P2({Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
              K.P2(Lo.Lows(ws_post, Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), m_fin),
                K.P2(Aw.Calm(m_fin, two),
                  K.P2(Ov.Reads(m_fin, 0, 4, q2),
                    K.P2(Ov.Reads(m_fin, 0, 5, 0),
                      Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs))))))))>>>>>>>

def serve.grow.con.fin(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +m6: Mm.Buffers,
  +ws: List<&2, Lo.Low>, +k: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +sz1: U32, +q2: U32, +tws: Tr.Tree<Word(32n)>, +tcs: Tr.Tree<Mm.Cell>,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk: L.Le(k, 3n), l: Lo.Lows(ws, m, m5),
  hat: {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>},
  w4: {Me.Write(Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs), 0, 4, q2) == Some{m6} : Maybe<&2, Mm.Buffers>},
  hnext: Sigma<&2, &2, Mm.Buffers, m_fin => Sigma<&2, &2, List<&2, Lo.Low>, ws2 =>
    K.P2(Lo.Lows(ws2, m6, m_fin), K.P2(Aw.Calm(m_fin, two), K.P2(Ov.Reads(m_fin, 0, 4, q2), K.P2(Ov.Reads(m_fin, 0, 5, 0),
      Aw.At(Md.Steps(k, c, most), m_fin, U32.add(pc, 4), fp, alt, sp, two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs)))))>>) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, gs, xs, qs, most):
  (+m_fin, (+ws2, (l2, (hcalm_f, (r4c_f, (r5_f, hat_f)))))) = hnext
  +m_res = Hs.Resize(m5, b, U32.mul(q2, 16384), tws, tcs)
  +l_post = Lo.join([Lo.Low{4, q2}], ws2, m_res, m6, m_fin, (m6, ({==}, (w4, {==}))), l2)
  (k, (m5, (ws, (tws, (tcs, (m_fin, (List.append(&2, Lo.Low, [Lo.Low{4, q2}], ws2),
    (hk, (l, (hat, (l_post, (hcalm_f, (r4c_f, (r5_f, hat_f))))))))))))))

def serve.grow.con.split(+c: Md.Cfg, +m: Mm.Buffers, +m5: Mm.Buffers, +ws: List<&2, Lo.Low>, +ts: List<&2, Nat>, +k: Nat,
  +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hk: L.Le(k, 3n), ec: {Md.Steps(k, c, most) == Md.Serve(4, m5, b, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  l: Lo.Lows(ws, m, m5), +g5: Lo.Big(m5), one5: Ov.Reads(m5, 0, 1, 0), r5_5: Ov.Reads(m5, 0, 5, 0), r4_5: Ov.Reads(m5, 3, 4, two),
  hkept: Ov.Kept(m5, U32.add(pc, 4), fp, alt, sp, acc),
  buf5: Sigma<&2, &2, Tr.Tree<Word(32n)>, tws => Sigma<&2, &2, Tr.Tree<Mm.Cell>, tcs => {Mm.Buffers.at(m5, b) == Some{Mm.Buffer{sz1, tws, tcs}} : Maybe<&2, Mm.Buffer>}>>) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, gs, xs, qs, most):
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
  +egrow : {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{m6} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, q2, Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most), eq2) :
      {Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most) == Some{Sv.Spirv.with_control(Hs.Resize(m5, b, U32.mul(_, 16384), tws, tcs), 4, _)} : Maybe<&2, Mm.Buffers>};
     Hs.grow.step.ok(m5, b, n, Sv.Spirv.answer(gs), most, sz1, tws, tcs, hb, hat))
  +ec2 : {Md.Steps(k, c, most) == Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(k, c, most), Md.Pages(m5, b, n, Md.Rest{ts, gs, xs, qs}, most),
      Md.Next(m6, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}), ec,
      Equal.cong(Maybe<&2, Mm.Buffers>, Md.Cfg, mb => Md.Next.if(mb, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs}),
        Sv.Spirv.grow(m5, b, n, Sv.Spirv.answer(gs), most), Some{m6}, egrow))
  serve.grow.con.fin(c, m, m5, m6, ws, k, pc, fp, alt, sp, two, acc, b, sz1, q2, tws, tcs, gs, xs, qs, most, hk, l, hat, w4,
    Hs.next.at4(Md.Steps(k, c, most), m6, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs), xs, qs, U32.add(pc, 4), fp, alt, sp, two, acc, q2, ec2, g6, nz, one6, r4c6, r5_6, r4_6, hkept6))

def serve.grow.con(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +b: U32, +n: U32, +sz1: U32, +q2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hb: {U32.is_lt(b, 3) == True{} : Bool}, +hb0: {U32.is_eq(0, b) == False{} : Bool}, +hb3: {U32.is_eq(3, b) == False{} : Bool},
  +hsz: {W.Size(m, b) == Some{sz1} : Maybe<&2, U32>},
  +eq2: {q2 == Sv.Spirv.grown(Sv.Spirv.answer(gs), U32.div(sz1, 16384), n, most) : U32},
  nz: Ov.Yes(U32.is_ne(fp, 0)),
  hs: Hs.HostServed(c, m, pc, fp, alt, sp, two, acc, 4, b, n, gs, xs, qs, most)) ->
  GrowConcrete(c, m, pc, fp, alt, sp, two, acc, b, sz1, q2, gs, xs, qs, most):
  (+k, (+m5, (+ws, (+ts, (hk, (ec, (+l, (g5, (one5, (r5_5, (r4_5, hkept))))))))))) = hs
  +hsz5 = Equal.trans(Maybe<&2, U32>, W.Size(m5, b), W.Size(m, b), Some{sz1}, Lo.size(ws, m, m5, b, l), hsz)
  serve.grow.con.split(c, m, m5, ws, ts, k, pc, fp, alt, sp, two, acc, b, n, sz1, q2, gs, xs, qs, most,
    hb, hb0, hb3, eq2, nz, hk, ec, l, g5, one5, r5_5, r4_5, hkept, Hs.buf.split(Mm.Buffers.at(m5, b), sz1, hsz5))

# 4e. Combined Instr 5 (Host.put 4) + Instr 6 (Reg.put q_reg Ref.reg{2}) for b = 1 (cell) and b = 2 (flat)

def inv.grow.setq.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(17n), U32.from_nat(q2), 0, m2),
  +hle_pq: Li.Le(pg, q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz1: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(16n), U32.from_nat(pg), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hcalm: Aw.Calm(m, two), +hroom: Fr.Room(m, top),
  hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  harr: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m), r5: Ov.Reads(m, 0, 5, 0),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
      K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
        W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0)))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hgs_k = Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{17n}, (hgs, Unit{}), {==})
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{18n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hne_st = Equal.trans(Bool, Nat.is_eq(st, 17n), Nat.is_eq(17n, st), False{}, Q.neq.sym(st, 17n),
    K.lt.ne(17n, st, K.le.lt(17n, st, Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{18n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}))))
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q2), 16384)}, W.puts.size(m, 0, St.At(17n), U32.from_nat(q2), 0, m2, 1, p), hsz1)
  +hq2_h = W.puts.there(m, 0, St.At(17n), U32.from_nat(q2), 0, m2, {==}, p)
  +hcnt2 : St.Counts(m2, 1, 16n, pg) =
    (q2, (K.le.trans(pg, q, q2, hle_pq, hle_qq2), (hlt_q2, (hsz2,
      (holds.put.ctl.other(m, 17n, U32.from_nat(q2), 0, m2, 16n, U32.from_nat(pg), 0, p, {==}, {==}, {==}, hp0), hq2_h)))))
  (((St.calm.put.ctl(m, 17n, U32.from_nat(q2), 0, m2, two, p, {==}, {==}, hcalm),
     (Fr.room.put(m, 0, St.At(17n), U32.from_nat(q2), 0, m2, top, p, hroom),
      ((St.words.put.above(gs, m, 0, 17n, U32.from_nat(q2), 0, m2, n, 8n, p, {==}, hgs_k, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(17n), U32.from_nat(q2), 0, m2, n, 1, 0n, p, {==}, hmem),
         (hcnt2,
          St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
            +fws => fa => St.words.put.buf(fws, m, 0, St.At(17n), U32.from_nat(q2), 0, m2, n, 2, 0n, p, {==}, fa),
            +fpg => fc => counts.put.other(m, 17n, U32.from_nat(q2), 0, m2, 2, 18n, fpg, p, {==}, {==}, {==}, {==}, fc))))),
       (Rf.words.put.below(vs, m, 0, 17n, U32.from_nat(q2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
        Wr.calls.put.below(cs, n, top, m, 17n, U32.from_nat(q2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
    r5.put.ctl(m, 17n, U32.from_nat(q2), 0, m2, p, {==}, {==}, r5)),
   (holds.put.ctl.other(m, 17n, U32.from_nat(q2), 0, m2, st, lv, 0, p, {==}, hst_fit, hne_st, hlt),
    (hsz2, hq2_h)))

def step.host.grow.mem.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +k1: Nat, +k2: Nat, +left: U32, +b: Nat, +ts: List<&2, Nat>,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 1n),
  +s3_01: Bl.Same3(m, m1), +s2_01: SameBuf2(m, m1),
  +esz2_01: {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  +hle_pq: Li.Le(pg, q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz1: {W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m1, 0, St.At(16n), U32.from_nat(pg), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hcalm1: Aw.Calm(m1, two), hroom1: Fr.Room(m1, top),
  hgs_w1: St.Words(gs, n, m1, 0, 8n), hmem1: St.Words(ws, n, m1, 1, 0n),
  harr1: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m1),
  hvs_w1: St.Words(vs, n, m1, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls1: Fr.Calls(cs, n, top, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hup: Aw.Up(Md.Steps(k2, Md.Steps(k1, c, most), most), m1, left, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}),
  ins: S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 17, U32.from_nat(q2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(17n), U32.from_nat(q2), 0)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))),
            {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +pc2 = U32.add(U32.add(pc, 4), 4)
  +at2 = Aw.going(Md.Steps(k2, Md.Steps(k1, c, most), most), left, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc, m2, b, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, hup,
    D.none(58, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, 17, U32.from_nat(q2), 0, y1, y2, m1, False{}, pc2, fp, alt, U32.from_nat(sp), acc, 17, U32.from_nat(q2), 0, fp, m2,
      ins, Ch.set(two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, 17, U32.from_nat(q2), 0, y1, y2, m1, m2, hp), ({==}, {==})))
  +res = inv.grow.setq.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, m1, m2, hp, hle_pq, hle_qq2, hlt_q2, hsz1, hp0, hgs, hvs, ht_hi, hsp, hcalm1, hroom1, hgs_w1, hmem1, harr1, hvs_w1, hcalls1, r5_1, hlt1)
  +hi2 = p2.fst(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))), res)
  +hpost2 = p2.snd(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))), res)
  +esz2_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), W.puts.size(m1, 0, St.At(17n), U32.from_nat(q2), 0, m2, 2, hp), esz2_01)
  +ktot = Nat.add(k1, 1n+k2)
  +ecfg : {Md.Steps(ktot, c, most) == Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 1n+k2), c, most), Md.Steps(1n+k2, Md.Steps(k1, c, most), most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most),
      Hs.steps.add(k1, 1n+k2, c, most), Sp.steps.succ(k2, Md.Steps(k1, c, most), most))
  (ktot, (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{5n}, (hk1, (hk2, Unit{})), {==}),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m1, 0, St.At(17n), U32.from_nat(q2), 0, m2, hp, {==}), s3_01),
      (same2.trans(m, m1, m2, s2_01, same2.put(m1, 0, St.At(17n), U32.from_nat(q2), 0, m2, hp, {==})),
       (hi2, ((hpost2, esz2_02),
         %Equal.sym(Md.Cfg, Md.Steps(ktot, c, most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most), ecfg) :
           Aw.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs);
         at2)))))))

def step.host.grow.mem.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +s3_f: Bl.Same3(m, m_fin), +s2_f: SameBuf2(m, m_fin),
  +esz2_f: {W.Size(m_fin, 2) == W.Size(m, 2) : Maybe<&2, U32>},
  +hle_pq: Li.Le(pg, q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz_f: {W.Size(m_fin, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp_f: W.Holds(m_fin, 0, St.At(16n), U32.from_nat(pg), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hroom_f: Fr.Room(m_fin, top),
  hgs_wf: St.Words(gs, n, m_fin, 0, 8n), hmem_f: St.Words(ws, n, m_fin, 1, 0n),
  harr_f: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m_fin),
  hvs_wf: St.Words(vs, n, m_fin, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls_f: Fr.Calls(cs, n, top, m_fin),
  hlt_f: W.Holds(m_fin, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 17, U32.from_nat(q2), 0, y1, y2),
  woke: Woke45(Md.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, U32.from_nat(q2), Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))),
            {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (+k2, (+m1, (+ws2, (+left, (+b, (+ts, (+hk2, (+lw2, (calm1, (r4c_1, (+r5_1, hup))))))))))) = woke
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +s3_01 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m1, 3), Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws2, m_fin, m1, lw2), s3_f)
  +s2_01 = same2.trans(m, m_fin, m1, s2_f, same2.low(ws2, m_fin, m1, lw2))
  +esz2_01 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 2), W.Size(m_fin, 2), W.Size(m, 2), Lo.size(ws2, m_fin, m1, 2, lw2), esz2_f)
  +hroom1 = Fr.room.low(ws2, m_fin, m1, top, lw2, hroom_f)
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hf_vs = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m_fin, top, hroom_f))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m_fin, top, st, hroom_f, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsz1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 1), W.Size(m_fin, 1), Some{U32.mul(U32.from_nat(q2), 16384)}, Lo.size(ws2, m_fin, m1, 1, lw2), hsz_f)
  +hp1 = holds.low.ctl(ws2, m_fin, m1, 16n, U32.from_nat(pg), 0, lw2, {==}, {==}, hp_f)
  +hgs_w1 = St.words.low.ctl(gs, ws2, n, m_fin, m1, 8n, lw2, {==}, hgs_f, hgs_wf)
  +hmem1 = St.words.low(ws, ws2, n, m_fin, m1, 1, 0n, lw2, {==}, hmem_f)
  +harr1 = St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m_fin, m1, harr_f,
    +fws => fa => St.words.low(fws, ws2, n, m_fin, m1, 2, 0n, lw2, {==}, fa),
    +fpg => fc => St.counts.low(ws2, m_fin, m1, 2, 18n, fpg, lw2, {==}, {==}, fc))
  +hvs_w1 = St.words.low.ctl(vs, ws2, n, m_fin, m1, fp, lw2, h6f, hf_vs, hvs_wf)
  +hcalls1 = Fr.calls.low(cs, n, top, ws2, m_fin, m1, lw2, hroom_f, hsp16, hcalls_f)
  +hlt1 = holds.low.ctl(ws2, m_fin, m1, st, lv, 0, lw2, hge6_st, hst_fit, hlt_f)
  +h17_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{18n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
  step.host.grow.mem.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m_fin, m1, pc, acc, k1, k2, left, b, ts, gs_h, xs, qs, most,
    hk1, hk2, s3_01, s2_01, esz2_01, hle_pq, hle_qq2, hlt_q2, hsz1, hp1, hgs, hvs, ht_hi, hsp, calm1, hroom1, hgs_w1, hmem1, harr1, hvs_w1, hcalls1, r5_1, hlt1, hup,
    fins_q(m1)(s3_01)(r4c_1)(r5_1), Fr.room.can(m1, top, 17n, U32.from_nat(q2), 0, hroom1, h17_end))

def step.host.grow.mem.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz_le: {U32.is_le(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hp0: W.Holds(m, 0, St.At(16n), U32.from_nat(pg), 0),
  +hroom: Fr.Room(m, top), hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  harr: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 17, U32.from_nat(q2), 0, y1, y2),
  gc: GrowConcrete(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, 1, U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), gs_h, xs, qs, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))),
            {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (+k1, (+m5, (+ws1, (+tws, (+tcs, (+m_fin, (+ws_p, (+hk1, (+l1, (+hat5, (+l_p, (calm_f, (r4c_f, (r5_f, hat_f)))))))))))))) = gc
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +sz1 = U32.mul(U32.from_nat(q), 16384)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +m_res = Hs.Resize(m5, 1, sz2, tws, tcs)
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hf_vs = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  # Across l1: m -> m5
  +s3_5 = Bl.same3.low(ws1, m, m5, l1)
  +s2_5 = same2.low(ws1, m, m5, l1)
  +esz2_5 = Lo.size(ws1, m, m5, 2, l1)
  +hroom5 = Fr.room.low(ws1, m, m5, top, l1, hroom)
  +hp5 = holds.low.ctl(ws1, m, m5, 16n, U32.from_nat(pg), 0, l1, {==}, {==}, hp0)
  +hgs_w5 = St.words.low.ctl(gs, ws1, n, m, m5, 8n, l1, {==}, hgs_f, hgs_w)
  +hmem5 = St.words.low(ws, ws1, n, m, m5, 1, 0n, l1, {==}, hmem)
  +harr5 = St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m5, harr,
    +fws => fa => St.words.low(fws, ws1, n, m, m5, 2, 0n, l1, {==}, fa),
    +fpg => fc => St.counts.low(ws1, m, m5, 2, 18n, fpg, l1, {==}, {==}, fc))
  +hvs_w5 = St.words.low.ctl(vs, ws1, n, m, m5, fp, l1, h6f, hf_vs, hvs_w)
  +hcalls5 = Fr.calls.low(cs, n, top, ws1, m, m5, l1, hroom, hsp16, hcalls)
  +hlt5 = holds.low.ctl(ws1, m, m5, st, lv, 0, l1, hge6_st, hst_fit, hlt)
  # Across Resize(m5, 1, sz2, tws, tcs): m5 -> m_res
  +s3_r = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_res, 3), Mm.Buffers.at(m5, 3), Mm.Buffers.at(m, 3), Hs.resize.at.other(m5, 1, 3, sz2, tws, tcs, {==}), s3_5)
  +s2_r = same2.trans(m, m5, m_res, s2_5, same2.resize.other(m5, 1, sz2, tws, tcs, {==}))
  +esz2_r = Equal.trans(Maybe<&2, U32>, W.Size(m_res, 2), W.Size(m5, 2), W.Size(m, 2), Hs.resize.size.other(m5, 1, 2, sz2, tws, tcs, {==}), esz2_5)
  +hsz_r = Hs.resize.size.same(m5, 1, sz2, tws, tcs)
  +hroom_r = room.resize.other(m5, 1, top, sz2, tws, tcs, {==}, hroom5)
  +hp_r = holds.resize.other(m5, 1, 0, St.At(16n), U32.from_nat(pg), 0, sz2, tws, tcs, {==}, hp5)
  +hgs_wr = words.resize.other(gs, n, m5, 1, 0, 8n, sz2, tws, tcs, {==}, hgs_w5)
  +hmem_r = words.resize.same(ws, n, m5, 1, 0n, sz1, sz2, tws, tcs, hat5, hsz_le, hmem5)
  +harr_r = St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m5, m_res, harr5,
    +fws => fa => words.resize.other(fws, n, m5, 1, 2, 0n, sz2, tws, tcs, {==}, fa),
    +fpg => fc => counts.resize.other(m5, 1, 2, 18n, fpg, sz2, tws, tcs, {==}, {==}, fc))
  +hvs_wr = words.resize.other(vs, n, m5, 1, 0, fp, sz2, tws, tcs, {==}, hvs_w5)
  +hcalls_r = calls.resize.other(cs, n, top, m5, 1, sz2, tws, tcs, {==}, hcalls5)
  +hlt_r = holds.resize.other(m5, 1, 0, St.At(st), lv, 0, sz2, tws, tcs, {==}, hlt5)
  # Across l_p: m_res -> m_fin
  +s3_f = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m_res, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws_p, m_res, m_fin, l_p), s3_r)
  +s2_f = same2.trans(m, m_res, m_fin, s2_r, same2.low(ws_p, m_res, m_fin, l_p))
  +esz2_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m_res, 2), W.Size(m, 2), Lo.size(ws_p, m_res, m_fin, 2, l_p), esz2_r)
  +hsz_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m_res, 1), Some{sz2}, Lo.size(ws_p, m_res, m_fin, 1, l_p), hsz_r)
  +hroom_f = Fr.room.low(ws_p, m_res, m_fin, top, l_p, hroom_r)
  +hp_f = holds.low.ctl(ws_p, m_res, m_fin, 16n, U32.from_nat(pg), 0, l_p, {==}, {==}, hp_r)
  +hgs_wf = St.words.low.ctl(gs, ws_p, n, m_res, m_fin, 8n, l_p, {==}, hgs_f, hgs_wr)
  +hmem_f = St.words.low(ws, ws_p, n, m_res, m_fin, 1, 0n, l_p, {==}, hmem_r)
  +harr_f = St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m_res, m_fin, harr_r,
    +fws => fa => St.words.low(fws, ws_p, n, m_res, m_fin, 2, 0n, l_p, {==}, fa),
    +fpg => fc => St.counts.low(ws_p, m_res, m_fin, 2, 18n, fpg, l_p, {==}, {==}, fc))
  +hvs_wf = St.words.low.ctl(vs, ws_p, n, m_res, m_fin, fp, l_p, h6f, hf_vs, hvs_wr)
  +hcalls_f = Fr.calls.low(cs, n, top, ws_p, m_res, m_fin, l_p, hroom_r, hsp16, hcalls_r)
  +hlt_f = holds.low.ctl(ws_p, m_res, m_fin, st, lv, 0, l_p, hge6_st, hst_fit, hlt_r)
  +nz_f = Fr.fp.ne0(m_fin, sp, top, bank, hroom_f, hsp, htop)
  step.host.grow.mem.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, gs_h, xs, qs, most,
    hk1, s3_f, s2_f, esz2_f, hle_pq, hle_qq2, hlt_q2, hsz_f, hp_f, hgs, hvs, ht_hi, hsp, hroom_f, hgs_wf, hmem_f, harr_f, hvs_wf, hcalls_f, hlt_f, fins_q,
    wake45(Md.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(q2), Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, calm_f, r4c_f, r5_f, nz_f, hat_f))

# LAW: Host.put(4, 1, need) + Reg.put(17, Ref.reg{2}) grows cell buffer 1 to q2 pages and restores Inv5 in <= 5 steps
def step.host.grow.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +need: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(need), most) : U32},
  +hsz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(16n), U32.from_nat(pg), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 70, 0, 4, 1, 0, U32.from_nat(need), 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 17, U32.from_nat(q2), 0, y1, y2)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0))),
            {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  ((hcalm, (+hroom, ((hgs_w, (hmem, (_, harr))), (hvs_w, hcalls)))), r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hroom, hsp, htop)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +fq2 = Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2))
  +ediv = div.mul.page(q, fq)
  +eq2_sz : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(need), most) : U32} =
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), ediv) : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, U32.from_nat(need), most) : U32}; eq2)
  step.host.grow.mem.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, pc, acc, gs_h, xs, qs, most,
    hle_pq, hle_qq2, hlt_q2, mul16384.le(q, q2, hle_qq2, fq2), hgs, hvs, ht_hi, hsp, hp0, hroom, hgs_w, hmem, harr, hvs_w, hcalls, hlt, fins_q,
    serve.grow.con(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 1, U32.from_nat(need), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), gs_h, xs, qs, most,
      {==}, {==}, {==}, hsz, eq2_sz, nz,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, 1, 0, U32.from_nat(need), 0, gs_h, xs, qs, most, hcalm, r5, nz, hat, fins_h)))

# Symmetric version for buffer 2 (flat arrays, p_reg = 18, q_reg = 19)

def inv.grow.setq.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(19n), U32.from_nat(q2), 0, m2),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz2_m: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hcalm: Aw.Calm(m, two), +hroom: Fr.Room(m, top),
  hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  hcnt: St.Counts(m, 1, 16n, pg), hfmem: St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, 0n),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m), r5: Ov.Reads(m, 0, 5, 0),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
      K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
        W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0)))):
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +hgs_k = Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{19n}, (hgs, Unit{}), {==})
  +hfp_lt = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hne_st = Equal.trans(Bool, Nat.is_eq(st, 19n), Nat.is_eq(19n, st), False{}, Q.neq.sym(st, 19n),
    K.lt.ne(19n, st, K.le.lt(19n, st, Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{20n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==}))))
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m, 2), Some{U32.mul(U32.from_nat(q2), 16384)}, W.puts.size(m, 0, St.At(19n), U32.from_nat(q2), 0, m2, 2, p), hsz2_m)
  +hq2_h = W.puts.there(m, 0, St.At(19n), U32.from_nat(q2), 0, m2, {==}, p)
  +hfcnt2 : St.Counts(m2, 2, 18n, fpg) =
    (q2, (K.le.trans(fpg, q, q2, hle_pq, hle_qq2), (hlt_q2, (hsz2,
      (holds.put.ctl.other(m, 19n, U32.from_nat(q2), 0, m2, 18n, U32.from_nat(fpg), 0, p, {==}, {==}, {==}, hp0), hq2_h)))))
  +harr2 : St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m2) =
    (St.words.put.buf(fws, m, 0, St.At(19n), U32.from_nat(q2), 0, m2, n, 2, 0n, p, {==}, hfmem), hfcnt2)
  (((St.calm.put.ctl(m, 19n, U32.from_nat(q2), 0, m2, two, p, {==}, {==}, hcalm),
     (Fr.room.put(m, 0, St.At(19n), U32.from_nat(q2), 0, m2, top, p, hroom),
      ((St.words.put.above(gs, m, 0, 19n, U32.from_nat(q2), 0, m2, n, 8n, p, {==}, hgs_k, hgs_w),
        (St.words.put.buf(ws, m, 0, St.At(19n), U32.from_nat(q2), 0, m2, n, 1, 0n, p, {==}, hmem),
         (counts.put.other(m, 19n, U32.from_nat(q2), 0, m2, 1, 16n, pg, p, {==}, {==}, {==}, {==}, hcnt),
          harr2))),
       (Rf.words.put.below(vs, m, 0, 19n, U32.from_nat(q2), 0, m2, n, fp, p, {==}, hfp_fit, hfp_lt, hvs_w),
        Wr.calls.put.below(cs, n, top, m, 19n, U32.from_nat(q2), 0, m2, p, {==}, hroom, hsp16, {==}, hcalls))))),
    r5.put.ctl(m, 19n, U32.from_nat(q2), 0, m2, p, {==}, {==}, r5)),
   (holds.put.ctl.other(m, 19n, U32.from_nat(q2), 0, m2, st, lv, 0, p, {==}, hst_fit, hne_st, hlt),
    (hsz2, hq2_h)))

def step.host.grow.flat.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +k1: Nat, +k2: Nat, +left: U32, +b: Nat, +ts: List<&2, Nat>,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +hk2: L.Le(k2, 1n),
  +s3_01: Bl.Same3(m, m1), +s2_01: SameBuf2(m, m1),
  +esz1_01: {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>},
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz2_1: {W.Size(m1, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m1, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hcalm1: Aw.Calm(m1, two), hroom1: Fr.Room(m1, top),
  hgs_w1: St.Words(gs, n, m1, 0, 8n), hmem1: St.Words(ws, n, m1, 1, 0n),
  hcnt1: St.Counts(m1, 1, 16n, pg), hfmem1: St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m1, 2, 0n),
  hvs_w1: St.Words(vs, n, m1, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls1: Fr.Calls(cs, n, top, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hup: Aw.Up(Md.Steps(k2, Md.Steps(k1, c, most), most), m1, left, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs}),
  ins: S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 19, U32.from_nat(q2), 0, y1, y2),
  can: W.Can.two(m1, 0, St.At(19n), U32.from_nat(q2), 0)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))),
            {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +pc2 = U32.add(U32.add(pc, 4), 4)
  +at2 = Aw.going(Md.Steps(k2, Md.Steps(k1, c, most), most), left, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, m1, pc2, fp, alt, U32.from_nat(sp), acc, m2, b, ts, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, hup,
    D.none(58, two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, 19, U32.from_nat(q2), 0, y1, y2, m1, False{}, pc2, fp, alt, U32.from_nat(sp), acc, 19, U32.from_nat(q2), 0, fp, m2,
      ins, Ch.set(two, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, 19, U32.from_nat(q2), 0, y1, y2, m1, m2, hp), ({==}, {==})))
  +res = inv.grow.setq.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, m1, m2, hp, hle_pq, hle_qq2, hlt_q2, hsz2_1, hp0, hgs, hvs, ht_hi, hsp, hcalm1, hroom1, hgs_w1, hmem1, hcnt1, hfmem1, hvs_w1, hcalls1, r5_1, hlt1)
  +hi2 = p2.fst(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))), res)
  +hpost2 = p2.snd(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m2),
    K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(sp, top, bank))), lv, 0), K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))), res)
  +esz1_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), W.puts.size(m1, 0, St.At(19n), U32.from_nat(q2), 0, m2, 1, hp), esz1_01)
  +ktot = Nat.add(k1, 1n+k2)
  +ecfg : {Md.Steps(ktot, c, most) == Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most) : Md.Cfg} =
    Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 1n+k2), c, most), Md.Steps(1n+k2, Md.Steps(k1, c, most), most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most),
      Hs.steps.add(k1, 1n+k2, c, most), Sp.steps.succ(k2, Md.Steps(k1, c, most), most))
  (ktot, (m2,
    (Li.le([k1, k2], [Li.Two{Li.E.v{0n}, Li.E.k{3n}}, Li.Two{Li.E.v{1n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{5n}, (hk1, (hk2, Unit{})), {==}),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m1, 0, St.At(19n), U32.from_nat(q2), 0, m2, hp, {==}), s3_01),
      (same2.trans(m, m1, m2, s2_01, same2.put(m1, 0, St.At(19n), U32.from_nat(q2), 0, m2, hp, {==})),
       (hi2, ((hpost2, esz1_02),
         %Equal.sym(Md.Cfg, Md.Steps(ktot, c, most), Md.Step(Md.Steps(k2, Md.Steps(k1, c, most), most), most), ecfg) :
           Aw.At(_, m2, pc2, fp, alt, U32.from_nat(sp), two, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs);
         at2)))))))

def step.host.grow.flat.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +m_fin: Mm.Buffers, +pc: U32, +acc: U32, +k1: Nat,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, 3n), +s3_f: Bl.Same3(m, m_fin), +s2_f: SameBuf2(m, m_fin),
  +esz1_f: {W.Size(m_fin, 1) == W.Size(m, 1) : Maybe<&2, U32>},
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz_f: {W.Size(m_fin, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
  hp_f: W.Holds(m_fin, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hroom_f: Fr.Room(m_fin, top),
  hgs_wf: St.Words(gs, n, m_fin, 0, 8n), hmem_f: St.Words(ws, n, m_fin, 1, 0n),
  hcnt_f: St.Counts(m_fin, 1, 16n, pg), hfmem_f: St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m_fin, 2, 0n),
  hvs_wf: St.Words(vs, n, m_fin, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls_f: Fr.Calls(cs, n, top, m_fin),
  hlt_f: W.Holds(m_fin, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 19, U32.from_nat(q2), 0, y1, y2),
  woke: Woke45(Md.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, U32.from_nat(q2), Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))),
            {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  (+k2, (+m1, (+ws2, (+left, (+b, (+ts, (+hk2, (+lw2, (calm1, (r4c_1, (+r5_1, hup))))))))))) = woke
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +s3_01 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m1, 3), Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws2, m_fin, m1, lw2), s3_f)
  +s2_01 = same2.trans(m, m_fin, m1, s2_f, same2.low(ws2, m_fin, m1, lw2))
  +esz1_01 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 1), W.Size(m_fin, 1), W.Size(m, 1), Lo.size(ws2, m_fin, m1, 1, lw2), esz1_f)
  +hroom1 = Fr.room.low(ws2, m_fin, m1, top, lw2, hroom_f)
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hf_vs = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m_fin, top, hroom_f))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m_fin, top, st, hroom_f, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsz2_1 = Equal.trans(Maybe<&2, U32>, W.Size(m1, 2), W.Size(m_fin, 2), Some{U32.mul(U32.from_nat(q2), 16384)}, Lo.size(ws2, m_fin, m1, 2, lw2), hsz_f)
  +hp1 = holds.low.ctl(ws2, m_fin, m1, 18n, U32.from_nat(fpg), 0, lw2, {==}, {==}, hp_f)
  +hgs_w1 = St.words.low.ctl(gs, ws2, n, m_fin, m1, 8n, lw2, {==}, hgs_f, hgs_wf)
  +hmem1 = St.words.low(ws, ws2, n, m_fin, m1, 1, 0n, lw2, {==}, hmem_f)
  +hcnt1 = St.counts.low(ws2, m_fin, m1, 1, 16n, pg, lw2, {==}, {==}, hcnt_f)
  +hfmem1 = St.words.low(fws, ws2, n, m_fin, m1, 2, 0n, lw2, {==}, hfmem_f)
  +hvs_w1 = St.words.low.ctl(vs, ws2, n, m_fin, m1, fp, lw2, h6f, hf_vs, hvs_wf)
  +hcalls1 = Fr.calls.low(cs, n, top, ws2, m_fin, m1, lw2, hroom_f, hsp16, hcalls_f)
  +hlt1 = holds.low.ctl(ws2, m_fin, m1, st, lv, 0, lw2, hge6_st, hst_fit, hlt_f)
  +h19_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{20n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
  step.host.grow.flat.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m1, pc, acc, k1, k2, left, b, ts, gs_h, xs, qs, most,
    hk1, hk2, s3_01, s2_01, esz1_01, hle_pq, hle_qq2, hlt_q2, hsz2_1, hp1, hgs, hvs, ht_hi, hsp, calm1, hroom1, hgs_w1, hmem1, hcnt1, hfmem1, hvs_w1, hcalls1, r5_1, hlt1, hup,
    fins_q(m1)(s3_01)(r4c_1)(r5_1), Fr.room.can(m1, top, 19n, U32.from_nat(q2), 0, hroom1, h19_end))

def step.host.grow.flat.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hsz_le: {U32.is_le(U32.mul(U32.from_nat(q), 16384), U32.mul(U32.from_nat(q2), 16384)) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hp0: W.Holds(m, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0),
  +hroom: Fr.Room(m, top), hgs_w: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  hcnt: St.Counts(m, 1, 16n, pg), hfmem: St.Words(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), n, m, 2, 0n),
  hvs_w: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 19, U32.from_nat(q2), 0, y1, y2),
  gc: GrowConcrete(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, 2, U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), gs_h, xs, qs, most)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))),
            {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  (+k1, (+m5, (+ws1, (+tws, (+tcs, (+m_fin, (+ws_p, (+hk1, (+l1, (+hat5, (+l_p, (calm_f, (r4c_f, (r5_f, hat_f)))))))))))))) = gc
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +sz1 = U32.mul(U32.from_nat(q), 16384)
  +sz2 = U32.mul(U32.from_nat(q2), 16384)
  +m_res = Hs.Resize(m5, 2, sz2, tws, tcs)
  +hgs_f = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs), 8n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs)], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +h6f = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hf_vs = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hst_fit = Fr.room.fits(m, top, st, hroom, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
  +hge6_st = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  # Across l1: m -> m5
  +s3_5 = Bl.same3.low(ws1, m, m5, l1)
  +s2_5 = same2.low(ws1, m, m5, l1)
  +esz1_5 = Lo.size(ws1, m, m5, 1, l1)
  +hroom5 = Fr.room.low(ws1, m, m5, top, l1, hroom)
  +hp5 = holds.low.ctl(ws1, m, m5, 18n, U32.from_nat(fpg), 0, l1, {==}, {==}, hp0)
  +hgs_w5 = St.words.low.ctl(gs, ws1, n, m, m5, 8n, l1, {==}, hgs_f, hgs_w)
  +hmem5 = St.words.low(ws, ws1, n, m, m5, 1, 0n, l1, {==}, hmem)
  +hcnt5 = St.counts.low(ws1, m, m5, 1, 16n, pg, l1, {==}, {==}, hcnt)
  +hfmem5 = St.words.low(fws, ws1, n, m, m5, 2, 0n, l1, {==}, hfmem)
  +hvs_w5 = St.words.low.ctl(vs, ws1, n, m, m5, fp, l1, h6f, hf_vs, hvs_w)
  +hcalls5 = Fr.calls.low(cs, n, top, ws1, m, m5, l1, hroom, hsp16, hcalls)
  +hlt5 = holds.low.ctl(ws1, m, m5, st, lv, 0, l1, hge6_st, hst_fit, hlt)
  # Across Resize(m5, 2, sz2, tws, tcs): m5 -> m_res (preserves BufWords 2 via same2.resize.same!)
  +s3_r = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_res, 3), Mm.Buffers.at(m5, 3), Mm.Buffers.at(m, 3), Hs.resize.at.other(m5, 2, 3, sz2, tws, tcs, {==}), s3_5)
  +s2_r = same2.trans(m, m5, m_res, s2_5, same2.resize.same(m5, sz1, sz2, tws, tcs, hat5))
  +esz1_r = Equal.trans(Maybe<&2, U32>, W.Size(m_res, 1), W.Size(m5, 1), W.Size(m, 1), Hs.resize.size.other(m5, 2, 1, sz2, tws, tcs, {==}), esz1_5)
  +hsz_r = Hs.resize.size.same(m5, 2, sz2, tws, tcs)
  +hroom_r = room.resize.other(m5, 2, top, sz2, tws, tcs, {==}, hroom5)
  +hp_r = holds.resize.other(m5, 2, 0, St.At(18n), U32.from_nat(fpg), 0, sz2, tws, tcs, {==}, hp5)
  +hgs_wr = words.resize.other(gs, n, m5, 2, 0, 8n, sz2, tws, tcs, {==}, hgs_w5)
  +hmem_r = words.resize.other(ws, n, m5, 2, 1, 0n, sz2, tws, tcs, {==}, hmem5)
  +hcnt_r = counts.resize.other(m5, 2, 1, 16n, pg, sz2, tws, tcs, {==}, {==}, hcnt5)
  +hfmem_r = words.resize.same(fws, n, m5, 2, 0n, sz1, sz2, tws, tcs, hat5, hsz_le, hfmem5)
  +hvs_wr = words.resize.other(vs, n, m5, 2, 0, fp, sz2, tws, tcs, {==}, hvs_w5)
  +hcalls_r = calls.resize.other(cs, n, top, m5, 2, sz2, tws, tcs, {==}, hcalls5)
  +hlt_r = holds.resize.other(m5, 2, 0, St.At(st), lv, 0, sz2, tws, tcs, {==}, hlt5)
  # Across l_p: m_res -> m_fin
  +s3_f = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m_fin, 3), Mm.Buffers.at(m_res, 3), Mm.Buffers.at(m, 3), Bl.same3.low(ws_p, m_res, m_fin, l_p), s3_r)
  +s2_f = same2.trans(m, m_res, m_fin, s2_r, same2.low(ws_p, m_res, m_fin, l_p))
  +esz1_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 1), W.Size(m_res, 1), W.Size(m, 1), Lo.size(ws_p, m_res, m_fin, 1, l_p), esz1_r)
  +hsz_f = Equal.trans(Maybe<&2, U32>, W.Size(m_fin, 2), W.Size(m_res, 2), Some{sz2}, Lo.size(ws_p, m_res, m_fin, 2, l_p), hsz_r)
  +hroom_f = Fr.room.low(ws_p, m_res, m_fin, top, l_p, hroom_r)
  +hp_f = holds.low.ctl(ws_p, m_res, m_fin, 18n, U32.from_nat(fpg), 0, l_p, {==}, {==}, hp_r)
  +hgs_wf = St.words.low.ctl(gs, ws_p, n, m_res, m_fin, 8n, l_p, {==}, hgs_f, hgs_wr)
  +hmem_f = St.words.low(ws, ws_p, n, m_res, m_fin, 1, 0n, l_p, {==}, hmem_r)
  +hcnt_f = St.counts.low(ws_p, m_res, m_fin, 1, 16n, pg, l_p, {==}, {==}, hcnt_r)
  +hfmem_f = St.words.low(fws, ws_p, n, m_res, m_fin, 2, 0n, l_p, {==}, hfmem_r)
  +hvs_wf = St.words.low.ctl(vs, ws_p, n, m_res, m_fin, fp, l_p, h6f, hf_vs, hvs_wr)
  +hcalls_f = Fr.calls.low(cs, n, top, ws_p, m_res, m_fin, l_p, hroom_r, hsp16, hcalls_r)
  +hlt_f = holds.low.ctl(ws_p, m_res, m_fin, st, lv, 0, l_p, hge6_st, hst_fit, hlt_r)
  +nz_f = Fr.fp.ne0(m_fin, sp, top, bank, hroom_f, hsp, htop)
  step.host.grow.flat.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, m_fin, pc, acc, k1, gs_h, xs, qs, most,
    hk1, s3_f, s2_f, esz1_f, hle_pq, hle_qq2, hlt_q2, hsz_f, hp_f, hgs, hvs, ht_hi, hsp, hroom_f, hgs_wf, hmem_f, hcnt_f, hfmem_f, hvs_wf, hcalls_f, hlt_f, fins_q,
    wake45(Md.Steps(k1, c, most), m_fin, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, U32.from_nat(q2), Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most, calm_f, r4c_f, r5_f, nz_f, hat_f))

# LAW: Host.put(4, 2, need) + Reg.put(19, Ref.reg{2}) grows flat array buffer 2 to q2 pages (preserving BufWords 2) and restores Inv5 in <= 5 steps
def step.host.grow.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +need: Nat, +q2: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(need), most) : U32},
  +hsz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  hp0: W.Holds(m, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +ht_hi: Li.Le(1n+t, top), +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins_h: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 70, 0, 4, 2, 0, U32.from_nat(need), 0),
  fins_q: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Ov.Reads(m1, 0, 4, U32.from_nat(q2)) -> Ov.Reads(m1, 0, 5, 0) ->
    S.Ins(m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, 19, U32.from_nat(q2), 0, y1, y2)) ->
  StepP(5n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(pc, 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>},
              W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0))),
            {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  ((hcalm, (+hroom, ((hgs_w, (hmem, (hcnt, (hfmem, _)))), (hvs_w, hcalls)))), r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hroom, hsp, htop)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +fq2 = Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2))
  +ediv = div.mul.page(q, fq)
  +eq2_sz : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(need), most) : U32} =
    (%Equal.sym(U32, U32.div(U32.mul(U32.from_nat(q), 16384), 16384), U32.from_nat(q), ediv) : {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), _, U32.from_nat(need), most) : U32}; eq2)
  step.host.grow.flat.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, t, lv, y1, y2, c, m, pc, acc, gs_h, xs, qs, most,
    hle_pq, hle_qq2, hlt_q2, mul16384.le(q, q2, hle_qq2, fq2), hgs, hvs, ht_hi, hsp, hp0, hroom, hgs_w, hmem, hcnt, hfmem, hvs_w, hcalls, hlt, fins_q,
    serve.grow.con(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 2, U32.from_nat(need), U32.mul(U32.from_nat(q), 16384), U32.from_nat(q2), gs_h, xs, qs, most,
      {==}, {==}, {==}, hsz, eq2_sz, nz,
      Hs.host.serve(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, 4, 2, 0, U32.from_nat(need), 0, gs_h, xs, qs, most, hcalm, r5, nz, hat, fins_h)))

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

def u32.or.zero(u: U32) -> {U32.or(u, 0) == u : U32}:
  match u:
    case U32{w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, Word.zero(32n)), w, Wo.or.zero(32n, w))

def u32.zero.or(u: U32) -> {U32.or(0, u) == u : U32}:
  match u:
    case U32{w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, Wo.zero.or(32n, w))

def mode.words.tail(x: Cd.Ref, +at: U32, +ws: List<&2, Cd.Word32>, n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), ws), n, Nil{}), m, kc)) ->
  De.Code(De.Link.words(ws, n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at)))):
  match x n hk:
    case Cd.Ref.local{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.const{_, _} Re.Nums{_, _} Tuple{_, Tuple{_, hrest}}:
      %De.add.two(kc) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      hrest
    case Cd.Ref.cell{_, _} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.reg{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0
    case Cd.Ref.any{} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(ws, n, Nil{}), m, _)
      h0

# Operand x evaluating to (U32.from_nat(xv), 0) at (pc_i, at_i, m1)
def RefVal(+x: Cd.Ref, +xv: Nat, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool, +pc_i: U32, +at_i: U32, +m1: Mm.Buffers) -> Data:
  +mx = Cd.Ref.mode(x, at_i)
  Sigma<&2, &2, O.Mode, px =>
    K.P2({De.Mode.m(mx) == O.Mode.number(px) : U32},
      K.P2({N.fits(20n, U32.to_nat(De.Mode.e(mx))) == True{} : Bool},
        O.Arg(px, De.Mode.a(mx), De.Mode.e(mx), pc_i, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m1, U32.from_nat(xv), 0)))>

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
  +l: Lo.Lows(ws, m, m1), +hge6: Li.Le(6n, k), +hfk: {N.fits(31n, k) == True{} : Bool}) -> SameAt(m, m1, k):
  (Lo.other(ws, m, m1, 0, St.At(k), l, St.at.far.lo(k, hfk, hge6)),
   Lo.other(ws, m, m1, 0, U32.add(St.At(k), 1), l, St.at.far.hi(k, hfk, hge6)))

# Operand decoders for x at Instr 0 (pc, kc) and Instr 1 (pc+4, kc1)
def XArg0(+x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, U32.sub(kc, pc)), [Cd.Word32.k{65536}, Cd.Word32.k{0}]), n, Nil{}), m1, kc) ->
  Inv5(n, top, two, s, vs, cs, bank, m1) ->
  SameAt(m, m1, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) ->
  RefVal(x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)

def Kc1(+x: Cd.Ref, +pc: U32, +kc: U32) -> U32:
  U32.add(kc, U32.add(Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))), 2))

def XArg1(+x: Cd.Ref, +xv: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +pc: U32, +kc: U32) -> Type:
  +pc1 = pc.step(1n, pc)
  +kc1 = Kc1(x, pc, kc)
  +at1 = U32.add(U32.sub(kc1, pc1), 0)
  @+m1: Mm.Buffers ->
  De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at1), Nil{}), n, Nil{}), m1, kc1) ->
  Inv5(n, top, two, s, vs, cs, bank, m1) ->
  SameAt(m, m1, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) ->
  RefVal(x, xv, top, cs, bank, pc1, at1, m1)

def inv5.counts.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Counts(m, 1, 16n, pg):
  ((_, (_, ((_, (_, (hcnt, _))), _))), _) = hi5
  hcnt

def inv5.counts.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Counts(m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))):
  ((_, (_, ((_, (_, (_, (_, hfcnt)))), _))), _) = hi5
  hfcnt

def step.pc(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc_a: U32, +pc_b: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P: Mm.Buffers -> Data,
  epc: {pc_a == pc_b : U32},
  st: StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc_a, acc2, gs_h2, xs, qs, most, P)) ->
  StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc_b, acc2, gs_h2, xs, qs, most, P):
  %epc : StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, _, acc2, gs_h2, xs, qs, most, P)
  st

def step.state(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +sa: Nt.State, +sb: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P: Mm.Buffers -> Data,
  es: {sa == sb : Nt.State},
  st: StepP(bound, n, top, two, sa, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P)) ->
  StepP(bound, n, top, two, sb, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P):
  %es : StepP(bound, n, top, two, _, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P)
  st

def step.drop(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P: Mm.Buffers -> Data,
  st: StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P)) ->
  StepTo(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most):
  (k, (m2, (hk, (s3, (s2, (hi2, (_, hat2))))))) = st
  (k, (m2, (hk, (s3, (s2, (hi2, (Unit{}, hat2)))))))

def step.weaken(+b1: Nat, +b2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P: Mm.Buffers -> Data,
  hle: Li.Le(b1, b2),
  st: StepP(b1, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P)) ->
  StepP(b2, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P):
  (+k, (m2, (hk, rest))) = st
  (k, (m2, (K.le.trans(k, b1, b2, hk, hle), rest)))

def step.mapP(+bound: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32,
  +gs_h2: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -P1: Mm.Buffers -> Data, -P2: Mm.Buffers -> Data,
  f: @+m2: Mm.Buffers -> P1(m2) -> P2(m2),
  st: StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P1)) ->
  StepP(bound, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h2, xs, qs, most, P2):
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

def grow.mem.tail0(+x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>) ->
  {Out.xs(Cd.Grow.put(1, x, d, t, Cd.Out{rc, rtop, rxs})) == GrowTail0(1, 16, 17, x, d, t, rc, rxs) : List<&2, Cd.Instr>}:
  {==}

def grow.flat.tail0(+x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>) ->
  {Out.xs(Cd.Grow.put(2, x, d, t, Cd.Out{rc, rtop, rxs})) == GrowTail0(2, 18, 19, x, d, t, rc, rxs) : List<&2, Cd.Instr>}:
  {==}

def block.cast(+xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers,
  +pc1: U32, +pc2: U32, +kc1: U32, +kc2: U32,
  epc: {pc1 == pc2 : U32}, ekc: {kc1 == kc2 : U32},
  hb: Bl.Block(xs, n, m, pc1, kc1)) -> Bl.Block(xs, n, m, pc2, kc2):
  %epc : Bl.Block(xs, n, m, _, kc2)
  %ekc : Bl.Block(xs, n, m, pc1, _)
  hb

def hb0.mem(+x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, d, t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc)) ->
  Bl.Block(GrowTail0(1, 16, 17, x, d, t, rc, rxs), n, m, pc, kc):
  %grow.mem.tail0(x, d, t, rc, rtop, rxs) : Bl.Block(_, n, m, pc, kc)
  hb

def hb0.flat(+x: Cd.Ref, +d: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, d, t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc)) ->
  Bl.Block(GrowTail0(2, 18, 19, x, d, t, rc, rxs), n, m, pc, kc):
  %grow.flat.tail0(x, d, t, rc, rtop, rxs) : Bl.Block(_, n, m, pc, kc)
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

def dec.ins0(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(GrowTail0(b, p, q, x, d, t, rc, rxs), n, m1, pc, kc),
  rx: RefVal(x, xv, top, cs, bank, pc, U32.sub(kc, pc), m1)) ->
  S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
  match n hb rx:
    case Re.Nums{+ps, +ls} Tuple{hc, Tuple{hk, _}} Tuple{+px, Tuple{+hpm, Tuple{+hpe, hxa}}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +sx = Cd.Mode.size(mx)
      +a2 = U32.add(at, sx)
      +my = Cd.Ref.mode(Cd.Const(65536, 0), a2)
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +ev = De.Mode.e(mx)
      +ee : {U32.or(0, U32.or(ev, 0)) == ev : U32} =
        Equal.trans(U32, U32.or(0, U32.or(ev, 0)), U32.or(ev, 0), ev, u32.zero.or(U32.or(ev, 0)), u32.or.zero(ev))
      +hk_y = mode.words.tail(x, at, [Cd.Word32.k{65536}, Cd.Word32.k{0}], Re.Nums{ps, ls}, m1, kc, hk)
      +hy = Bl.const.arg(Cd.Word32.k{65536}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls}, m1, a2, U32.or(0, U32.or(ev, 0)), pc, fp, U32.add(kc, sx),
        Bl.u32.sub.cancel.off(pc, kc, sx), hk_y)
      +hx2 : O.Arg(px, De.Mode.a(mx), U32.or(0, U32.or(ev, 0)), pc, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : O.Arg(px, De.Mode.a(mx), _, pc, fp, m1, U32.from_nat(xv), 0); hxa)
      +hfe : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(ev, 0)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(ev, 0)), ev, ee) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; hpe)
      +ins = De.instr(m1, pc, fp, Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(12n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls}, px, O.Mode.const{}, U32.from_nat(xv), 0, 65536, 0, hpm, {==}, hfe, hc, hx2, hy)
      %ee : S.Ins(m1, pc, fp, 1, _, 44, U32.from_nat(xv), 0, 65536, 0)
      %grow.far0(rc) : S.Ins(m1, pc, fp, 1, U32.or(0, U32.or(ev, 0)), _, U32.from_nat(xv), 0, 65536, 0)
      ins

def dec.ins1(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc1: U32, +kc1: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  hb1: Bl.Block(GrowTail1(b, p, q, x, d, t, rc, rxs), n, m1, pc1, kc1),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  rx: RefVal(x, xv, top, cs, bank, pc1, U32.add(U32.sub(kc1, pc1), 0), m1)) ->
  S.Ins(m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc1), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
  match n hb1 rx:
    case Re.Nums{+ps, +ls} Tuple{hc, _} Tuple{+py, Tuple{+hym, Tuple{+hye, hya}}}:
      +at = U32.sub(kc1, pc1)
      +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
      +a2 = U32.add(at, 0)
      +my = Cd.Ref.mode(x, a2)
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +ev = De.Mode.e(my)
      +ee : {U32.or(0, U32.or(0, ev)) == ev : U32} =
        Equal.trans(U32, U32.or(0, U32.or(0, ev)), U32.or(0, ev), ev, u32.zero.or(U32.or(0, ev)), u32.zero.or(ev))
      +hx : O.Arg(O.Mode.reg{}, p, U32.or(0, U32.or(0, ev)), pc1, fp, m1, U32.from_nat(pv), 0) =
        (%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : O.Two(m1, 0, _, U32.from_nat(pv), 0); hp)
      +hy2 : O.Arg(py, De.Mode.a(my), U32.or(0, U32.or(0, ev)), pc1, fp, m1, U32.from_nat(xv), 0) =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : O.Arg(py, De.Mode.a(my), _, pc1, fp, m1, U32.from_nat(xv), 0); hya)
      +hfe : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(0, ev)))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(0, ev)), ev, ee) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; hye)
      +ins = De.instr(m1, pc1, fp, Ma.Op.add{}, mx, my, 0, Cd.Word32.k{U32.from_nat(t)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.reg{}, py, U32.from_nat(pv), 0, U32.from_nat(xv), 0, {==}, hym, hfe, hc, hx, hy2)
      %ee : S.Ins(m1, pc1, fp, 7, _, U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0)
      ins

def dec.ins2(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc2: U32, +kc2: U32,
  hb2: Bl.Block(GrowTail2(b, p, q, d, t, rc, rxs), n, m1, pc2, kc2),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  S.Ins(m1, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 1, 0, 36, lv, 0, 65536, 0):
  match n hb2:
    case Re.Nums{+ps, +ls} Tuple{hc, Tuple{hk, _}}:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +at = U32.sub(kc2, pc2)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Const(65536, 0), U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, U32.from_nat(t), 0, pc2, U32.from_nat(fp), m1, lv, 0) =
        (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt)
      +hy = Bl.const.arg(Cd.Word32.k{65536}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls}, m1, U32.add(at, 0), 0, pc2, U32.from_nat(fp), kc2,
        Equal.trans(U32, U32.add(pc2, U32.add(at, 0)), U32.add(kc2, 0), kc2, Bl.u32.sub.cancel.off(pc2, kc2, 0), Bl.u32.add.zero(kc2)), hk)
      +ins = De.instr(m1, pc2, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(10n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.local{}, O.Mode.const{}, lv, 0, 65536, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far2(rc) : S.Ins(m1, pc2, U32.from_nat(fp), 1, 0, _, lv, 0, 65536, 0)
      ins

def dec.ins3(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc3: U32, +kc3: U32,
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32},
  hb3: Bl.Block(GrowTail3(b, p, q, d, t, rc, rxs), n, m1, pc3, kc3),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  S.Ins(m1, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 1, 0, 20, U32.from_nat(qv), 0, lv, 0):
  match n hb3:
    case Re.Nums{+ps, +ls} Tuple{hc, _}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +at = U32.sub(kc3, pc3)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.reg{}, q, 0, pc3, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq)
      +hy : O.Arg(O.Mode.local{}, U32.from_nat(t), 0, pc3, U32.from_nat(fp), m1, lv, 0) =
        (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt)
      +ins = De.instr(m1, pc3, U32.from_nat(fp), Ma.Op.lt{}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(9n, rc), inc.n(4n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.reg{}, O.Mode.local{}, U32.from_nat(qv), 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far3(rc) : S.Ins(m1, pc3, U32.from_nat(fp), 1, 0, _, U32.from_nat(qv), 0, lv, 0)
      ins

def dec.ins4(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +q_nat: Nat, +qv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc4: U32, +kc4: U32,
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32},
  hb4: Bl.Block(GrowTail4(b, p, q, d, t, rc, rxs), n, m1, pc4, kc4),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hq: W.Holds(m1, 0, St.At(q_nat), U32.from_nat(qv), 0)) ->
  S.Ins(m1, pc4, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(qv), 0):
  match n hb4:
    case Re.Nums{+ps, +ls} Tuple{hc, _}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +at = U32.sub(kc4, pc4)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.reg{q}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, U32.from_nat(t), 0, pc4, U32.from_nat(fp), m1, lv, 0) =
        (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt)
      +hy : O.Arg(O.Mode.reg{}, q, 0, pc4, U32.from_nat(fp), m1, U32.from_nat(qv), 0) =
        (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, U32.from_nat(qv), 0); hq)
      De.instr(m1, pc4, U32.from_nat(fp), Ma.Op.sub{}, mx, my, 0, Cd.Word32.k{U32.from_nat(1n+t)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.local{}, O.Mode.reg{}, lv, 0, U32.from_nat(qv), 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins5(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +need_u: U32, +m1: Mm.Buffers, +pc5: U32, +kc5: U32,
  hb5: Bl.Block(GrowTail5(b, p, q, d, t, rc, rxs), n, m1, pc5, kc5),
  hlt1: W.Holds(m1, 0, St.At(Nat.add(1n+t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), need_u, 0)) ->
  S.Ins(m1, pc5, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 70, 0, 4, b, 0, need_u, 0):
  match n hb5:
    case Re.Nums{+ps, +ls} Tuple{hc, Tuple{hk, _}}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +at = U32.sub(kc5, pc5)
      +mx = Cd.Ref.mode(Cd.Const(b, 0), at)
      +my = Cd.Ref.mode(Cd.Ref.local{1n+t}, U32.add(at, 2))
      +hx = Bl.const.arg(Cd.Word32.k{b}, Cd.Word32.k{0}, Nil{}, Re.Nums{ps, ls}, m1, at, 0, pc5, U32.from_nat(fp), kc5, Bl.u32.sub.cancel(pc5, kc5), hk)
      +hy : O.Arg(O.Mode.local{}, U32.from_nat(1n+t), 0, pc5, U32.from_nat(fp), m1, need_u, 0) =
        (%St.at.place(1n+t, fp) : O.Two(m1, 0, _, need_u, 0); hlt1)
      De.instr(m1, pc5, U32.from_nat(fp), Ma.Op.host{}, mx, my, 0, Cd.Word32.k{4}, Nil{},
        Re.Nums{ps, ls}, O.Mode.const{}, O.Mode.local{}, b, 0, need_u, 0, {==}, {==}, {==}, hc, hx, hy)

def dec.ins6(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +q2_u: U32, +m1: Mm.Buffers, +pc6: U32, +kc6: U32,
  hb6: Bl.Block(GrowTail6(p, q, d, t, rc, rxs), n, m1, pc6, kc6),
  r4: Ov.Reads(m1, 0, 4, q2_u), r5: Ov.Reads(m1, 0, 5, 0)) ->
  S.Ins(m1, pc6, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, q, q2_u, 0, De.Pack(58, 3, 1, 0), 2):
  match n hb6:
    case Re.Nums{+ps, +ls} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +at = U32.sub(kc6, pc6)
      +mx = Cd.Ref.mode(Cd.Ref.reg{2}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hy = Bl.any.arg(De.Pack(58, 3, 1, 0), 2, 0, q, m1, 0, pc6, fp, hc)
      De.instr(m1, pc6, fp, Ma.Op.set{}, mx, my, 0, Cd.Word32.k{q}, Nil{},
        Re.Nums{ps, ls}, O.Mode.reg{}, O.Mode.const{}, q2_u, 0, De.Pack(58, 3, 1, 0), 2, {==}, {==}, {==}, hc, (r4, r5), hy)

def dec.ins7(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +q: U32, +q_nat: Nat, +q2_u: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc7: U32, +kc7: U32,
  +eq: {O.Left(U32.add(q, 0), 1n) == St.At(q_nat) : U32},
  hb7: Bl.Block(GrowTail7(p, q, d, t, rc, rxs), n, m1, pc7, kc7),
  hq: W.Holds(m1, 0, St.At(q_nat), q2_u, 0),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  S.Ins(m1, pc7, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 129, 0, 16, q2_u, 0, lv, 0):
  match n hb7:
    case Re.Nums{+ps, +ls} Tuple{hc, _}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +at = U32.sub(kc7, pc7)
      +mx = Cd.Ref.mode(Cd.Ref.reg{q}, at)
      +my = Cd.Ref.mode(Cd.Ref.local{t}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.reg{}, q, 0, pc7, U32.from_nat(fp), m1, q2_u, 0) =
        (%Equal.sym(U32, O.Left(U32.add(q, 0), 1n), St.At(q_nat), eq) : O.Two(m1, 0, _, q2_u, 0); hq)
      +hy : O.Arg(O.Mode.local{}, U32.from_nat(t), 0, pc7, U32.from_nat(fp), m1, lv, 0) =
        (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt)
      +ins = De.instr(m1, pc7, U32.from_nat(fp), Ma.Op.no{Ma.Op.lt{}}, mx, my, 0, Cd.Word32.k{U32.shln(U32.sub(inc.n(5n, rc), inc.n(1n, rc)), 2n)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.reg{}, O.Mode.local{}, q2_u, 0, lv, 0, {==}, {==}, {==}, hc, hx, hy)
      %grow.far7(rc) : S.Ins(m1, pc7, U32.from_nat(fp), 129, 0, _, q2_u, 0, lv, 0)
      ins

def dec.ins8(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +p_nat: Nat, +pv: Nat, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc8: U32, +kc8: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  hb8: Bl.Block(GrowTail8(p, d, t, rc, rxs), n, m1, pc8, kc8),
  hp: W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0)) ->
  S.Ins(m1, pc8, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(d), U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p):
  match n hb8:
    case Re.Nums{+ps, +ls} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +at = U32.sub(kc8, pc8)
      +mx = Cd.Ref.mode(Cd.Ref.reg{p}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.reg{}, p, 0, pc8, fp, m1, U32.from_nat(pv), 0) =
        (%Equal.sym(U32, O.Left(U32.add(p, 0), 1n), St.At(p_nat), ep) : O.Two(m1, 0, _, U32.from_nat(pv), 0); hp)
      +hy = Bl.any.arg(De.Pack(6, 3, 1, 0), p, 0, U32.from_nat(d), m1, 0, pc8, fp, hc)
      De.instr(m1, pc8, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.reg{}, O.Mode.const{}, U32.from_nat(pv), 0, De.Pack(6, 3, 1, 0), p, {==}, {==}, {==}, hc, hx, hy)

def dec.ins9(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +p: U32, +d: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +lv: U32, +m1: Mm.Buffers, +pc9: U32, +kc9: U32,
  hb9: Bl.Block(GrowTail9(p, d, t, rc, rxs), n, m1, pc9, kc9),
  hlt: W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0)) ->
  S.Ins(m1, pc9, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, 0, p, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t)):
  match n hb9:
    case Re.Nums{+ps, +ls} Tuple{+hc, _}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +at = U32.sub(kc9, pc9)
      +mx = Cd.Ref.mode(Cd.Ref.local{t}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +hx : O.Arg(O.Mode.local{}, U32.from_nat(t), 0, pc9, U32.from_nat(fp), m1, lv, 0) =
        (%St.at.place(t, fp) : O.Two(m1, 0, _, lv, 0); hlt)
      +hy = Bl.any.arg(De.Pack(58, 0, 1, 0), U32.from_nat(t), 0, p, m1, 0, pc9, U32.from_nat(fp), hc)
      De.instr(m1, pc9, U32.from_nat(fp), Ma.Op.set{}, mx, my, 0, Cd.Word32.k{p}, Nil{},
        Re.Nums{ps, ls}, O.Mode.local{}, O.Mode.const{}, lv, 0, De.Pack(58, 0, 1, 0), U32.from_nat(t), {==}, {==}, {==}, hc, hx, hy)

def dec.ins10(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc10: U32, +kc10: U32,
  hb10: Bl.Block(GrowTail10(d, rc, rxs), n, m1, pc10, kc10)) ->
  S.Ins(m1, pc10, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 61, 0, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0):
  match n hb10:
    case Re.Nums{+ps, +ls} Tuple{+hc, _}:
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +at = U32.sub(kc10, pc10)
      +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
      +w3 = U32.shln(U32.sub(inc.n(2n, rc), rc), 2n)
      +ha = Bl.any.arg(De.Pack(61, 1, 1, 0), 0, 0, w3, m1, 0, pc10, fp, hc)
      +ins = De.instr(m1, pc10, fp, Ma.Op.go{}, mx, my, 0, Cd.Word32.k{w3}, Nil{},
        Re.Nums{ps, ls}, O.Mode.const{}, O.Mode.const{}, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, {==}, {==}, {==}, hc, ha, ha)
      %grow.far10(rc) : S.Ins(m1, pc10, fp, 61, 0, _, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0)
      ins

def dec.ins11(n: Re.Nums, +top: Nat, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rxs: List<&2, Cd.Instr>,
  +m1: Mm.Buffers, +pc11: U32, +kc11: U32,
  hb11: Bl.Block(GrowTail11(d, rxs), n, m1, pc11, kc11)) ->
  S.Ins(m1, pc11, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(d), 4294967295, 4294967295, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11)):
  match n hb11:
    case Re.Nums{+ps, +ls} Tuple{+hc, Tuple{hk, _}}:
      +fp = U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))
      +at = U32.sub(kc11, pc11)
      +mx = Cd.Ref.mode(Cd.None64(), at)
      +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 2))
      +hx = Bl.const.arg(Cd.Word32.k{4294967295}, Cd.Word32.k{4294967295}, Nil{}, Re.Nums{ps, ls}, m1, at, 0, pc11, fp, kc11, Bl.u32.sub.cancel(pc11, kc11), hk)
      +hy = Bl.any.arg(De.Pack(6, 1, 1, 0), at, 0, U32.from_nat(d), m1, 0, pc11, fp, hc)
      De.instr(m1, pc11, fp, Ma.Op.move{}, mx, my, 0, Cd.Word32.k{U32.from_nat(d)}, Nil{},
        Re.Nums{ps, ls}, O.Mode.const{}, O.Mode.const{}, 4294967295, 4294967295, De.Pack(6, 1, 1, 0), at, {==}, {==}, {==}, hc, hx, hy)

# 5c. Preserving HoldsQ (buffer size + q_reg) and executing shared Grow.put tails

def HoldsQ(+b: U32, +q_nat: Nat, +q: Nat, +m: Mm.Buffers) -> Data:
  K.P2({W.Size(m, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
       W.Holds(m, 0, St.At(q_nat), U32.from_nat(q), 0))

def holdsQ.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +lw: Lo.Lows(ws, m, m2), +hge6: Li.Le(6n, q_nat), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  hQ: HoldsQ(b, q_nat, q, m)) -> HoldsQ(b, q_nat, q, m2):
  (hsz, hq) = hQ
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, Lo.size(ws, m, m2, b, lw), hsz),
   holds.low.ctl(ws, m, m2, q_nat, U32.from_nat(q), 0, lw, hge6, hfq, hq))

def holdsQ.put(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hp: W.Put(m, 0, St.At(k), l0, h0, m2),
  +hfk: {N.fits(31n, k) == True{} : Bool}, +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hne: {Nat.is_eq(q_nat, k) == False{} : Bool},
  hQ: HoldsQ(b, q_nat, q, m)) -> HoldsQ(b, q_nat, q, m2):
  (hsz, hq) = hQ
  (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), l0, h0, m2, b, hp), hsz),
   holds.put.ctl.other(m, k, l0, h0, m2, q_nat, U32.from_nat(q), 0, hp, hfk, hfq, hne, hq))

def ne.below64(+q_nat: Nat, +j: Nat, +fp: Nat, +hq64: Li.Le(1n+q_nat, 64n), +hfp64: Li.Le(64n, fp)) ->
  {Nat.is_eq(q_nat, Nat.add(j, fp)) == False{} : Bool}:
  K.lt.ne(q_nat, Nat.add(j, fp), K.le.lt(q_nat, Nat.add(j, fp),
    Li.le([q_nat, j, fp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}}, Li.Two{Li.E.k{64n}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hq64, (hfp64, Unit{})), {==})))

def add.q.holds(+m: Mm.Buffers, +m1: Mm.Buffers, +slot: Nat, +sum: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit: {N.fits(31n, slot) == True{} : Bool}, +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hne: {Nat.is_eq(q_nat, slot) == False{} : Bool},
  hQ1: HoldsQ(b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(slot), sum, 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(slot), sum, 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)):
  ((W.puts.there(m1, 0, St.At(slot), sum, 0, m2, St.at.ne.next(slot, hfit), hp),
    holdsQ.put(m1, slot, sum, 0, m2, b, q_nat, q, hp, hfit, hfq, hne, hQ1)),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, slot, sum, 0, m2, hp)))

def step.add.scratch.q(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +e0: U32, +x1: U32, +y1: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(b, q_nat, q, m),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e0, U32.from_nat(t), x1, 0, y1, 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(x1, y1), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(t, fp)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hne = ne.below64(q_nat, t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+slot, Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
      +hQ1 = holdsQ.low(ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.val.scratch.put(7, n, top, two, s, vs, cs, bank, t, e0, x1, 0, y1, 0, U32.add(x1, y1), 0, m1, pc, acc, hgs, ht_lo, ht_hi, hsp, hi1,
        fins(m1)(ws1)(lw)(hi1), V.add(x1, 0, y1, 0, m1), ({==}, {==}), Fr.room.can(m1, top, slot, U32.add(x1, y1), 0, hr1, hlt_end),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(slot), U32.add(x1, y1), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(add.q.holds(m, m1, slot, U32.add(x1, y1), m2, b, q_nat, q, hfit, hfq, hne, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def sub.q.holds(+m: Mm.Buffers, +m1: Mm.Buffers, +st: Nat, +st1: Nat, +lv: U32, +diff: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit_t: {N.fits(31n, st) == True{} : Bool}, +hfit_t1: {N.fits(31n, st1) == True{} : Bool}, +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hne_st: {Nat.is_eq(st, st1) == False{} : Bool}, +hne_q: {Nat.is_eq(q_nat, st1) == False{} : Bool},
  hlt1: W.Holds(m1, 0, St.At(st), lv, 0), hQ1: HoldsQ(b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(st1), diff, 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), diff, 0), HoldsQ(b, q_nat, q, m2))), SameSizes(m, m2)):
  ((holds.put.ctl.other(m1, st1, diff, 0, m2, st, lv, 0, hp, hfit_t1, hfit_t, hne_st, hlt1),
    (W.puts.there(m1, 0, St.At(st1), diff, 0, m2, St.at.ne.next(st1, hfit_t1), hp),
     holdsQ.put(m1, st1, diff, 0, m2, b, q_nat, q, hp, hfit_t1, hfq, hne_q, hQ1))),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, st1, diff, 0, m2, hp)))

def step.sub.scratch.q(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +t: Nat, +lv: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hQ: HoldsQ(b, q_nat, q, m),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) ->
    W.Holds(m1, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0) ->
    W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0) ->
    S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 8, 0, U32.from_nat(1n+t), lv, 0, U32.from_nat(q), 0)) ->
  StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
            K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.sub(lv, U32.from_nat(q)), 0),
              HoldsQ(b, q_nat, q, m2))), SameSizes(m, m2))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +st = Nat.add(t, fp)
  +st1 = Nat.add(1n+t, fp)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +ht1_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (ht_lo, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hne_st = K.lt.ne(st, st1, K.le.lt(st, st1, K.le.refl(1n+st)))
  +hne_q = ne.below64(q_nat, 1n+t, fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), HoldsQ(b, q_nat, q, m2))), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_end_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hlt_end_t1 = {(%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)) : Li.Le(1n+st1, Fr.Frame.end(top))}
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_end_t)
      +hfit_t1 = Fr.room.fits(m1, top, st1, hr1, hlt_end_t1)
      +hlt1 = holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = holdsQ.low(ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      +hq1 = p2.snd({W.Size(m1, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(q_nat), U32.from_nat(q), 0), hQ1)
      step.val.scratch.put(8, n, top, two, s, vs, cs, bank, 1n+t, 0, lv, 0, U32.from_nat(q), 0, U32.sub(lv, U32.from_nat(q)), 0, m1, pc, acc, hgs, ht1_lo, ht_hi, hsp, hi1,
        fins(m1)(ws1)(lw)(hlt1)(hq1), V.sub(lv, 0, U32.from_nat(q), 0, m1), ({==}, {==}), Fr.room.can(m1, top, st1, U32.sub(lv, U32.from_nat(q)), 0, hr1, hlt_end_t1),
        StepP(2n, n, top, two, s, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), K.P2(W.Holds(m2, 0, St.At(st1), U32.sub(lv, U32.from_nat(q)), 0), HoldsQ(b, q_nat, q, m2))), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(sub.q.holds(m, m1, st, st1, lv, U32.sub(lv, U32.from_nat(q)), m2, b, q_nat, q, hfit_t, hfit_t1, hfq, hne_st, hne_q, hlt1, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

def move.q.holds(+m: Mm.Buffers, +m1: Mm.Buffers, +sd: Nat, +st: Nat, +pv: Nat, +lv: U32, +m2: Mm.Buffers, +b: U32, +q_nat: Nat, +q: Nat,
  +hfit_d: {N.fits(31n, sd) == True{} : Bool}, +hfit_t: {N.fits(31n, st) == True{} : Bool}, +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hne_dt: {Nat.is_eq(st, sd) == False{} : Bool}, +hne_q: {Nat.is_eq(q_nat, sd) == False{} : Bool},
  hlt1: W.Holds(m1, 0, St.At(st), lv, 0), hQ1: HoldsQ(b, q_nat, q, m1),
  hss1: SameSizes(m, m1),
  +hp: W.Put(m1, 0, St.At(sd), U32.from_nat(pv), 0, m2)) ->
  K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)):
  ((holds.put.ctl.other(m1, sd, U32.from_nat(pv), 0, m2, st, lv, 0, hp, hfit_d, hfit_t, hne_dt, hlt1),
    holdsQ.put(m1, sd, U32.from_nat(pv), 0, m2, b, q_nat, q, hp, hfit_d, hfq, hne_q, hQ1)),
   same_sizes.trans(m, m1, m2, hss1, same_sizes.put(m1, sd, U32.from_nat(pv), 0, m2, hp)))

def step.move.snoc.num.q(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +q_nat: Nat, +q: Nat, +pv: Nat, +t: Nat, +lv: U32, +y1: U32, +y2: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hpv: {N.fits(32n, pv) == True{} : Bool},
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0),
  hQ: HoldsQ(b, q_nat, q, m),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 6, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), U32.from_nat(pv), 0, y1, y2)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), lv, 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +sd = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +st = Nat.add(t, fp)
  +hne_dt = Equal.trans(Bool, Nat.is_eq(st, sd), Nat.is_eq(sd, st), False{}, Q.neq.sym(st, sd),
    K.lt.ne(sd, st, K.le.lt(sd, st, Li.le([List.length(&2, Nt.Wd, vs), t, fp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hdt, Unit{}), {==}))))
  +hne_q = ne.below64(q_nat, List.length(&2, Nt.Wd, vs), fp, hq64, Fr.fp.ge64(sp, top, bank))
  wake.turn(n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs_le, hsp, htop, hi5, hat, m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
    +m1 => +ws1 => +lw => +hi1 => cont =>
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hlt_d = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+sd, Fr.Frame.end(top))}
      +hlt_t = {(%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)) : Li.Le(1n+st, Fr.Frame.end(top))}
      +hfit_d = Fr.room.fits(m1, top, sd, hr1, hlt_d)
      +hfit_t = Fr.room.fits(m1, top, st, hr1, hlt_t)
      +hlt1 = holds.low.ctl(ws1, m, m1, st, lv, 0, lw, hge6_t, hfit_t, hlt)
      +hQ1 = holdsQ.low(ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, hQ)
      step.move.snoc.put(n, top, two, s, vs, cs, bank, Nt.Wd.num{pv}, U32.from_nat(pv), 0, y1, y2, m1, pc, acc, hgs, hvs, hsp, hfit_d,
        num.is(n, pv, hpv), hi1, fins(m1)(ws1)(lw)(hi1), Fr.room.can(m1, top, sd, U32.from_nat(pv), 0, hr1, hlt_d),
        StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.num{pv}), cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(st), lv, 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))),
        +m2 => s3 => s2 => hi2 => hp => turn =>
          cont(m2)(s3)(s2)(hi2)(move.q.holds(m, m1, sd, st, pv, lv, m2, b, q_nat, q, hfit_d, hfit_t, hfq, hne_dt, hne_q, hlt1, hQ1, same_sizes.low(ws1, m, m1, lw), hp))(turn)))

# Tail `no`: Instr 11 (pc11 -> pc11 + 4) writes None64 to d = len(vs)
def exec.no(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc11: U32, +kc11: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  +hb11: Bl.Block(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, pc11, kc11),
  hat: Aw.At(c, m, pc11, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)) ->
  StepP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc11, 4), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  step.move.snoc.none(n, top, two, s, vs, cs, bank, De.Pack(6, 1, 1, 0), U32.sub(kc11, pc11), c, m, pc11, acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, hi5, hat, +m1 => +ws1 => lw =>
      dec.ins11(n, top, cs, bank, List.length(&2, Nt.Wd, vs), rxs, m1, pc11, kc11,
        Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, m1, pc11, kc11, Bl.same3.low(ws1, m, m1, lw), hb11)))

def counts.p(+m: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat, hc: St.Counts(m, b, i, pg)) ->
  W.Holds(m, 0, St.At(i), U32.from_nat(pg), 0):
  (_, (_, (_, (_, (hp, _))))) = hc
  hp

def inv5.holds.p.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  W.Holds(m, 0, St.At(16n), U32.from_nat(pg), 0):
  counts.p(m, 1, 16n, pg, inv5.counts.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5))

def inv5.holds.p.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  W.Holds(m, 0, St.At(18n), U32.from_nat(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))), 0):
  counts.p(m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), inv5.counts.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5))

def snoc.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(ws, w)) == 1n+List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Wd, Nt.Wds.snoc(rest, w)), 1n+List.length(&2, Nt.Wd, rest), snoc.len(rest, w))

# Tail `yes` for cell memory (b=1): Instrs 8, 9, 10 (pc8 -> pc8 + 16)
def exec.yes.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pg2: Nat, +q: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc8: U32, +kc8: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool}, +hpg_fit: {N.fits(32n, pg) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(pg2), 0),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb8: Bl.Block(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc8, kc8),
  hat: Aw.At(c, m, pc8, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)) ->
  StepP(6n, n, top, two, Nt.State{ws, gs, pg2, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(U32.add(U32.add(pc8, 4), 4), 8), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (_, (_, +hb9)) = hb8
  (_, (_, +hb10)) = hb9
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +vs2 = Nt.Wds.snoc(vs, Nt.Wd.num{pg})
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 0)
  +pc10 = U32.add(pc9, 4)
  +kc10 = U32.add(kc9, 0)
  +hvs2 : Li.Le(List.length(&2, Nt.Wd, vs2), top) =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, Nt.Wd.num{pg})), 1n+List.length(&2, Nt.Wd, vs), snoc.len(vs, Nt.Wd.num{pg})) : Li.Le(_, top);
     Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}))
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +s1 : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +s2 : Nt.State = Nt.State{ws, gs, pg2, cap, ok}
  +st8 = step.move.snoc.num.q(n, top, two, s1, vs, cs, bank, 1, 17n, q, pg, t, U32.from_nat(pg2), De.Pack(6, 3, 1, 0), 16, c, m, pc8, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, hgs, hdt, ht_hi, hsp, hpg_fit, hlt, hQ, hi5, hat,
    +m1 => +ws1 => lw => hi1 =>
      dec.ins8(n, top, cs, bank, 16, 16n, pg, List.length(&2, Nt.Wd, vs), t, rc, rxs, m1, pc8, kc8, {==},
        Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc8, kc8, Bl.same3.low(ws1, m, m1, lw), hb8),
        inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)))
  step.trans(2n, 4n, n, top, two, s1, vs2, s2, vs2, cs, bank, c, m, pc9, acc, U32.add(pc10, 8), acc, gs_h, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(pg2), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1)),
    m3 => SameSizes(m, m3), st8,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(pg2), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all)
      +hss1 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(pg2), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all)
      +hlt1 = p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(pg2), 0), HoldsQ(1, 17n, q, m1), hp1)
      +hQ1 = p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(pg2), 0), HoldsQ(1, 17n, q, m1), hp1)
      +hb9_1 = Bl.block.same3(GrowTail9(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc9, kc9, s3_1, hb9)
      +hb10_1 = Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m, m1, pc10, kc10, s3_1, hb10)
      +st9 = step.set.p.mem(n, top, two, ws, gs, pg, cap, ok, vs2, cs, bank, pg2, q, De.Pack(58, 0, 1, 0), U32.from_nat(t), c1, m1, pc9, acc, gs_h, xs, qs, most,
        hgs, hvs2, hsp, htop, hle_pq, (hlt_q, hQ1), hi1, hat1,
        +m2 => +ws2 => +lw2 =>
          +hr1 = inv5.room(n, top, two, s1, vs2, cs, bank, m1, hi1)
          +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
          dec.ins9(n, top, cs, bank, 16, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(pg2), m2, pc9, kc9,
            Bl.block.same3(GrowTail9(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc9, kc9, Bl.same3.low(ws2, m1, m2, lw2), hb9_1),
            holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(pg2), 0, lw2, hge6_t, hfit_t, hlt1)))
      step.trans(2n, 2n, n, top, two, s2, vs2, s2, vs2, cs, bank, c1, m1, pc10, acc, U32.add(pc10, 8), acc, gs_h, gs_h, xs, qs, most,
        m2 => SameSizes(m1, m2), m3 => SameSizes(m, m3), st9,
        +c2 => +m2 => +s3_2 => _ => hi2 => hss2 => hat2 =>
          +hss02 = same_sizes.trans(m, m1, m2, hss1, hss2)
          +hb10_2 = Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m1, m2, pc10, kc10, s3_2, hb10_1)
          step.mapP(2n, n, top, two, s2, vs2, cs, bank, c2, m2, U32.add(pc10, 8), acc, gs_h, xs, qs, most,
            m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss3 => same_sizes.trans(m, m2, m3, hss02, hss3),
            step.go(n, top, two, s2, vs2, cs, bank, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, c2, m2, pc10, acc, gs_h, xs, qs, most,
              hgs, hvs2, hsp, htop, hi2, hat2,
              +m3 => +ws3 => lw3 =>
                dec.ins10(n, top, cs, bank, List.length(&2, Nt.Wd, vs), rc, rxs, m3, pc10, kc10,
                  Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m2, m3, pc10, kc10, Bl.same3.low(ws3, m2, m3, lw3), hb10_2))))))

# Tail `yes` for flat arrays (b=2): Instrs 8, 9, 10 (pc8 -> pc8 + 16)
def exec.yes.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fpg2: Nat, +q: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc8: U32, +kc8: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(fpg2, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool}, +hfpg_fit: {N.fits(32n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(fpg2), 0),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb8: Bl.Block(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc8, kc8),
  hat: Aw.At(c, m, pc8, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)) ->
  StepP(6n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), fpg2}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), cs, bank, c, m, U32.add(U32.add(U32.add(pc8, 4), 4), 8), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (_, (_, +hb9)) = hb8
  (_, (_, +hb10)) = hb9
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +vs2 = Nt.Wds.snoc(vs, Nt.Wd.num{fpg})
  +pc9 = U32.add(pc8, 4)
  +kc9 = U32.add(kc8, 0)
  +pc10 = U32.add(pc9, 4)
  +kc10 = U32.add(kc9, 0)
  +hvs2 : Li.Le(List.length(&2, Nt.Wd, vs2), top) =
    (%Equal.sym(Nat, List.length(&2, Nt.Wd, Nt.Wds.snoc(vs, Nt.Wd.num{fpg})), 1n+List.length(&2, Nt.Wd, vs), snoc.len(vs, Nt.Wd.num{fpg})) : Li.Le(_, top);
     Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==}))
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +s1 : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +s2 : Nt.State = Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, fpg2}), gs, pg, cap, ok}
  +st8 = step.move.snoc.num.q(n, top, two, s1, vs, cs, bank, 2, 19n, q, fpg, t, U32.from_nat(fpg2), De.Pack(6, 3, 1, 0), 18, c, m, pc8, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, hgs, hdt, ht_hi, hsp, hfpg_fit, hlt, hQ, hi5, hat,
    +m1 => +ws1 => lw => hi1 =>
      dec.ins8(n, top, cs, bank, 18, 18n, fpg, List.length(&2, Nt.Wd, vs), t, rc, rxs, m1, pc8, kc8, {==},
        Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc8, kc8, Bl.same3.low(ws1, m, m1, lw), hb8),
        inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)))
  step.trans(2n, 4n, n, top, two, s1, vs2, s2, vs2, cs, bank, c, m, pc9, acc, U32.add(pc10, 8), acc, gs_h, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(fpg2), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1)),
    m3 => SameSizes(m, m3), st8,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(fpg2), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all)
      +hss1 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(fpg2), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all)
      +hlt1 = p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(fpg2), 0), HoldsQ(2, 19n, q, m1), hp1)
      +hQ1 = p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(fpg2), 0), HoldsQ(2, 19n, q, m1), hp1)
      +hb9_1 = Bl.block.same3(GrowTail9(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc9, kc9, s3_1, hb9)
      +hb10_1 = Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m, m1, pc10, kc10, s3_1, hb10)
      +st9 = step.set.p.flat(n, top, two, ws, gs, pg, cap, ok, vs2, cs, bank, fpg2, q, De.Pack(58, 0, 1, 0), U32.from_nat(t), c1, m1, pc9, acc, gs_h, xs, qs, most,
        hpg1, hgs, hvs2, hsp, htop, hle_pq, (hlt_q, hQ1), hi1, hat1,
        +m2 => +ws2 => +lw2 =>
          +hr1 = inv5.room(n, top, two, s1, vs2, cs, bank, m1, hi1)
          +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
          dec.ins9(n, top, cs, bank, 18, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(fpg2), m2, pc9, kc9,
            Bl.block.same3(GrowTail9(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc9, kc9, Bl.same3.low(ws2, m1, m2, lw2), hb9_1),
            holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(fpg2), 0, lw2, hge6_t, hfit_t, hlt1)))
      step.trans(2n, 2n, n, top, two, s2, vs2, s2, vs2, cs, bank, c1, m1, pc10, acc, U32.add(pc10, 8), acc, gs_h, gs_h, xs, qs, most,
        m2 => SameSizes(m1, m2), m3 => SameSizes(m, m3), st9,
        +c2 => +m2 => +s3_2 => _ => hi2 => hss2 => hat2 =>
          +hss02 = same_sizes.trans(m, m1, m2, hss1, hss2)
          +hb10_2 = Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m1, m2, pc10, kc10, s3_2, hb10_1)
          step.mapP(2n, n, top, two, s2, vs2, cs, bank, c2, m2, U32.add(pc10, 8), acc, gs_h, xs, qs, most,
            m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss3 => same_sizes.trans(m, m2, m3, hss02, hss3),
            step.go(n, top, two, s2, vs2, cs, bank, 8, De.Pack(61, 1, 1, 0), 0, De.Pack(61, 1, 1, 0), 0, c2, m2, pc10, acc, gs_h, xs, qs, most,
              hgs, hvs2, hsp, htop, hi2, hat2,
              +m3 => +ws3 => lw3 =>
                dec.ins10(n, top, cs, bank, List.length(&2, Nt.Wd, vs), rc, rxs, m3, pc10, kc10,
                  Bl.block.same3(GrowTail10(List.length(&2, Nt.Wd, vs), rc, rxs), n, m2, m3, pc10, kc10, Bl.same3.low(ws3, m2, m3, lw3), hb10_2))))))

def dec.ins0.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc: U32,
  +hb0_1: Bl.Block(GrowTail0(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, pc, kc),
  hi1: Inv5(n, top, two, s, vs, cs, bank, m1),
  hsa: SameAt(m, m1, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 1, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 44, U32.from_nat(xv), 0, 65536, 0):
  (_, (hk0_1, _)) = hb0_1
  dec.ins0(n, top, cs, bank, b, p, q_r, x, xv, List.length(&2, Nt.Wd, vs), t, rc, rxs, m1, pc, kc, hb0_1,
    hx0(m1)(hk0_1)(hi1)(hsa))

def dec.ins1.x(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +pv: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  +hb1_2: Bl.Block(GrowTail1(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, pc.step(1n, pc), Kc1(x, pc, kc)),
  +hi2: Inv5(n, top, two, s, vs, cs, bank, m2),
  hsa: SameAt(m, m2, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  fhp: @+m1: Mm.Buffers -> Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  S.Ins(m2, pc.step(1n, pc), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, De.Mode.e(Cd.Ref.mode(x, U32.add(U32.sub(Kc1(x, pc, kc), pc.step(1n, pc)), 0))), U32.from_nat(t), U32.from_nat(pv), 0, U32.from_nat(xv), 0):
  (_, (hk1_2, _)) = hb1_2
  dec.ins1(n, top, cs, bank, b, p, q_r, p_nat, pv, x, xv, List.length(&2, Nt.Wd, vs), t, rc, rxs, m2, pc.step(1n, pc), Kc1(x, pc, kc), ep, hb1_2, fhp(m2)(hi2),
    hx1(m2)(hk1_2)(hi2)(hsa))

# Shared prefix for Instrs 0 & 1 (xv < 65536): computes local t = pv + xv while keeping HoldsQ
def exec.p01(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(b, q_nat, q, m),
  +hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fhp: @+m1: Mm.Buffers -> Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, s, vs, cs, bank, c, m, pc.step(2n, pc), acc, gs_h, xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = List.length(&2, Nt.Wd, vs)
  +hb1 = tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +slot_d = Nat.add(d, fp)
  +hd_top = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +hvs = Li.le([d, t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfx : {N.fits(32n, xv) == True{} : Bool} = N.fits.more(16n, 16n, xv, Wr.lt.fits.of(16n, xv, K.lt.le(xv, Q.times2(16n, 1n), hx_lt)))
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, 65536n), True{}, u32.lt.p65536(xv, hfx), hx_lt)
  +epc1 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == pc.step(1n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), True{}, elt)
  +at0 = U32.sub(kc, pc)
  +mx0 = Cd.Ref.mode(x, at0)
  +kc1 = Kc1(x, pc, kc)
  +st0 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), pc.step(1n, pc), acc, gs_h, xs, qs, most,
    m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1))), epc1,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, gs_h, xs, qs, most,
      hgs, hvs, hsp, htop, m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1))), (same_at.refl(m, slot_d), (hQ, same_sizes.refl(m))),
      +m1 => +ws1 => +lw => hq0 =>
        (same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d),
         (holdsQ.low(ws1, m, m1, b, q_nat, q, lw, hge6_q, hfq, p2.fst(HoldsQ(b, q_nat, q, m), SameSizes(m, m), p2.snd(SameAt(m, m, slot_d), K.P2(HoldsQ(b, q_nat, q, m), SameSizes(m, m)), hq0))),
          same_sizes.low(ws1, m, m1, lw))),
      hi5, hat, De.Mode.e(mx0),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Bl.block.same3(GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Bl.same3.low(ws1, m, m1, lw), hb0), hi1, same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(2n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc.step(1n, pc), acc, pc.step(2n, pc), acc, gs_h, gs_h, xs, qs, most,
    m1 => K.P2(SameAt(m, m1, slot_d), K.P2(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1))),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
    st0,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hsa1 = p2.fst(SameAt(m, m1, slot_d), K.P2(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1)), hp1_all)
      +hp1 = p2.snd(SameAt(m, m1, slot_d), K.P2(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1)), hp1_all)
      +hQ1 = p2.fst(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1), hp1)
      +hss1 = p2.snd(HoldsQ(b, q_nat, q, m1), SameSizes(m, m1), hp1)
      +pc1 = pc.step(1n, pc)
      +hb1_1 = Bl.block.same3(GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc1, kc1, s3_1, hb1)
      +at1 = U32.add(U32.sub(kc1, pc1), 0)
      step.mapP(2n, n, top, two, s, vs, cs, bank, c1, m1, pc.step(2n, pc), acc, gs_h, xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m1, m2)),
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
        +m2 => +hp =>
          ((%u32.add.nat(pv, xv) : K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), _, 0), HoldsQ(b, q_nat, q, m2));
            p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m1, m2), hp)),
           same_sizes.trans(m, m1, m2, hss1,
             p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.add(U32.from_nat(pv), U32.from_nat(xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m1, m2), hp))),
        step.add.scratch.q(n, top, two, s, vs, cs, bank, b, q_nat, q, t, De.Mode.e(Cd.Ref.mode(x, at1)), U32.from_nat(pv), U32.from_nat(xv), c1, m1, pc1, acc, gs_h, xs, qs, most,
          hge6_q, hq64, hfq, hgs, ht_lo, ht_hi, hsp, hQ1, hi1, hat1,
          +m2 => +ws2 => +lw2 => hi2 =>
            dec.ins1.x(n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, pv, x, xv, t, rc, rxs, m, m2, pc, kc, ep,
              Bl.block.same3(GrowTail1(b, p, q_r, x, d, t, rc, rxs), n, m1, m2, pc1, kc1, Bl.same3.low(ws2, m1, m2, lw2), hb1_1), hi2,
              same_at.trans(m, m1, m2, slot_d, hsa1, same_at.low(ws2, m1, m2, slot_d, lw2, hge6_d, hfit_d)), fhp, hx1))))

# Shared prefix for Instrs 0, 1, 2 (xv < 65536 and pv + xv < 65536): lands at pc3 with local t = pv + xv and HoldsQ
def exec.p012(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pv, xv), 65536n) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(b, q_nat, q, m),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fhp: @+m1: Mm.Buffers -> Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(6n, n, top, two, s, vs, cs, bank, c, m, pc.step(3n, pc), acc, gs_h, xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(Nat.add(pv, xv)), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2))):
  +hb1 = tail.s01(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +hx_lt : {Nat.is_lt(xv, 65536n) == True{} : Bool} =
    K.le.lt(xv, 65536n, Li.le([pv, xv, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (K.lt.le(sum, 65536n, hsum_lt), Unit{}), {==}))
  +hfsum : {N.fits(32n, sum) == True{} : Bool} = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, 65536n), True{}, u32.lt.p65536(sum, hfsum), hsum_lt)
  +pc2 = pc.step(2n, pc)
  +epc3 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == pc.step(3n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), True{}, elt2)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +st01 = exec.p01(n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    ep, hge6_q, hq64, hfq, hx_lt, hgs, ht_lo, ht_hi, hsp, hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(4n, 2n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc2, acc, pc.step(3n, pc), acc, gs_h, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1)),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
    st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hb2_1 = Bl.block.same3(GrowTail2(b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), pc.step(3n, pc), acc, gs_h, xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)), epc3,
        step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m2)), SameSizes(m, m2)),
          hp1_all,
          +m2 => +ws2 => +lw2 => +hp0_all =>
            +hp0 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1), hp0_all)
            +hss0 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1), hp0_all)
            ((holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
              p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1), hp0)),
             holdsQ.low(ws2, m1, m2, b, q_nat, q, lw2, hge6_q, hfq,
              p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1), hp0))),
             same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2))),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(n, top, cs, bank, b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2,
              Bl.block.same3(GrowTail2(b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc2, kc2, Bl.same3.low(ws2, m1, m2, lw2), hb2_1),
              holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1), hp1))))))

# Host path Instrs 3, 4, 5, 6 (q < sum < 65536): asks host for need = sum - q, updates q -> q2, lands at pc7 (<= 9 steps)
def exec.host.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, sum) == True{} : Bool}, +hsum_lt: {Nat.is_lt(sum, 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(sum, q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(sum), 0),
  +hQ: HoldsQ(1, 17n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb3: Bl.Block(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc3, kc3),
  hat: Aw.At(c, m, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)) ->
  StepP(9n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  (_, (_, +hb4)) = hb3
  (_, (_, +hb5)) = hb4
  (_, (_, +hb6)) = hb5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 0)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 0)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6_t1 = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq32 = N.fits.more(16n, 16n, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)))
  +hfsum32 = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), True{}, u32.lt.nat(q, sum, hfq32, hfsum32), hlt_qsum)
  +epc4 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc4 : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), True{}, elt3)
  +hle_qsum : Li.Le(q, sum) = Li.le([q, sum], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, sum, hlt_qsum), Unit{}), {==})
  +need = Nat.sub(sum, q)
  +esub : {U32.sub(U32.from_nat(sum), U32.from_nat(q)) == U32.from_nat(need) : U32} = u32.sub.nat(sum, q, hle_qsum)
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_t0 = Fr.room.fits(m, top, Nat.add(t, fp), hr0, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
  +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc4, acc, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>}), epc4,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c, m, pc3, acc, gs_h, xs, qs, most,
      hgs, hvs, hsp, htop,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
      ((hlt, hQ), {==}),
      +m1 => +ws1 => +lw1 => +hp0_all =>
        +hp0 = p2.fst(K.P2(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m)), {W.Size(m, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp0_all)
        ((holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0,
          p2.fst(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m), hp0)),
         holdsQ.low(ws1, m, m1, 1, 17n, q, lw1, {==}, {==},
          p2.snd(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m), hp0))),
         Lo.size(ws1, m, m1, 2, lw1)),
      hi5, hat, 0,
      +m1 => +ws1 => +lw1 => _ =>
        dec.ins3(n, top, cs, bank, 1, 16, 17, 17n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m1, pc3, kc3, {==},
          Bl.block.same3(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc3, kc3, Bl.same3.low(ws1, m, m1, lw1), hb3),
          p2.snd({W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(17n), U32.from_nat(q), 0),
            holdsQ.low(ws1, m, m1, 1, 17n, q, lw1, {==}, {==}, hQ)),
          holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0, hlt))))
  step.trans(2n, 7n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc4, acc, pc7, acc, gs_h, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
    st3,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp1_all)
      +esz2_01 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp1_all)
      +hlt1 = p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1)
      +hQ1 = p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1)
      +hb4_1 = Bl.block.same3(GrowTail4(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc4, kc4, s3_1, hb4)
      +hb5_1 = Bl.block.same3(GrowTail5(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc5, kc5, s3_1, hb5)
      +hb6_1 = Bl.block.same3(GrowTail6(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc6, kc6, s3_1, hb6)
      +st4 = step.sub.scratch.q(n, top, two, s, vs, cs, bank, 1, 17n, q, t, U32.from_nat(sum), c1, m1, pc4, acc, gs_h, xs, qs, most,
        {==}, {==}, {==}, hgs, ht_lo, ht_hi, hsp, hlt1, hQ1, hi1, hat1,
        +m2 => +ws2 => lw2 => hlt2 => hq2 =>
          dec.ins4(n, top, cs, bank, 1, 16, 17, 17n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc4, kc4, {==},
            Bl.block.same3(GrowTail4(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc4, kc4, Bl.same3.low(ws2, m1, m2, lw2), hb4_1), hlt2, hq2))
      step.trans(2n, 5n, n, top, two, s, vs, s, vs, cs, bank, c1, m1, pc5, acc, pc7, acc, gs_h, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2))), SameSizes(m1, m2)),
        m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
        st4,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2))), SameSizes(m1, m2), hp2_all)
          +hss12 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2))), SameSizes(m1, m2), hp2_all)
          +esz2_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), p2.snd({W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hss12), esz2_01)
          +hlt2 = p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2)), hp2)
          +hp2b = p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2)), hp2)
          +hneed2 : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.from_nat(need), 0) =
            (%esub : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), _, 0);
             p2.fst(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2), hp2b))
          +hsz2 = p2.fst({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(17n), U32.from_nat(q), 0),
            p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(1, 17n, q, m2), hp2b))
          +hb5_2 = Bl.block.same3(GrowTail5(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc5, kc5, s3_2, hb5_1)
          +hb6_2 = Bl.block.same3(GrowTail6(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc6, kc6, s3_2, hb6_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t1 = Fr.room.fits(m2, top, Nat.add(1n+t, fp), hr2, (%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)))
          step.mapP(5n, n, top, two, s, vs, cs, bank, c2, m2, pc7, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m2, 2) : Maybe<&2, U32>}),
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            +m3 => +hp3 =>
              (p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m2, 2) : Maybe<&2, U32>}, hp3),
               Equal.trans(Maybe<&2, U32>, W.Size(m3, 2), W.Size(m2, 2), W.Size(m, 2),
                 p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m2, 2) : Maybe<&2, U32>}, hp3), esz2_02)),
            step.host.grow.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, need, q2, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c2, m2, pc5, acc, gs_h, xs, qs, most,
              hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hsz2, inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m2, hi2),
              hgs, hvs, ht_hi0, hsp, hlt2, hi2, hat2,
              +m3 => +ws3 => +lw3 =>
                dec.ins5(n, top, cs, bank, 1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(need), m3, pc5, kc5,
                  Bl.block.same3(GrowTail5(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc5, kc5, Bl.same3.low(ws3, m2, m3, lw3), hb5_2),
                  holds.low.ctl(ws3, m2, m3, Nat.add(1n+t, fp), U32.from_nat(need), 0, lw3, hge6_t1, hfit_t1, hneed2)),
              +m3 => s3_3 => r4 => r5 =>
                dec.ins6(n, top, cs, bank, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(q2), m3, pc6, kc6,
                  Bl.block.same3(GrowTail6(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc6, kc6, s3_3, hb6_2), r4, r5)))))

# Symmetric host path for flat arrays (b=2): Instrs 3, 4, 5, 6 (<= 9 steps)
def exec.host.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +sum: Nat, +q: Nat, +q2: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc3: U32, +kc3: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, sum) == True{} : Bool}, +hsum_lt: {Nat.is_lt(sum, 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(sum, q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +ht_lo: Li.Le(List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlt: W.Holds(m, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(sum), 0),
  +hQ: HoldsQ(2, 19n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb3: Bl.Block(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc3, kc3),
  hat: Aw.At(c, m, pc3, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)) ->
  StepP(9n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(U32.add(U32.add(U32.add(pc3, 4), 4), 4), 4), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  (_, (_, +hb4)) = hb3
  (_, (_, +hb5)) = hb4
  (_, (_, +hb6)) = hb5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +pc4 = U32.add(pc3, 4)
  +kc4 = U32.add(kc3, 0)
  +pc5 = U32.add(pc4, 4)
  +kc5 = U32.add(kc4, 0)
  +pc6 = U32.add(pc5, 4)
  +kc6 = U32.add(kc5, 2)
  +pc7 = U32.add(pc6, 4)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (ht_lo, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6_t1 = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq32 = N.fits.more(16n, 16n, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)))
  +hfsum32 = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), True{}, u32.lt.nat(q, sum, hfq32, hfsum32), hlt_qsum)
  +epc4 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc4 : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), True{}, elt3)
  +hle_qsum : Li.Le(q, sum) = Li.le([q, sum], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, sum, hlt_qsum), Unit{}), {==})
  +need = Nat.sub(sum, q)
  +esub : {U32.sub(U32.from_nat(sum), U32.from_nat(q)) == U32.from_nat(need) : U32} = u32.sub.nat(sum, q, hle_qsum)
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_t0 = Fr.room.fits(m, top, Nat.add(t, fp), hr0, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
  +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc4, acc, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}), epc4,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c, m, pc3, acc, gs_h, xs, qs, most,
      hgs, hvs, hsp, htop,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
      ((hlt, hQ), {==}),
      +m1 => +ws1 => +lw1 => +hp0_all =>
        +hp0 = p2.fst(K.P2(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m)), {W.Size(m, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp0_all)
        ((holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0,
          p2.fst(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m), hp0)),
         holdsQ.low(ws1, m, m1, 2, 19n, q, lw1, {==}, {==},
          p2.snd(W.Holds(m, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m), hp0))),
         Lo.size(ws1, m, m1, 1, lw1)),
      hi5, hat, 0,
      +m1 => +ws1 => +lw1 => _ =>
        dec.ins3(n, top, cs, bank, 2, 18, 19, 19n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m1, pc3, kc3, {==},
          Bl.block.same3(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc3, kc3, Bl.same3.low(ws1, m, m1, lw1), hb3),
          p2.snd({W.Size(m1, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m1, 0, St.At(19n), U32.from_nat(q), 0),
            holdsQ.low(ws1, m, m1, 2, 19n, q, lw1, {==}, {==}, hQ)),
          holds.low.ctl(ws1, m, m1, Nat.add(t, fp), U32.from_nat(sum), 0, lw1, hge6_t, hfit_t0, hlt))))
  step.trans(2n, 7n, n, top, two, s, vs, s, vs, cs, bank, c, m, pc4, acc, pc7, acc, gs_h, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
    m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
    st3,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp1_all)
      +esz1_01 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), {W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp1_all)
      +hlt1 = p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1)
      +hQ1 = p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1)
      +hb4_1 = Bl.block.same3(GrowTail4(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc4, kc4, s3_1, hb4)
      +hb5_1 = Bl.block.same3(GrowTail5(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc5, kc5, s3_1, hb5)
      +hb6_1 = Bl.block.same3(GrowTail6(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc6, kc6, s3_1, hb6)
      +st4 = step.sub.scratch.q(n, top, two, s, vs, cs, bank, 2, 19n, q, t, U32.from_nat(sum), c1, m1, pc4, acc, gs_h, xs, qs, most,
        {==}, {==}, {==}, hgs, ht_lo, ht_hi, hsp, hlt1, hQ1, hi1, hat1,
        +m2 => +ws2 => lw2 => hlt2 => hq2 =>
          dec.ins4(n, top, cs, bank, 2, 18, 19, 19n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc4, kc4, {==},
            Bl.block.same3(GrowTail4(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc4, kc4, Bl.same3.low(ws2, m1, m2, lw2), hb4_1), hlt2, hq2))
      step.trans(2n, 5n, n, top, two, s, vs, s, vs, cs, bank, c1, m1, pc5, acc, pc7, acc, gs_h, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2))), SameSizes(m1, m2)),
        m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
        st4,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2))), SameSizes(m1, m2), hp2_all)
          +hss12 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2))), SameSizes(m1, m2), hp2_all)
          +esz1_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), p2.fst({W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hss12), esz1_01)
          +hlt2 = p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2)), hp2)
          +hp2b = p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), K.P2(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2)), hp2)
          +hneed2 : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.from_nat(need), 0) =
            (%esub : W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), _, 0);
             p2.fst(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2), hp2b))
          +hsz2 = p2.fst({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(19n), U32.from_nat(q), 0),
            p2.snd(W.Holds(m2, 0, St.At(Nat.add(1n+t, fp)), U32.sub(U32.from_nat(sum), U32.from_nat(q)), 0), HoldsQ(2, 19n, q, m2), hp2b))
          +hb5_2 = Bl.block.same3(GrowTail5(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc5, kc5, s3_2, hb5_1)
          +hb6_2 = Bl.block.same3(GrowTail6(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc6, kc6, s3_2, hb6_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t1 = Fr.room.fits(m2, top, Nat.add(1n+t, fp), hr2, (%K.add.comm(fp, 1n+t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, 1n+t, hsp, ht_hi)))
          step.mapP(5n, n, top, two, s, vs, cs, bank, c2, m2, pc7, acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m2, 1) : Maybe<&2, U32>}),
            m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            +m3 => +hp3 =>
              (p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m2, 1) : Maybe<&2, U32>}, hp3),
               Equal.trans(Maybe<&2, U32>, W.Size(m3, 1), W.Size(m2, 1), W.Size(m, 1),
                 p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m2, 1) : Maybe<&2, U32>}, hp3), esz1_02)),
            step.host.grow.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, need, q2, t, U32.from_nat(sum), De.Pack(58, 3, 1, 0), 2, c2, m2, pc5, acc, gs_h, xs, qs, most,
              hle_pq, hlt_q, hle_qq2, hlt_q2, eq2, hsz2, inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m2, hi2),
              hgs, hvs, ht_hi0, hsp, hlt2, hi2, hat2,
              +m3 => +ws3 => +lw3 =>
                dec.ins5(n, top, cs, bank, 2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(need), m3, pc5, kc5,
                  Bl.block.same3(GrowTail5(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc5, kc5, Bl.same3.low(ws3, m2, m3, lw3), hb5_2),
                  holds.low.ctl(ws3, m2, m3, Nat.add(1n+t, fp), U32.from_nat(need), 0, lw3, hge6_t1, hfit_t1, hneed2)),
              +m3 => s3_3 => r4 => r5 =>
                dec.ins6(n, top, cs, bank, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(q2), m3, pc6, kc6,
                  Bl.block.same3(GrowTail6(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc6, kc6, s3_3, hb6_2), r4, r5)))))

# 5d. All 10 End-to-End Branch Theorems & Complete 4-Branch Dispatchers
# ---------------------------------------------------------------------

def fits32.add16(+a: Nat, +b: Nat, +ha: {Nat.is_lt(a, 65536n) == True{} : Bool}, +hb: {Nat.is_lt(b, 65536n) == True{} : Bool}) ->
  {N.fits(32n, Nat.add(a, b)) == True{} : Bool}:
  +h16a : Li.Le(1n+a, Q.times2(16n, 1n)) = (%Equal.sym(Nat, Q.times2(16n, 1n), 65536n, p65536.eq()) : Li.Le(1n+a, _); K.lt.le(a, 65536n, ha))
  +h16b : Li.Le(1n+b, Q.times2(16n, 1n)) = (%Equal.sym(Nat, Q.times2(16n, 1n), 65536n, p65536.eq()) : Li.Le(1n+b, _); K.lt.le(b, 65536n, hb))
  +h17 : Li.Le(1n+Nat.add(a, b), Q.times2(17n, 1n)) =
    (%Q.times2.out(16n, 1n) : Li.Le(1n+Nat.add(a, b), _);
     Li.le([a, b, Q.times2(16n, 1n)],
       [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
       Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.d{Li.E.v{2n}},
       (h16a, (h16b, Unit{})), {==}))
  N.fits.more(17n, 15n, Nat.add(a, b), Wr.lt.fits.of(17n, Nat.add(a, b), h17))

# Branch 1 (generic for b=1 and b=2): x >= 65536 -> None64 in <= 4 steps
def grow.big_x.gen(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hx_ge: {Nat.is_lt(xv, 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +d = List.length(&2, Nt.Wd, vs)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +hb1 = tail.s01(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, d, t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = tail.s211(b, p, q_r, d, t, rc, rxs, n, m, pc, kc2, hb2)
  +slot_d = Nat.add(d, fp)
  +hr0 = inv5.room(n, top, two, s, vs, cs, bank, m, hi5)
  +hfit_d = Fr.room.fits(m, top, slot_d, hr0, (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hvs)))
  +hge6_d = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hvs_le = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +elt : {U32.is_lt(U32.from_nat(xv), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(xv), 65536), Nat.is_lt(xv, 65536n), False{}, u32.lt.p65536(xv, hfx), hx_ge)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), U32.add(pc, 44), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc, 44), U32.is_lt(U32.from_nat(xv), 65536), False{}, elt),
      pc.jump(0n, 11n, 44n, pc, {==}))
  +st0 = step.pc(2n, n, top, two, s, vs, cs, bank, c, m, Ts.Next(False{}, U32.is_lt(U32.from_nat(xv), 65536), pc, 44), pc.step(11n, pc), acc, gs_h, xs, qs, most,
    m1 => SameSizes(m, m1), epc11,
    step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(xv), 65536, 44, c, m, pc, acc, gs_h, xs, qs, most,
      hgs, hvs_le, hsp, htop, m1 => SameSizes(m, m1), same_sizes.refl(m), +m1 => +ws1 => +lw => _ => same_sizes.low(ws1, m, m1, lw),
      hi5, hat, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))),
      +m1 => +ws1 => +lw => hi1 =>
        dec.ins0.x(n, top, two, s, vs, cs, bank, b, p, q_r, x, xv, t, rc, rxs, m, m1, pc, kc,
          Bl.block.same3(GrowTail0(b, p, q_r, x, d, t, rc, rxs), n, m, m1, pc, kc, Bl.same3.low(ws1, m, m1, lw), hb0), hi1, same_at.low(ws1, m, m1, slot_d, lw, hge6_d, hfit_d), hx0)))
  step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
    m1 => SameSizes(m, m1), m2 => SameSizes(m, m2), st0,
    +c1 => +m1 => s3_1 => _ => hi1 => hss1 => hat1 =>
      step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, U32.add(pc, 48), acc, gs_h, xs, qs, most,
        m2 => SameSizes(m1, m2), m2 => SameSizes(m, m2), +m2 => hss2 => same_sizes.trans(m, m1, m2, hss1, hss2),
        step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc.step(12n, pc), U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => SameSizes(m1, m2), pc.step.add(12n, pc),
          exec.no(n, top, two, s, vs, cs, bank, rxs, c1, m1, pc.step(11n, pc), kc11, acc, gs_h, xs, qs, most,
            hgs, hvs, hsp, hi1,
            Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11), hat1))))

# Branch 2 (generic for b=1 and b=2): x < 65536 and p + x >= 65536 -> None64 in <= 8 steps
def grow.big_sum.gen(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: U32, +p: U32, +q_r: U32, +p_nat: Nat, +q_nat: Nat, +pv: Nat, +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ep: {O.Left(U32.add(p, 0), 1n) == St.At(p_nat) : U32},
  +hge6_q: Li.Le(6n, q_nat), +hq64: Li.Le(1n+q_nat, 64n), +hfq: {N.fits(31n, q_nat) == True{} : Bool},
  +hpv_lt: {Nat.is_lt(pv, 65536n) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(pv, xv), 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(b, q_nat, q, m),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  +hb0: Bl.Block(GrowTail0(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fhp: @+m1: Mm.Buffers -> Inv5(n, top, two, s, vs, cs, bank, m1) -> W.Holds(m1, 0, St.At(p_nat), U32.from_nat(pv), 0),
  hx0: XArg0(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, s, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +sum = Nat.add(pv, xv)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc11 = U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(U32.add(kc2, 2), 0), 0), 2), 0), 0), 0), 0), 0)
  +hb1 = tail.s01(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0)
  +hb2 = tail.s12(b, p, q_r, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb11 = tail.s211(b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfsum = fits32.add16(pv, xv, hpv_lt, hx_lt)
  +elt2 : {U32.is_lt(U32.from_nat(sum), 65536) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(sum), 65536), Nat.is_lt(sum, 65536n), False{}, u32.lt.p65536(sum, hfsum), hsum_ge)
  +pc2 = pc.step(2n, pc)
  +epc11 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), U32.add(pc2, 36), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc2, 36), U32.is_lt(U32.from_nat(sum), 65536), False{}, elt2),
      pc.jump(2n, 11n, 36n, pc, {==}))
  +st01 = exec.p01(n, top, two, s, vs, cs, bank, b, p, q_r, p_nat, q_nat, pv, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    ep, hge6_q, hq64, hfq, hx_lt, hgs, ht_lo, ht_hi, hsp, hQ, hi5, hb0, hat, fhp, hx0, hx1)
  step.trans(4n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc2, acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1)),
    m3 => SameSizes(m, m3), st01,
    +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hss1 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1)), SameSizes(m, m1), hp1_all)
      +hb2_1 = Bl.block.same3(GrowTail2(b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc2, kc2, s3_1, hb2)
      +hb11_1 = Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11)
      +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
      +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
      +st2 = step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(sum), 65536), pc2, 36), pc.step(11n, pc), acc, gs_h, xs, qs, most,
        m2 => SameSizes(m, m2), epc11,
        step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(sum), 65536, 36, c1, m1, pc2, acc, gs_h, xs, qs, most,
          hgs, hvs_le, hsp, htop, m2 => SameSizes(m, m2), hss1, +m2 => +ws2 => +lw2 => hss0 => same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2)),
          hi1, hat1, 0,
          +m2 => +ws2 => +lw2 => _ =>
            dec.ins2(n, top, cs, bank, b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc2, kc2,
              Bl.block.same3(GrowTail2(b, p, q_r, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc2, kc2, Bl.same3.low(ws2, m1, m2, lw2), hb2_1),
              holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(b, q_nat, q, m1), hp1)))))
      step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
        m2 => SameSizes(m, m2), m3 => SameSizes(m, m3), st2,
        +c2 => +m2 => s3_2 => _ => hi2 => hss02 => hat2 =>
          step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss23 => same_sizes.trans(m, m2, m3, hss02, hss23),
            step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, pc.step(12n, pc), U32.add(pc, 48), acc, gs_h, xs, qs, most,
              m3 => SameSizes(m2, m3), pc.step.add(12n, pc),
              exec.no(n, top, two, s, vs, cs, bank, rxs, c2, m2, pc.step(11n, pc), kc11, acc, gs_h, xs, qs, most,
                hgs, hvs, hsp, hi2,
                Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m1, m2, pc.step(11n, pc), kc11, s3_2, hb11_1), hat2)))))

# Cell memory (b = 1) — all 5 branches
# ------------------------------------

# LAW: Grow.put(1, ...) with xv >= 65536 fails with None64 in <= 4 steps (no state/host change)
def grow.mem.big_x(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hx_ge: {Nat.is_lt(xv, 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  grow.big_x.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1, 16, 17, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hfx, hx_ge, hgs, hvs, hsp, hi5, hb0.mem(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0)

def grow.mem.big_sum.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(pg, xv), 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hc: St.Counts(m, 1, 16n, pg),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb0: Bl.Block(GrowTail0(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (+q, (+hle_pq, (+hlt_q, (hsz, (_, hq))))) = hc
  +hpg_lt : {Nat.is_lt(pg, 65536n) == True{} : Bool} =
    K.le.lt(pg, 65536n, K.le.trans(1n+pg, 1n+q, 65536n, hle_pq, K.lt.le(q, 65536n, hlt_q)))
  grow.big_sum.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 1, 16, 17, 16n, 17n, pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hpg_lt, hx_lt, hsum_ge, hgs, hdt, ht_hi, hsp, (hsz, hq), hi5, hb0, hat,
    +m1 => hi1 => inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)

# LAW: Grow.put(1, ...) with xv < 65536 and pg + xv >= 65536 fails with None64 in <= 8 steps
def grow.mem.big_sum(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(pg, xv), 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  grow.mem.big_sum.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hx_lt, hsum_ge, hgs, hdt, ht_hi, hsp, inv5.counts.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), hi5,
    hb0.mem(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0, hx1)

# LAW: Grow.put(1, ...) cached branch (pg + xv <= q < 65536) succeeds with Wd.num{pg} and pg -> xv + pg in <= 14 steps (no host call)
def grow.mem.cached(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hle_sum_q: Li.Le(Nat.add(pg, xv), q),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(14n, n, top, two, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pg, xv)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0)
  +hb0g = hb0.mem(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsum_lt : {Nat.is_lt(sum, 65536n) == True{} : Bool} =
    K.le.lt(sum, 65536n, K.le.trans(1n+sum, 1n+q, 65536n, hle_sum_q, K.lt.le(q, 65536n, hlt_q)))
  +hpg_lt : {Nat.is_lt(pg, 65536n) == True{} : Bool} =
    K.le.lt(pg, 65536n, Li.le([pg, xv, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, 65536n, hsum_lt), Unit{}), {==}))
  +hpg_fit = N.fits.more(16n, 16n, pg, Wr.lt.fits.of(16n, pg, K.lt.le(pg, Q.times2(16n, 1n), hpg_lt)))
  +hfq32 = N.fits.more(16n, 16n, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)))
  +hfsum32 = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), False{}, u32.lt.nat(q, sum, hfq32, hfsum32), nat.lt.no(q, sum, hle_sum_q))
  +pc3 = pc.step(3n, pc)
  +epc8 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc.step(8n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), U32.add(pc3, 20), pc.step(8n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), False{}, elt3),
      pc.jump(3n, 8n, 20n, pc, {==}))
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Nt.State{ws, gs, sum, cap, ok} == Nt.State{ws, gs, Nat.add(xv, pg), cap, ok} : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Nt.State{ws, gs, p2, cap, ok}, sum, Nat.add(xv, pg), K.add.comm(pg, xv))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 1, 16, 17, 16n, 17n, pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.state(14n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
    m3 => SameSizes(m, m3), es_comm,
    step.trans(6n, 8n, n, top, two, s, vs, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, pc3, acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1)),
      m3 => SameSizes(m, m3), st012,
      +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
        +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all)
        +hb3_1 = Bl.block.same3(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc3, kc3, s3_1, hb3)
        +hb8_1 = Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
        +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
        +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc.step(8n, pc), acc, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2)), SameSizes(m, m2)), epc8,
          step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c1, m1, pc3, acc, gs_h, xs, qs, most,
            hgs, hvs_le, hsp, htop,
            m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2)), SameSizes(m, m2)),
            hp1_all,
            +m2 => +ws2 => +lw2 => +hp0_all =>
              +hp0 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp0_all)
              +hss0 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp0_all)
              ((holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp0)),
               holdsQ.low(ws2, m1, m2, 1, 17n, q, lw2, {==}, {==},
                p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp0))),
               same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2))),
            hi1, hat1, 0,
            +m2 => +ws2 => +lw2 => _ =>
              dec.ins3(n, top, cs, bank, 1, 16, 17, 17n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc3, kc3, {==},
                Bl.block.same3(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc3, kc3, Bl.same3.low(ws2, m1, m2, lw2), hb3_1),
                p2.snd({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(17n), U32.from_nat(q), 0),
                  holdsQ.low(ws2, m1, m2, 1, 17n, q, lw2, {==}, {==}, p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1))),
                holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                  p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1)))))
        step.trans(2n, 6n, n, top, two, s, vs, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c1, m1, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2)), SameSizes(m, m2)),
          m3 => SameSizes(m, m3), st3,
          +c2 => +m2 => s3_2 => _ => hi2 => +hp2_all => hat2 =>
            +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2)), SameSizes(m, m2), hp2_all)
            +hss02 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2)), SameSizes(m, m2), hp2_all)
            step.mapP(6n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c2, m2, U32.add(pc, 48), acc, gs_h, xs, qs, most,
              m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss23 => same_sizes.trans(m, m2, m3, hss02, hss23),
              step.pc(6n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c2, m2, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, gs_h, xs, qs, most,
                m3 => SameSizes(m2, m3), epc_end,
                exec.yes.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c2, m2, pc.step(8n, pc), kc8, acc, gs_h, xs, qs, most,
                  hle_sum_q, hlt_q, hpg_fit, hgs, hdt, ht_hi, hsp,
                  p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2), hp2),
                  p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m2), hp2),
                  hi2, Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1), hat2))))))

# LAW: Grow.put(1, ...) host-grant branch (q < pg + xv <= q2 < 65536) succeeds with Wd.num{pg}, pg -> xv + pg, and gs_h -> rest in <= 23 steps
def grow.mem.host_ok(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hle_sum_q2: Li.Le(Nat.add(pg, xv), q2),
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(23n, n, top, two, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pg, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc8 = U32.add(kc7, 0)
  +hb0g = hb0.mem(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hpg_lt : {Nat.is_lt(pg, 65536n) == True{} : Bool} =
    K.le.lt(pg, 65536n, Li.le([pg, xv, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, 65536n, hsum_lt), Unit{}), {==}))
  +hpg_fit = N.fits.more(16n, 16n, pg, Wr.lt.fits.of(16n, pg, K.lt.le(pg, Q.times2(16n, 1n), hpg_lt)))
  +hfq2 = N.fits.more(16n, 16n, q2, Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2)))
  +hfsum = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), False{}, u32.lt.nat(q2, sum, hfq2, hfsum), nat.lt.no(q2, sum, hle_sum_q2))
  +pc7 = pc.step(7n, pc)
  +epc8 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(8n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), False{}, elt7)
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Nt.State{ws, gs, sum, cap, ok} == Nt.State{ws, gs, Nat.add(xv, pg), cap, ok} : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Nt.State{ws, gs, p2, cap, ok}, sum, Nat.add(xv, pg), K.add.comm(pg, xv))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 1, 16, 17, 16n, 17n, pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi0, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.state(23n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
    m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), es_comm,
    step.trans(6n, 17n, n, top, two, s, vs, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h2, xs, qs, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1)),
      m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), st012,
      +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
        +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all)
        +esz2_01 = p2.snd({W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
          p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all))
        +hb3_1 = Bl.block.same3(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
        +hb7_1 = Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
        +hb8_1 = Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +sth = exec.host.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, gs_h, xs, qs, most,
          hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, eq2, hgs, ht_lo, ht_hi, hsp,
          p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1),
          p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1),
          hi1, hb3_1, hat1)
        step.trans(9n, 8n, n, top, two, s, vs, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}),
          m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), sth,
          +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
            +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hp2_all)
            +esz2_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2),
              p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hp2_all), esz2_01)
            +hb7_2 = Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
            +hb8_2 = Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1)
            +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
            +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
            +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(8n, pc), acc, gs_h2, xs, qs, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}), epc8,
              step.lt(True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, gs_h2, xs, qs, most,
                hgs, hvs_le, hsp, htop,
                m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
                (hp2, esz2_02),
                +m3 => +ws3 => +lw3 => +hp0_all =>
                  +hp0 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp0_all)
                  +esz0 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp0_all)
                  ((holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp0)),
                   holdsQ.low(ws3, m2, m3, 1, 17n, q2, lw3, {==}, {==},
                    p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp0))),
                   Equal.trans(Maybe<&2, U32>, W.Size(m3, 2), W.Size(m2, 2), W.Size(m, 2), Lo.size(ws3, m2, m3, 2, lw3), esz0)),
                hi2, hat2, 0,
                +m3 => +ws3 => +lw3 => _ =>
                  dec.ins7(n, top, cs, bank, 16, 17, 17n, U32.from_nat(q2), List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, {==},
                    Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                    p2.snd({W.Size(m3, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(17n), U32.from_nat(q2), 0),
                      holdsQ.low(ws3, m2, m3, 1, 17n, q2, lw3, {==}, {==}, p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp2))),
                    holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                      p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp2)))))
            step.trans(2n, 6n, n, top, two, s, vs, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c2, m2, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
              m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), st7,
              +c3 => +m3 => s3_3 => _ => hi3 => +hp3_all => hat3 =>
                +hp3 = p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp3_all)
                +esz2_03 = p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3)), {W.Size(m3, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp3_all)
                +hQ3 = p2.snd(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3), hp3)
                +hsz1_3 = p2.fst({W.Size(m3, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(17n), U32.from_nat(q2), 0), hQ3)
                step.mapP(6n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c3, m3, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                  m4 => SameSizes(m3, m4),
                  m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
                  +m4 => +hss34 =>
                    (Equal.trans(Maybe<&2, U32>, W.Size(m4, 1), W.Size(m3, 1), Some{U32.mul(U32.from_nat(q2), 16384)}, same_sizes.e1(m3, m4, hss34), hsz1_3),
                     Equal.trans(Maybe<&2, U32>, W.Size(m4, 2), W.Size(m3, 2), W.Size(m, 2), same_sizes.e2(m3, m4, hss34), esz2_03)),
                  step.pc(6n, n, top, two, Nt.State{ws, gs, sum, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c3, m3, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                    m4 => SameSizes(m3, m4), epc_end,
                    exec.yes.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q2, t, rc, rxs, c3, m3, pc.step(8n, pc), kc8, acc, gs_h2, xs, qs, most,
                      hle_sum_q2, hlt_q2, hpg_fit, hgs, hdt, ht_hi0, hsp,
                      p2.fst(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m3), hp3),
                      hQ3,
                      hi3, Bl.block.same3(GrowTail8(16, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc.step(8n, pc), kc8, s3_3, hb8_2), hat3)))))))

# LAW: Grow.put(1, ...) host-refuse branch (q <= q2 < pg + xv < 65536) fails with None64, pg unchanged, and gs_h -> rest in <= 19 steps
def grow.mem.host_fail(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hlt_q2_sum: {Nat.is_lt(q2, Nat.add(pg, xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(19n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(pg, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc11 = U32.add(U32.add(U32.add(U32.add(kc7, 0), 0), 0), 0)
  +hb0g = hb0.mem(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(1, 16, 17, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = tail.s711(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq2 = N.fits.more(16n, 16n, q2, Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2)))
  +hfsum = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), True{}, u32.lt.nat(q2, sum, hfq2, hfsum), hlt_q2_sum)
  +pc7 = pc.step(7n, pc)
  +epc11 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), U32.add(pc7, 16), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), True{}, elt7),
      pc.jump(7n, 11n, 16n, pc, {==}))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 1, 16, 17, 16n, 17n, pg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi0, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.trans(6n, 13n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h2, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1)),
    m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), st012,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all)
      +esz2_01 = p2.snd({W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
        p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1)), SameSizes(m, m1), hp1_all))
      +hb3_1 = Bl.block.same3(GrowTail3(1, 16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
      +hb7_1 = Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
      +hb11_1 = Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11)
      +sth = exec.host.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, gs_h, xs, qs, most,
        hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, eq2, hgs, ht_lo, ht_hi, hsp,
        p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1),
        p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q, m1), hp1),
        hi1, hb3_1, hat1)
      step.trans(9n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}),
        m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), sth,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hp2_all)
          +esz2_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2),
            p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2)), {W.Size(m2, 2) == W.Size(m1, 2) : Maybe<&2, U32>}, hp2_all), esz2_01)
          +hsz1_2 = p2.fst({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(17n), U32.from_nat(q2), 0),
            p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp2))
          +hb7_2 = Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
          +hb11_2 = Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m1, m2, pc.step(11n, pc), kc11, s3_2, hb11_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
          +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(11n, pc), acc, gs_h2, xs, qs, most,
            m3 => SameSizes(m2, m3), epc11,
            step.lt(True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, gs_h2, xs, qs, most,
              hgs, hvs_le, hsp, htop, m3 => SameSizes(m2, m3), same_sizes.refl(m2), +m3 => +ws3 => +lw3 => _ => same_sizes.low(ws3, m2, m3, lw3), hi2, hat2, 0,
              +m3 => +ws3 => +lw3 => _ =>
                dec.ins7(n, top, cs, bank, 16, 17, 17n, U32.from_nat(q2), List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, {==},
                  Bl.block.same3(GrowTail7(16, 17, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                  p2.snd({W.Size(m3, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(17n), U32.from_nat(q2), 0),
                    holdsQ.low(ws3, m2, m3, 1, 17n, q2, lw3, {==}, {==}, p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp2))),
                  holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(1, 17n, q2, m2), hp2)))))
          step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
            m3 => SameSizes(m2, m3),
            m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}), st7,
            +c3 => +m3 => s3_3 => _ => hi3 => hss23 => hat3 =>
              step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                m4 => SameSizes(m3, m4),
                m4 => K.P2({W.Size(m4, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
                +m4 => hss34 =>
                  +hss24 = same_sizes.trans(m2, m3, m4, hss23, hss34)
                  (Equal.trans(Maybe<&2, U32>, W.Size(m4, 1), W.Size(m2, 1), Some{U32.mul(U32.from_nat(q2), 16384)}, same_sizes.e1(m2, m4, hss24), hsz1_2),
                   Equal.trans(Maybe<&2, U32>, W.Size(m4, 2), W.Size(m2, 2), W.Size(m, 2), same_sizes.e2(m2, m4, hss24), esz2_02)),
                step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, pc.step(12n, pc), U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                  m4 => SameSizes(m3, m4), pc.step.add(12n, pc),
                  exec.no(n, top, two, s, vs, cs, bank, rxs, c3, m3, pc.step(11n, pc), kc11, acc, gs_h2, xs, qs, most,
                    hgs, hvs, hsp, hi3,
                    Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m2, m3, pc.step(11n, pc), kc11, s3_3, hb11_2), hat3))))))

# Flat array memory (b = 2) — all 5 branches
# ------------------------------------------

# LAW: Grow.put(2, ...) with xv >= 65536 fails with None64 in <= 4 steps (no state/host change)
def grow.flat.big_x(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hx_ge: {Nat.is_lt(xv, 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  grow.big_x.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 2, 18, 19, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hfx, hx_ge, hgs, hvs, hsp, hi5, hb0.flat(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0)

def grow.flat.big_sum.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hc: St.Counts(m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb0: Bl.Block(GrowTail0(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  (+q, (+hle_pq, (+hlt_q, (hsz, (_, hq))))) = hc
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +hfpg_lt : {Nat.is_lt(fpg, 65536n) == True{} : Bool} =
    K.le.lt(fpg, 65536n, K.le.trans(1n+fpg, 1n+q, 65536n, hle_pq, K.lt.le(q, 65536n, hlt_q)))
  grow.big_sum.gen(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, 2, 18, 19, 18n, 19n, fpg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hfpg_lt, hx_lt, hsum_ge, hgs, hdt, ht_hi, hsp, (hsz, hq), hi5, hb0, hat,
    +m1 => hi1 => inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)

# LAW: Grow.put(2, ...) with xv < 65536 and fpg + xv >= 65536 fails with None64 in <= 8 steps
def grow.flat.big_sum(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +hsum_ge: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == False{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  grow.flat.big_sum.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hx_lt, hsum_ge, hgs, hdt, ht_hi, hsp, inv5.counts.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), hi5,
    hb0.flat(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb), hat, hx0, hx1)

# LAW: Grow.put(2, ...) cached branch (fpg + xv <= q < 65536) succeeds with Wd.num{fpg} and flat pages -> xv + fpg in <= 14 steps (no host call)
def grow.flat.cached(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hle_sum_q: Li.Le(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q),
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(1n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(14n, n, top, two,
    Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), Nat.add(xv, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))}), gs, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most, m2 => SameSizes(m, m2)):
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(fpg, xv)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc8 = U32.add(U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), 0)
  +hb0g = hb0.flat(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0), hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsum_lt : {Nat.is_lt(sum, 65536n) == True{} : Bool} =
    K.le.lt(sum, 65536n, K.le.trans(1n+sum, 1n+q, 65536n, hle_sum_q, K.lt.le(q, 65536n, hlt_q)))
  +hfpg_lt : {Nat.is_lt(fpg, 65536n) == True{} : Bool} =
    K.le.lt(fpg, 65536n, Li.le([fpg, xv, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, 65536n, hsum_lt), Unit{}), {==}))
  +hfpg_fit = N.fits.more(16n, 16n, fpg, Wr.lt.fits.of(16n, fpg, K.lt.le(fpg, Q.times2(16n, 1n), hfpg_lt)))
  +hfq32 = N.fits.more(16n, 16n, q, Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)))
  +hfsum32 = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt3 : {U32.is_lt(U32.from_nat(q), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), Nat.is_lt(q, sum), False{}, u32.lt.nat(q, sum, hfq32, hfsum32), nat.lt.no(q, sum, hle_sum_q))
  +pc3 = pc.step(3n, pc)
  +epc8 : {Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20) == pc.step(8n, pc) : U32} =
    Equal.trans(U32, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), U32.add(pc3, 20), pc.step(8n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(False{}, cond, pc3, 20), U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), False{}, elt3),
      pc.jump(3n, 8n, 20n, pc, {==}))
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok} == Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok} : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, p2}), gs, pg, cap, ok}, sum, Nat.add(xv, fpg), K.add.comm(fpg, xv))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 2, 18, 19, 18n, 19n, fpg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.state(14n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
    m3 => SameSizes(m, m3), es_comm,
    step.trans(6n, 8n, n, top, two, s, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, pc3, acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1)),
      m3 => SameSizes(m, m3), st012,
      +c1 => +m1 => +s3_1 => _ => +hi1 => +hp1_all => hat1 =>
        +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all)
        +hb3_1 = Bl.block.same3(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc3, kc3, s3_1, hb3)
        +hb8_1 = Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +hr1 = inv5.room(n, top, two, s, vs, cs, bank, m1, hi1)
        +hfit_t = Fr.room.fits(m1, top, Nat.add(t, fp), hr1, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi)))
        +st3 = step.pc(2n, n, top, two, s, vs, cs, bank, c1, m1, Ts.Next(False{}, U32.is_lt(U32.from_nat(q), U32.from_nat(sum)), pc3, 20), pc.step(8n, pc), acc, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2)), SameSizes(m, m2)), epc8,
          step.lt(False{}, n, top, two, s, vs, cs, bank, U32.from_nat(q), U32.from_nat(sum), 20, c1, m1, pc3, acc, gs_h, xs, qs, most,
            hgs, hvs_le, hsp, htop,
            m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2)), SameSizes(m, m2)),
            hp1_all,
            +m2 => +ws2 => +lw2 => +hp0_all =>
              +hp0 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp0_all)
              +hss0 = p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp0_all)
              ((holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp0)),
               holdsQ.low(ws2, m1, m2, 2, 19n, q, lw2, {==}, {==},
                p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp0))),
               same_sizes.trans(m, m1, m2, hss0, same_sizes.low(ws2, m1, m2, lw2))),
            hi1, hat1, 0,
            +m2 => +ws2 => +lw2 => _ =>
              dec.ins3(n, top, cs, bank, 2, 18, 19, 19n, q, List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m2, pc3, kc3, {==},
                Bl.block.same3(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc3, kc3, Bl.same3.low(ws2, m1, m2, lw2), hb3_1),
                p2.snd({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(19n), U32.from_nat(q), 0),
                  holdsQ.low(ws2, m1, m2, 2, 19n, q, lw2, {==}, {==}, p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1))),
                holds.low.ctl(ws2, m1, m2, Nat.add(t, fp), U32.from_nat(sum), 0, lw2, hge6_t, hfit_t,
                  p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1)))))
        step.trans(2n, 6n, n, top, two, s, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c1, m1, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2)), SameSizes(m, m2)),
          m3 => SameSizes(m, m3), st3,
          +c2 => +m2 => s3_2 => _ => hi2 => +hp2_all => hat2 =>
            +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2)), SameSizes(m, m2), hp2_all)
            +hss02 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2)), SameSizes(m, m2), hp2_all)
            step.mapP(6n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c2, m2, U32.add(pc, 48), acc, gs_h, xs, qs, most,
              m3 => SameSizes(m2, m3), m3 => SameSizes(m, m3), +m3 => hss23 => same_sizes.trans(m, m2, m3, hss02, hss23),
              step.pc(6n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c2, m2, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, gs_h, xs, qs, most,
                m3 => SameSizes(m2, m3), epc_end,
                exec.yes.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, t, rc, rxs, c2, m2, pc.step(8n, pc), kc8, acc, gs_h, xs, qs, most,
                  hpg1, hle_sum_q, hlt_q, hfpg_fit, hgs, hdt, ht_hi, hsp,
                  p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2), hp2),
                  p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m2), hp2),
                  hi2, Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1), hat2))))))

# LAW: Grow.put(2, ...) host-grant branch (q < fpg + xv <= q2 < 65536) succeeds with Wd.num{fpg}, flat pages -> xv + fpg, and gs_h -> rest in <= 23 steps
def grow.flat.host_ok(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hle_sum_q2: Li.Le(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q2),
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(23n, n, top, two,
    Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), Nat.add(xv, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))}), gs, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.num{Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(fpg, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc8 = U32.add(kc7, 0)
  +hb0g = hb0.flat(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb8 = tail.s78(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfpg_lt : {Nat.is_lt(fpg, 65536n) == True{} : Bool} =
    K.le.lt(fpg, 65536n, Li.le([fpg, xv, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (K.lt.le(sum, 65536n, hsum_lt), Unit{}), {==}))
  +hfpg_fit = N.fits.more(16n, 16n, fpg, Wr.lt.fits.of(16n, fpg, K.lt.le(fpg, Q.times2(16n, 1n), hfpg_lt)))
  +hfq2 = N.fits.more(16n, 16n, q2, Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2)))
  +hfsum = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == False{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), False{}, u32.lt.nat(q2, sum, hfq2, hfsum), nat.lt.no(q2, sum, hle_sum_q2))
  +pc7 = pc.step(7n, pc)
  +epc8 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(8n, pc) : U32} =
    Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), False{}, elt7)
  +epc_end : {U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8) == U32.add(pc, 48) : U32} =
    Equal.trans(U32, U32.add(pc.step(10n, pc), 8), pc.step(12n, pc), U32.add(pc, 48), pc.jump(10n, 12n, 8n, pc, {==}), pc.step.add(12n, pc))
  +es_comm : {Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok} == Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok} : Nt.State} =
    Equal.cong(Nat, Nt.State, p2 => Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, p2}), gs, pg, cap, ok}, sum, Nat.add(xv, fpg), K.add.comm(fpg, xv))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 2, 18, 19, 18n, 19n, fpg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi0, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.state(23n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
    m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), es_comm,
    step.trans(6n, 17n, n, top, two, s, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h2, xs, qs, most,
      m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1)),
      m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), st012,
      +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
        +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all)
        +esz1_01 = p2.fst({W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
          p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all))
        +hb3_1 = Bl.block.same3(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
        +hb7_1 = Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
        +hb8_1 = Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(8n, pc), kc8, s3_1, hb8)
        +sth = exec.host.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, gs_h, xs, qs, most,
          hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, eq2, hgs, ht_lo, ht_hi, hsp,
          p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1),
          p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1),
          hi1, hb3_1, hat1)
        step.trans(9n, 8n, n, top, two, s, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
          m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}),
          m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), sth,
          +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
            +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, hp2_all)
            +esz1_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1),
              p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, hp2_all), esz1_01)
            +hb7_2 = Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
            +hb8_2 = Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc.step(8n, pc), kc8, s3_2, hb8_1)
            +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
            +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
            +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(8n, pc), acc, gs_h2, xs, qs, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}), epc8,
              step.lt(True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, gs_h2, xs, qs, most,
                hgs, hvs_le, hsp, htop,
                m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
                (hp2, esz1_02),
                +m3 => +ws3 => +lw3 => +hp0_all =>
                  +hp0 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp0_all)
                  +esz0 = p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp0_all)
                  ((holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp0)),
                   holdsQ.low(ws3, m2, m3, 2, 19n, q2, lw3, {==}, {==},
                    p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp0))),
                   Equal.trans(Maybe<&2, U32>, W.Size(m3, 1), W.Size(m2, 1), W.Size(m, 1), Lo.size(ws3, m2, m3, 1, lw3), esz0)),
                hi2, hat2, 0,
                +m3 => +ws3 => +lw3 => _ =>
                  dec.ins7(n, top, cs, bank, 18, 19, 19n, U32.from_nat(q2), List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, {==},
                    Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                    p2.snd({W.Size(m3, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(19n), U32.from_nat(q2), 0),
                      holdsQ.low(ws3, m2, m3, 2, 19n, q2, lw3, {==}, {==}, p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp2))),
                    holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                      p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp2)))))
            step.trans(2n, 6n, n, top, two, s, vs, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c2, m2, pc.step(8n, pc), acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
              m3 => K.P2(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
              m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), st7,
              +c3 => +m3 => s3_3 => _ => hi3 => +hp3_all => hat3 =>
                +hp3 = p2.fst(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp3_all)
                +esz1_03 = p2.snd(K.P2(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3)), {W.Size(m3, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp3_all)
                +hQ3 = p2.snd(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3), hp3)
                +hsz2_3 = p2.fst({W.Size(m3, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(19n), U32.from_nat(q2), 0), hQ3)
                step.mapP(6n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c3, m3, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                  m4 => SameSizes(m3, m4),
                  m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
                  +m4 => +hss34 =>
                    (Equal.trans(Maybe<&2, U32>, W.Size(m4, 2), W.Size(m3, 2), Some{U32.mul(U32.from_nat(q2), 16384)}, same_sizes.e2(m3, m4, hss34), hsz2_3),
                     Equal.trans(Maybe<&2, U32>, W.Size(m4, 1), W.Size(m3, 1), W.Size(m, 1), same_sizes.e1(m3, m4, hss34), esz1_03)),
                  step.pc(6n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, sum}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c3, m3, U32.add(U32.add(U32.add(pc.step(8n, pc), 4), 4), 8), U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                    m4 => SameSizes(m3, m4), epc_end,
                    exec.yes.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q2, t, rc, rxs, c3, m3, pc.step(8n, pc), kc8, acc, gs_h2, xs, qs, most,
                      hpg1, hle_sum_q2, hlt_q2, hfpg_fit, hgs, hdt, ht_hi0, hsp,
                      p2.fst(W.Holds(m3, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m3), hp3),
                      hQ3,
                      hi3, Bl.block.same3(GrowTail8(18, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc.step(8n, pc), kc8, s3_3, hb8_2), hat3)))))))

# LAW: Grow.put(2, ...) host-refuse branch (q <= q2 < fpg + xv < 65536) fails with None64, state unchanged, and gs_h -> rest in <= 19 steps
def grow.flat.host_fail(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +hlt_q2_sum: {Nat.is_lt(q2, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q)), most) : U32},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  +hb0: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  StepP(19n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
    m2 => K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})):
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s : Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sum = Nat.add(fpg, xv)
  +gs_h2 = Sv.Spirv.rest(Maybe<&2, Nat>, gs_h)
  +kc1 = Kc1(x, pc, kc)
  +kc2 = U32.add(kc1, U32.add(0, Cd.Mode.size(Cd.Ref.mode(x, U32.add(U32.sub(kc1, pc.step(1n, pc)), 0)))))
  +kc3 = U32.add(kc2, 2)
  +kc7 = U32.add(U32.add(U32.add(U32.add(kc3, 0), 0), 2), 0)
  +kc11 = U32.add(U32.add(U32.add(U32.add(kc7, 0), 0), 0), 0)
  +hb0g = hb0.flat(x, List.length(&2, Nt.Wd, vs), t, rc, rtop, rxs, n, m, pc, kc, hb0)
  +hb1 = tail.s01(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb0g)
  +hb2 = tail.s12(2, 18, 19, x, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc, hb1)
  +hb3 = tail.s23(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc2, hb2)
  +hb7 = tail.s37(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc3, hb3)
  +hb11 = tail.s711(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs, n, m, pc, kc7, hb7)
  +ht_lo = Li.le([List.length(&2, Nt.Wd, vs), t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hdt, Unit{}), {==})
  +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +htop = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
  +hge6_t = Li.le([t, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hfq2 = N.fits.more(16n, 16n, q2, Wr.lt.fits.of(16n, q2, K.lt.le(q2, Q.times2(16n, 1n), hlt_q2)))
  +hfsum = N.fits.more(16n, 16n, sum, Wr.lt.fits.of(16n, sum, K.lt.le(sum, Q.times2(16n, 1n), hsum_lt)))
  +elt7 : {U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)) == True{} : Bool} =
    Equal.trans(Bool, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), Nat.is_lt(q2, sum), True{}, u32.lt.nat(q2, sum, hfq2, hfsum), hlt_q2_sum)
  +pc7 = pc.step(7n, pc)
  +epc11 : {Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16) == pc.step(11n, pc) : U32} =
    Equal.trans(U32, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), U32.add(pc7, 16), pc.step(11n, pc),
      Equal.cong(Bool, U32, cond => Ts.Next(True{}, cond, pc7, 16), U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), True{}, elt7),
      pc.jump(7n, 11n, 16n, pc, {==}))
  +st012 = exec.p012(n, top, two, s, vs, cs, bank, 2, 18, 19, 18n, 19n, fpg, q, x, xv, t, rc, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    {==}, {==}, {==}, {==}, hsum_lt, hgs, ht_lo, ht_hi0, hsp, hQ, hi5, hb0g, hat,
    +m1 => hi1 => inv5.holds.p.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1), hx0, hx1)
  step.trans(6n, 13n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, pc.step(3n, pc), acc, U32.add(pc, 48), acc, gs_h, gs_h2, xs, qs, most,
    m1 => K.P2(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1)),
    m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), st012,
    +c1 => +m1 => +s3_1 => _ => hi1 => +hp1_all => hat1 =>
      +hp1 = p2.fst(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all)
      +esz1_01 = p2.fst({W.Size(m1, 1) == W.Size(m, 1) : Maybe<&2, U32>}, {W.Size(m1, 2) == W.Size(m, 2) : Maybe<&2, U32>},
        p2.snd(K.P2(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1)), SameSizes(m, m1), hp1_all))
      +hb3_1 = Bl.block.same3(GrowTail3(2, 18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc.step(3n, pc), kc3, s3_1, hb3)
      +hb7_1 = Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m, m1, pc7, kc7, s3_1, hb7)
      +hb11_1 = Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m, m1, pc.step(11n, pc), kc11, s3_1, hb11)
      +sth = exec.host.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, sum, q, q2, t, rc, rxs, c1, m1, pc.step(3n, pc), kc3, acc, gs_h, xs, qs, most,
        hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, eq2, hgs, ht_lo, ht_hi, hsp,
        p2.fst(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1),
        p2.snd(W.Holds(m1, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q, m1), hp1),
        hi1, hb3_1, hat1)
      step.trans(9n, 4n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c1, m1, pc7, acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
        m2 => K.P2(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}),
        m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), sth,
        +c2 => +m2 => +s3_2 => _ => +hi2 => +hp2_all => hat2 =>
          +hp2 = p2.fst(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, hp2_all)
          +esz1_02 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1),
            p2.snd(K.P2(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2)), {W.Size(m2, 1) == W.Size(m1, 1) : Maybe<&2, U32>}, hp2_all), esz1_01)
          +hsz2_2 = p2.fst({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m2, 0, St.At(19n), U32.from_nat(q2), 0),
            p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp2))
          +hb7_2 = Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m1, m2, pc7, kc7, s3_2, hb7_1)
          +hb11_2 = Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m1, m2, pc.step(11n, pc), kc11, s3_2, hb11_1)
          +hr2 = inv5.room(n, top, two, s, vs, cs, bank, m2, hi2)
          +hfit_t = Fr.room.fits(m2, top, Nat.add(t, fp), hr2, (%K.add.comm(fp, t) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, t, hsp, ht_hi0)))
          +st7 = step.pc(2n, n, top, two, s, vs, cs, bank, c2, m2, Ts.Next(True{}, U32.is_lt(U32.from_nat(q2), U32.from_nat(sum)), pc7, 16), pc.step(11n, pc), acc, gs_h2, xs, qs, most,
            m3 => SameSizes(m2, m3), epc11,
            step.lt(True{}, n, top, two, s, vs, cs, bank, U32.from_nat(q2), U32.from_nat(sum), 16, c2, m2, pc7, acc, gs_h2, xs, qs, most,
              hgs, hvs_le, hsp, htop, m3 => SameSizes(m2, m3), same_sizes.refl(m2), +m3 => +ws3 => +lw3 => _ => same_sizes.low(ws3, m2, m3, lw3), hi2, hat2, 0,
              +m3 => +ws3 => +lw3 => _ =>
                dec.ins7(n, top, cs, bank, 18, 19, 19n, U32.from_nat(q2), List.length(&2, Nt.Wd, vs), t, rc, rxs, U32.from_nat(sum), m3, pc7, kc7, {==},
                  Bl.block.same3(GrowTail7(18, 19, List.length(&2, Nt.Wd, vs), t, rc, rxs), n, m2, m3, pc7, kc7, Bl.same3.low(ws3, m2, m3, lw3), hb7_2),
                  p2.snd({W.Size(m3, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, W.Holds(m3, 0, St.At(19n), U32.from_nat(q2), 0),
                    holdsQ.low(ws3, m2, m3, 2, 19n, q2, lw3, {==}, {==}, p2.snd(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp2))),
                  holds.low.ctl(ws3, m2, m3, Nat.add(t, fp), U32.from_nat(sum), 0, lw3, hge6_t, hfit_t,
                    p2.fst(W.Holds(m2, 0, St.At(Nat.add(t, fp)), U32.from_nat(sum), 0), HoldsQ(2, 19n, q2, m2), hp2)))))
          step.trans(2n, 2n, n, top, two, s, vs, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c2, m2, pc.step(11n, pc), acc, U32.add(pc, 48), acc, gs_h2, gs_h2, xs, qs, most,
            m3 => SameSizes(m2, m3),
            m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}), st7,
            +c3 => +m3 => s3_3 => _ => hi3 => hss23 => hat3 =>
              step.mapP(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                m4 => SameSizes(m3, m4),
                m4 => K.P2({W.Size(m4, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m4, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
                +m4 => hss34 =>
                  +hss24 = same_sizes.trans(m2, m3, m4, hss23, hss34)
                  (Equal.trans(Maybe<&2, U32>, W.Size(m4, 2), W.Size(m2, 2), Some{U32.mul(U32.from_nat(q2), 16384)}, same_sizes.e2(m2, m4, hss24), hsz2_2),
                   Equal.trans(Maybe<&2, U32>, W.Size(m4, 1), W.Size(m2, 1), W.Size(m, 1), same_sizes.e1(m2, m4, hss24), esz1_02)),
                step.pc(2n, n, top, two, s, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c3, m3, pc.step(12n, pc), U32.add(pc, 48), acc, gs_h2, xs, qs, most,
                  m4 => SameSizes(m3, m4), pc.step.add(12n, pc),
                  exec.no(n, top, two, s, vs, cs, bank, rxs, c3, m3, pc.step(11n, pc), kc11, acc, gs_h2, xs, qs, most,
                    hgs, hvs, hsp, hi3,
                    Bl.block.same3(GrowTail11(List.length(&2, Nt.Wd, vs), rxs), n, m2, m3, pc.step(11n, pc), kc11, s3_3, hb11_2), hat3))))))

# Complete 4-branch dispatchers matching Native's State.grow and State.flat.grow
# ------------------------------------------------------------------------------

def GrowMemResult(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  Sigma<&2, &2, Bool, grew =>
    Sigma<&2, &2, Bool, asked =>
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h)
      K.P2(Bool.pick(Data, grew, Li.Le(Nat.add(xv, pg), U32.to_nat(most)), Unit),
        K.P2(GrantsKept(gs_h, gs_out),
          K.P2(OpenGrew(gs_h, pg, xv, most, grew),
            StepP(23n, n, top, two,
              Bool.pick(Nt.State, grew, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.State{ws, gs, pg, cap, ok}),
              Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{pg}, Nt.Wd.none{})),
              cs, bank, c, m, U32.add(pc, 48), acc, gs_out, xs, qs, most,
              m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>})))))>>

def GrowFlatResult(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +xv: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), +most: U32) -> Data:
  +f = Nt.Mem.get(ws, Nt.Flat.at())
  +fws = Nt.Flat.ws(f)
  +fpg = Nt.Flat.pages(f)
  Sigma<&2, &2, Bool, grew =>
    Sigma<&2, &2, Bool, asked =>
      +gs_out = Bool.pick(List<&2, Maybe<&2, Nat>>, asked, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), gs_h)
      K.P2(Bool.pick(Data, grew, Li.Le(Nat.add(xv, fpg), U32.to_nat(most)), Unit),
        K.P2(GrantsKept(gs_h, gs_out),
          K.P2(OpenGrew(gs_h, fpg, xv, most, grew),
            StepP(23n, n, top, two,
              Bool.pick(Nt.State, grew, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.State{ws, gs, pg, cap, ok}),
              Nt.Wds.snoc(vs, Bool.pick(Nt.Wd, grew, Nt.Wd.num{fpg}, Nt.Wd.none{})),
              cs, bank, c, m, U32.add(pc, 48), acc, gs_out, xs, qs, most,
              m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>})))))>>

def grow.mem.host.if(lt_fail: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hq2_m: Li.Le(q2, U32.to_nat(most)), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) : U32},
  +e_lt: {Nat.is_lt(q2, Nat.add(pg, xv)) == lt_fail : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_fail e_lt:
    case True{} +hlt_fail:
      (False{}, (True{}, (Unit{}, (grants.kept.rest(gs_h),
        (open.grew.host_fail(gs_h, pg, xv, q, q2, most, hmost, hqm, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2),
        step.weaken(19n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
          m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
          step.mapP(19n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
            m2 => K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            +m2 => +hp =>
              ((q2, (p2.fst({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp), (hlt_q2, hq2_m))),
               p2.snd({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp)),
            grow.mem.host_fail(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hlt_fail, eq2, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))
    case False{} +hge_ok:
      +hle_sum_q2 = nat.not.lt.le(q2, Nat.add(pg, xv), hge_ok)
      +hle_most : Li.Le(Nat.add(xv, pg), U32.to_nat(most)) =
        (%K.add.comm(pg, xv) : Li.Le(_, U32.to_nat(most)); K.le.trans(Nat.add(pg, xv), q2, U32.to_nat(most), hle_sum_q2, hq2_m))
      (True{}, (True{}, (hle_most, (grants.kept.rest(gs_h),
        (open.grew.yes(gs_h, pg, xv, most),
        step.mapP(23n, n, top, two, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
          m2 => K.P2({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
          m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
          +m2 => +hp =>
            ((q2, (p2.fst({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp), (hlt_q2, hq2_m))),
             p2.snd({W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}, hp)),
          grow.mem.host_ok(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
            hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hle_sum_q2, eq2, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1)))))))

def grow.mem.host.dispatch(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(pg, xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  gb: Sigma<&2, &2, Nat, q2 =>
    K.P2({Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, 65536n) == True{} : Bool})))>) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, (eg, (hle_qq2, (hq2_m, hlt_q2)))) = gb
  +eq2 = Equal.sym(U32, Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(pg, xv), q)), most), U32.from_nat(q2), eg)
  grow.mem.host.if(Nat.is_lt(q2, Nat.add(pg, xv)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hq2_m, hlt_q2, eq2, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)

def grow.mem.if_q(lt_q: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(q, Nat.add(pg, xv)) == lt_q : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(1, 17n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_q e_lt:
    case True{} +hlt_qsum:
      +hle_qsum = Li.le([q, Nat.add(pg, xv)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, Nat.add(pg, xv), hlt_qsum), Unit{}), {==})
      +hneed_lt : {Nat.is_lt(Nat.sub(Nat.add(pg, xv), q), 65536n) == True{} : Bool} =
        K.le.lt(Nat.sub(Nat.add(pg, xv), q), 65536n,
          Li.le([Nat.sub(Nat.add(pg, xv), q), q, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
            Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n},
            ((%Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(pg, xv), q), q), Nat.add(pg, xv), nat.sub.add(Nat.add(pg, xv), q, hle_qsum)) : Li.Le(1n+_, 65536n); K.lt.le(Nat.add(pg, xv), 65536n, hsum_lt)), Unit{}), {==}))
      grow.mem.host.dispatch(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hle_pq, hlt_q, hlt_qsum, hsum_lt, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1,
        grown.bounds(Sv.Spirv.answer(gs_h), q, Nat.sub(Nat.add(pg, xv), q), most, hmost, hqm, hneed_lt))
    case False{} +hge_cached:
      +hsz1 = p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(17n), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hle_sum_q = nat.not.lt.le(q, Nat.add(pg, xv), hge_cached)
      +hle_most : Li.Le(Nat.add(xv, pg), U32.to_nat(most)) =
        (%K.add.comm(pg, xv) : Li.Le(_, U32.to_nat(most)); K.le.trans(Nat.add(pg, xv), q, U32.to_nat(most), hle_sum_q, hqm))
      (True{}, (False{}, (hle_most, (grants.kept.same(gs_h),
        (open.grew.yes(gs_h, pg, xv, most),
        step.weaken(14n, 23n, n, top, two, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
          step.mapP(14n, n, top, two, Nt.State{ws, gs, Nat.add(xv, pg), cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{pg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 1, most, same_sizes.e1(m, m2, hss), (q, (hsz1, (hlt_q, hqm)))), same_sizes.e2(m, m2, hss)),
            grow.mem.cached(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hlt_q, hle_sum_q, hgs, hdt, ht_hi0, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))

def grow.mem.if_sum(lt_s: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(Nat.add(pg, xv), 65536n) == lt_s : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(1, 17n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_s e_lt:
    case True{} +hsum_lt:
      grow.mem.if_q(Nat.is_lt(q, Nat.add(pg, xv)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hle_pq, hlt_q, hsum_lt, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)
    case False{} +hsum_ge:
      +hsz1 = p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(17n), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hgt : Li.Le(1n+U32.to_nat(most), Nat.add(xv, pg)) =
        (%K.add.comm(pg, xv) : Li.Le(1n+U32.to_nat(most), _);
         K.le.trans(1n+U32.to_nat(most), 65536n, Nat.add(pg, xv), K.lt.le(U32.to_nat(most), 65536n, hmost), nat.not.lt.le(Nat.add(pg, xv), 65536n, hsum_ge)))
      (False{}, (False{}, (Unit{}, (grants.kept.same(gs_h),
        (open.grew.no_le(gs_h, pg, xv, most, hgt),
        step.weaken(8n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
          step.mapP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 1, most, same_sizes.e1(m, m2, hss), (q, (hsz1, (hlt_q, hqm)))), same_sizes.e2(m, m2, hss)),
            grow.mem.big_sum(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hx_lt, hsum_ge, hgs, hdt, ht_hi0, hsp, hi5, hb, hat, hx0, hx1))))))))

def grow.mem.if_x(lt_x: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hle_pq: Li.Le(pg, q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(xv, 65536n) == lt_x : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(1, 17n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_x e_lt:
    case True{} +hx_lt:
      grow.mem.if_sum(Nat.is_lt(Nat.add(pg, xv), 65536n), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hle_pq, hlt_q, hx_lt, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)
    case False{} +hx_ge:
      +hsz1 = p2.fst({W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(17n), U32.from_nat(q), 0), hQ)
      +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
      +hgt : Li.Le(1n+U32.to_nat(most), Nat.add(xv, pg)) =
        Li.le([U32.to_nat(most), xv, pg, 65536n],
          [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{1n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}},
          (K.lt.le(U32.to_nat(most), 65536n, hmost), (nat.not.lt.le(xv, 65536n, hx_ge), Unit{})), {==})
      (False{}, (False{}, (Unit{}, (grants.kept.same(gs_h),
        (open.grew.no_le(gs_h, pg, xv, most, hgt),
        step.weaken(4n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}), {==},
          step.mapP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 1, most), {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 1, most, same_sizes.e1(m, m2, hss), (q, (hsz1, (hlt_q, hqm)))), same_sizes.e2(m, m2, hss)),
            grow.mem.big_x(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hfx, hx_ge, hgs, hvs, hsp, hi5, hb, hat, hx0))))))))

def grow.mem.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  hc: St.Counts(m, 1, 16n, pg),
  hq_most: @+q: Nat -> {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, 65536n) == True{} : Bool} -> Li.Le(q, U32.to_nat(most)),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+q, (+hle_pq, (+hlt_q, (+hsz, (_, hq))))) = hc
  grow.mem.if_x(Nat.is_lt(xv, 65536n), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hfx, hle_pq, hlt_q, {==}, hgs, hdt, ht_hi, hsp, hmost, hq_most(q)(hsz)(hlt_q), (hsz, hq), hi5, hb, hat, hx0, hx1)

# LAW: complete 4-branch simulation of Cd.Grow.put(1, ...) matching Native's Nt.State.grow
def grow.mem(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  hq_most: @+q: Nat -> {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, 65536n) == True{} : Bool} -> Li.Le(q, U32.to_nat(most)),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(1, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowMemResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.mem.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hfx, hgs, hdt, ht_hi, hsp, hmost, inv5.counts.mem(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), hq_most, hi5, hb, hat, hx0, hx1)

def grow.flat.host.if(lt_fail: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +q2: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == True{} : Bool},
  +hle_qq2: Li.Le(q, q2), +hq2_m: Li.Le(q2, U32.to_nat(most)), +hlt_q2: {Nat.is_lt(q2, 65536n) == True{} : Bool},
  +eq2: {U32.from_nat(q2) == Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q)), most) : U32},
  +e_lt: {Nat.is_lt(q2, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == lt_fail : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_fail e_lt:
    case True{} +hlt_fail:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      (False{}, (True{}, (Unit{}, (grants.kept.rest(gs_h),
        (open.grew.host_fail(gs_h, fpg, xv, q, q2, most, hmost, hqm, hlt_qsum, hsum_lt, hlt_q2, hlt_fail, eq2),
        step.weaken(19n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
          m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}), {==},
          step.mapP(19n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
            m2 => K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            +m2 => +hp =>
              ((q2, (p2.fst({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp), (hlt_q2, hq2_m))),
               p2.snd({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp)),
            grow.flat.host_fail(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hlt_fail, eq2, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))
    case False{} +hge_ok:
      +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      +hle_sum_q2 = nat.not.lt.le(q2, Nat.add(fpg, xv), hge_ok)
      +hle_most : Li.Le(Nat.add(xv, fpg), U32.to_nat(most)) =
        (%K.add.comm(fpg, xv) : Li.Le(_, U32.to_nat(most)); K.le.trans(Nat.add(fpg, xv), q2, U32.to_nat(most), hle_sum_q2, hq2_m))
      (True{}, (True{}, (hle_most, (grants.kept.rest(gs_h),
        (open.grew.yes(gs_h, fpg, xv, most),
        step.mapP(23n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, U32.add(pc, 48), acc, Sv.Spirv.rest(Maybe<&2, Nat>, gs_h), xs, qs, most,
          m2 => K.P2({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
          m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
          +m2 => +hp =>
            ((q2, (p2.fst({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp), (hlt_q2, hq2_m))),
             p2.snd({W.Size(m2, 2) == Some{U32.mul(U32.from_nat(q2), 16384)} : Maybe<&2, U32>}, {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}, hp)),
          grow.flat.host_ok(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
            hpg1, hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hlt_q2, hle_sum_q2, eq2, hgs, hdt, ht_hi, hsp, hQ, hi5, hb, hat, hx0, hx1)))))))

def grow.flat.host.dispatch(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hlt_qsum: {Nat.is_lt(q, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  gb: Sigma<&2, &2, Nat, q2 =>
    K.P2({Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), q)), most) == U32.from_nat(q2) : U32},
      K.P2(Li.Le(q, q2), K.P2(Li.Le(q2, U32.to_nat(most)), {Nat.is_lt(q2, 65536n) == True{} : Bool})))>) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+q2, (eg, (hle_qq2, (hq2_m, hlt_q2)))) = gb
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +eq2 = Equal.sym(U32, Sv.Spirv.grown(Sv.Spirv.answer(gs_h), U32.from_nat(q), U32.from_nat(Nat.sub(Nat.add(fpg, xv), q)), most), U32.from_nat(q2), eg)
  grow.flat.host.if(Nat.is_lt(q2, Nat.add(fpg, xv)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, q2, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hpg1, hle_pq, hlt_q, hlt_qsum, hsum_lt, hle_qq2, hq2_m, hlt_q2, eq2, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)

def grow.flat.if_q(lt_q: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hsum_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(q, Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv)) == lt_q : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(2, 19n, q, m),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_q e_lt:
    case True{} +hlt_qsum:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      +hle_qsum = Li.le([q, Nat.add(fpg, xv)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(q, Nat.add(fpg, xv), hlt_qsum), Unit{}), {==})
      +hneed_lt : {Nat.is_lt(Nat.sub(Nat.add(fpg, xv), q), 65536n) == True{} : Bool} =
        K.le.lt(Nat.sub(Nat.add(fpg, xv), q), 65536n,
          Li.le([Nat.sub(Nat.add(fpg, xv), q), q, 65536n], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
            Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n},
            ((%Equal.sym(Nat, Nat.add(Nat.sub(Nat.add(fpg, xv), q), q), Nat.add(fpg, xv), nat.sub.add(Nat.add(fpg, xv), q, hle_qsum)) : Li.Le(1n+_, 65536n); K.lt.le(Nat.add(fpg, xv), 65536n, hsum_lt)), Unit{}), {==}))
      grow.flat.host.dispatch(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hpg1, hle_pq, hlt_q, hlt_qsum, hsum_lt, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1,
        grown.bounds(Sv.Spirv.answer(gs_h), q, Nat.sub(Nat.add(fpg, xv), q), most, hmost, hqm, hneed_lt))
    case False{} +hge_cached:
      +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      +hsz2 = p2.fst({W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(19n), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hle_sum_q = nat.not.lt.le(q, Nat.add(fpg, xv), hge_cached)
      +hle_most : Li.Le(Nat.add(xv, fpg), U32.to_nat(most)) =
        (%K.add.comm(fpg, xv) : Li.Le(_, U32.to_nat(most)); K.le.trans(Nat.add(fpg, xv), q, U32.to_nat(most), hle_sum_q, hqm))
      (True{}, (False{}, (hle_most, (grants.kept.same(gs_h),
        (open.grew.yes(gs_h, fpg, xv, most),
        step.weaken(14n, 23n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}), {==},
          step.mapP(14n, n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws, Nat.add(xv, fpg)}), gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.num{fpg}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 2, most, same_sizes.e2(m, m2, hss), (q, (hsz2, (hlt_q, hqm)))), same_sizes.e1(m, m2, hss)),
            grow.flat.cached(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hpg1, hlt_q, hle_sum_q, hgs, hdt, ht_hi0, hsp, hQ, hi5, hb, hat, hx0, hx1))))))))

def grow.flat.if_sum(lt_s: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +hx_lt: {Nat.is_lt(xv, 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(Nat.add(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), xv), 65536n) == lt_s : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(2, 19n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_s e_lt:
    case True{} +hsum_lt:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      grow.flat.if_q(Nat.is_lt(q, Nat.add(fpg, xv)), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hpg1, hle_pq, hlt_q, hsum_lt, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)
    case False{} +hsum_ge:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      +hsz2 = p2.fst({W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(19n), U32.from_nat(q), 0), hQ)
      +ht_hi0 = Li.le([t, top], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (ht_hi, Unit{}), {==})
      +hgt : Li.Le(1n+U32.to_nat(most), Nat.add(xv, fpg)) =
        (%K.add.comm(fpg, xv) : Li.Le(1n+U32.to_nat(most), _);
         K.le.trans(1n+U32.to_nat(most), 65536n, Nat.add(fpg, xv), K.lt.le(U32.to_nat(most), 65536n, hmost), nat.not.lt.le(Nat.add(fpg, xv), 65536n, hsum_ge)))
      (False{}, (False{}, (Unit{}, (grants.kept.same(gs_h),
        (open.grew.no_le(gs_h, fpg, xv, most, hgt),
        step.weaken(8n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}), {==},
          step.mapP(8n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 2, most, same_sizes.e2(m, m2, hss), (q, (hsz2, (hlt_q, hqm)))), same_sizes.e1(m, m2, hss)),
            grow.flat.big_sum(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hx_lt, hsum_ge, hgs, hdt, ht_hi0, hsp, hi5, hb, hat, hx0, hx1))))))))

def grow.flat.if_x(lt_x: Bool, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +q: Nat, +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hle_pq: Li.Le(Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), q), +hlt_q: {Nat.is_lt(q, 65536n) == True{} : Bool},
  +e_lt: {Nat.is_lt(xv, 65536n) == lt_x : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  +hqm: Li.Le(q, U32.to_nat(most)),
  +hQ: HoldsQ(2, 19n, q, m),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  match lt_x e_lt:
    case True{} +hx_lt:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      grow.flat.if_sum(Nat.is_lt(Nat.add(fpg, xv), 65536n), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
        hpg1, hle_pq, hlt_q, hx_lt, {==}, hgs, hdt, ht_hi, hsp, hmost, hqm, hQ, hi5, hb, hat, hx0, hx1)
    case False{} +hx_ge:
      +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
      +hsz2 = p2.fst({W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}, W.Holds(m, 0, St.At(19n), U32.from_nat(q), 0), hQ)
      +hvs = Li.le([List.length(&2, Nt.Wd, vs), t, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hdt, (ht_hi, Unit{})), {==})
      +hgt : Li.Le(1n+U32.to_nat(most), Nat.add(xv, fpg)) =
        Li.le([U32.to_nat(most), xv, fpg, 65536n],
          [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.v{1n}}],
          Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}},
          (K.lt.le(U32.to_nat(most), 65536n, hmost), (nat.not.lt.le(xv, 65536n, hx_ge), Unit{})), {==})
      (False{}, (False{}, (Unit{}, (grants.kept.same(gs_h),
        (open.grew.no_le(gs_h, fpg, xv, most, hgt),
        step.weaken(4n, 23n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
          m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}), {==},
          step.mapP(4n, n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.none{}), cs, bank, c, m, U32.add(pc, 48), acc, gs_h, xs, qs, most,
            m2 => SameSizes(m, m2),
            m2 => K.P2(SizeBound(m2, 2, most), {W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>}),
            +m2 => +hss =>
              (size.bound.same(m, m2, 2, most, same_sizes.e2(m, m2, hss), (q, (hsz2, (hlt_q, hqm)))), same_sizes.e1(m, m2, hss)),
            grow.flat.big_x(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
              hfx, hx_ge, hgs, hvs, hsp, hi5, hb, hat, hx0))))))))

def grow.flat.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  hc: St.Counts(m, 2, 18n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))),
  hq_most: @+q: Nat -> {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, 65536n) == True{} : Bool} -> Li.Le(q, U32.to_nat(most)),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  (+q, (+hle_pq, (+hlt_q, (+hsz, (_, hq))))) = hc
  grow.flat.if_x(Nat.is_lt(xv, 65536n), n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, q, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hpg1, hfx, hle_pq, hlt_q, {==}, hgs, hdt, ht_hi, hsp, hmost, hq_most(q)(hsz)(hlt_q), (hsz, hq), hi5, hb, hat, hx0, hx1)

# LAW: complete 4-branch simulation of Cd.Grow.put(2, ...) matching Native's Nt.State.flat.grow
def grow.flat(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +x: Cd.Ref, +xv: Nat, +t: Nat, +rc: U32, +rtop: Nat, +rxs: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hpg1: Li.Le(1n, pg),
  +hfx: {N.fits(32n, xv) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hdt: Li.Le(1n+List.length(&2, Nt.Wd, vs), t), +ht_hi: Li.Le(2n+t, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hmost: {Nat.is_lt(U32.to_nat(most), 65536n) == True{} : Bool},
  hq_most: @+q: Nat -> {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} -> {Nat.is_lt(q, 65536n) == True{} : Bool} -> Li.Le(q, U32.to_nat(most)),
  +hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Grow.put(2, x, List.length(&2, Nt.Wd, vs), t, Cd.Out{rc, rtop, rxs})), n, m, pc, kc),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  hx0: XArg0(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc),
  hx1: XArg1(x, xv, n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, pc, kc)) ->
  GrowFlatResult(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, xv, c, m, pc, acc, gs_h, xs, qs, most):
  grow.flat.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, x, xv, t, rc, rtop, rxs, c, m, pc, kc, acc, gs_h, xs, qs, most,
    hpg1, hfx, hgs, hdt, ht_hi, hsp, hmost, inv5.counts.flat(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m, hi5), hq_most, hi5, hb, hat, hx0, hx1)
