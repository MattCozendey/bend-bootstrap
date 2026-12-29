import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/eight.bend as Ei
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/words.bend as Mw
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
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

# L8 soundness for memory, register, array, byte-put, and cell-allocation instructions
# ====================================================================================
#
# Proves machine turn/model-step lemmas for Nt.Ins.set, Nt.Ins.store, Nt.Ins.put,
# Nt.Ins.flat_get, Nt.Ins.flat_set, and Cell.put (cell, cell_two, Q0 pair, new).
# All lemmas preserve Sp.Inv, Ov.Reads(m, 0, 5, 0), and Bl.Same3.

# Invariant with control word 5 == 0 and generic step engine
# ----------------------------------------------------------

def P2T(-A: Data, -B: Type) -> Type:
  Sigma<&2, &1, A, _ => B>

def P2TT(-A: Type, -B: Type) -> Type:
  Sigma<&1, &1, A, _ => B>

def lt.zero.false(p: Nat, h: {Nat.is_lt(p, 0n) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match p h:
    case 0n h0: h0
    case 1n+_ h0: h0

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

def inv.mem.counts(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Counts(m, 1, 16n, pg):
  (_, (_, ((_, (_, (hcnt, _))), _))) = hi
  hcnt

def inv.mem.words(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Words(ws, n, m, 1, 0n):
  (_, (_, ((_, (hmem, _)), _))) = hi
  hmem

def inv.arrays(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m):
  (_, (_, ((_, (_, (_, harr))), _))) = hi
  harr

def same.buf.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +d: Mm.Buffer, +m2: Mm.Buffers, +t: U32, +hne: {U32.is_eq(t, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  (_, em) = hm
  %em : {Mm.Buffers.at(_, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), t, hne)

def same.buf.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +t: U32, +hne: {U32.is_eq(t, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  match a:
    case None{}:
      K.none.some(Mm.Buffers, {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}, m2, w)
    case Some{+d}:
      same.buf.write.made(m, b, j, v, d, m2, t, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w))

def same.buf.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +t: U32,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(t, b) == False{} : Bool}) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  same.buf.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, t, hne, w)

def same.buf.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +t: U32, +hne: {U32.is_eq(t, b) == False{} : Bool},
  hf: Sigma<&2, &2, Mm.Buffers, c => K.P2({Me.Write(m, b, j, l0) == Some{c} : Maybe<&2, Mm.Buffers>}, {Me.Write(c, b, U32.add(j, 1), h0) == Some{m2} : Maybe<&2, Mm.Buffers>})>) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  (+c, (w1, w2)) = hf
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, t), Mm.Buffers.at(c, t), Mm.Buffers.at(m, t),
    same.buf.write(c, b, U32.add(j, 1), h0, m2, t, w2, hne), same.buf.write(m, b, j, l0, c, t, w1, hne))

def same.buf.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +t: U32,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(t, b) == False{} : Bool}) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  same.buf.put.of(m, b, j, l0, h0, m2, t, hne, W.first(m, b, j, l0, h0, m2, p))

def same.buf.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +t: U32, +hne: {U32.is_eq(t, 0) == False{} : Bool}, l: Lo.Lows(vs, m, m2)) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  match vs l:
    case Nil{} e:
      %e : {Mm.Buffers.at(_, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, t), Mm.Buffers.at(m1, t), Mm.Buffers.at(m, t),
        same.buf.low(rest, m1, m2, t, hne, more), same.buf.write(m, 0, i, x, m1, t, w, hne))

# Buffer 2 unchanged and buffer 1 & 2 sizes preserved (for FlatZero and hq_most)
def SameMem(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>},
    K.P2({W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>},
         {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}))

def same.mem.refl(+m: Mm.Buffers) -> SameMem(m, m):
  ({==}, ({==}, {==}))

def same.mem.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameMem(m, m1), h2: SameMem(m1, m2)) -> SameMem(m, m2):
  (a1, (s1_1, s2_1)) = h1
  (a2, (s1_2, s2_2)) = h2
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), a2, a1),
   (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), s1_2, s1_1),
    Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), s2_2, s2_1)))

def same.mem.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne2: {U32.is_eq(2, b) == False{} : Bool}) -> SameMem(m, m2):
  (same.buf.write(m, b, j, v, m2, 2, w, hne2),
   (W.size(m, b, j, v, m2, 1, w), W.size(m, b, j, v, m2, 2, w)))

def same.mem.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b, j, l0, h0, m2), +hne2: {U32.is_eq(2, b) == False{} : Bool}) -> SameMem(m, m2):
  (same.buf.put(m, b, j, l0, h0, m2, 2, p, hne2),
   (W.puts.size(m, b, j, l0, h0, m2, 1, p), W.puts.size(m, b, j, l0, h0, m2, 2, p)))

def same.mem.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameMem(m, m2):
  (same.buf.low(vs, m, m2, 2, {==}, l),
   (Lo.size(vs, m, m2, 1, l), Lo.size(vs, m, m2, 2, l)))

# Buffer 1 unchanged and buffer 1 & 2 sizes preserved (for flat_get and flat_set)
def SameFlat(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
    K.P2({W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>},
         {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}))

def same.flat.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameFlat(m, m1), h2: SameFlat(m1, m2)) -> SameFlat(m, m2):
  (a1, (s1_1, s2_1)) = h1
  (a2, (s1_2, s2_2)) = h2
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), a2, a1),
   (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), s1_2, s1_1),
    Equal.trans(Maybe<&2, U32>, W.Size(m2, 2), W.Size(m1, 2), W.Size(m, 2), s2_2, s2_1)))

def same.flat.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b, j, l0, h0, m2), +hne1: {U32.is_eq(1, b) == False{} : Bool}) -> SameFlat(m, m2):
  (same.buf.put(m, b, j, l0, h0, m2, 1, p, hne1),
   (W.puts.size(m, b, j, l0, h0, m2, 1, p), W.puts.size(m, b, j, l0, h0, m2, 2, p)))

def same.flat.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameFlat(m, m2):
  (same.buf.low(vs, m, m2, 1, {==}, l),
   (Lo.size(vs, m, m2, 1, l), Lo.size(vs, m, m2, 2, l)))

def StepTo(+max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m3 =>
    K.P2(L.Le(k, max_k),
      K.P2(Bl.Same3(m, m3),
        K.P2(SameMem(m, m3),
          K.P2(Inv5(n, top, two, s2, vs2, cs, bank, m3),
            Aw.At(Md.Steps(k, c, most), m3, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs, xs, qs)))))>>

def r5.put.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hb0: {U32.is_eq(0, b0) == False{} : Bool}, r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.puts.other(m, b0, j0, l0, h0, m2, 0, 5, p, St.apart.buf(b0, j0, 0, 5, hb0), St.apart.buf(b0, U32.add(j0, 1), 0, 5, hb0)), r5)

def r5.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: {U32.is_eq(0, b0) == False{} : Bool}, r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.other(m, b0, j0, v0, m2, 0, 5, w, St.apart.buf(b0, j0, 0, 5, hb0)), r5)

def r5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k), r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  +ne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m, 0, 5), Some{0},
    W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, ne2)), r5)

def re.lo.k(n: Re.Nums, +x: U32, +h: Cd.Word32) -> {Re.Lo(n, Cd.Ref.const{Cd.Word32.k{x}, h}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def re.hi.k(n: Re.Nums, +l: Cd.Word32, +x: U32) -> {Re.Hi(n, Cd.Ref.const{l, Cd.Word32.k{x}}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def step.trans.of(+k1: Nat, +k2: Nat, +j1: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hj1: L.Le(j1, k1), +s3_1: Bl.Same3(m, m1), sm_1: SameMem(m, m1),
  st2: StepTo(k2, n, top, two, s2, vs2, cs, bank, Md.Steps(j1, c, most), m1, pc2, acc2, gs, xs, qs, most)) ->
  StepTo(Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+j2, (+m2, (+hj2, (+s3_2, (sm_2, (hi2, hat2)))))) = st2
  +sp = List.length(&2, Fr.Saved, cs)
  +hj = Li.le([j1, k1, j2, k2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hj1, (hj2, Unit{})), {==})
  (Nat.add(j1, j2), (m2,
    (hj,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Md.Steps(Nat.add(j1, j2), c, most), Md.Steps(j2, Md.Steps(j1, c, most), most), Hs.steps.add(j1, j2, c, most)) :
          Aw.At(_, m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs, xs, qs);
        hat2))))))

def step.trans(+k1: Nat, +k2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  st1: StepTo(k1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, gs, xs, qs, most),
  go: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
    Aw.At(c1, m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc1, gs, xs, qs) ->
    StepTo(k2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, gs, xs, qs, most)) ->
  StepTo(Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (hi1, hat1)))))) = st1
  step.trans.of(k1, k2, j1, n, top, two, s2, vs2, cs, bank, c, m, m1, pc2, acc2, gs, xs, qs, most, hj1, s3_1, sm_1,
    go(Md.Steps(j1, c, most))(m1)(s3_1)(hi1)(hat1))

def wake.turn.fin(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sm_1: SameMem(m, m1),
  hup: Aw.Up(Md.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+m2, (+s3_2, (sm_2, (hi2, turn)))) = res
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, gs, xs, qs, most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
          Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs, xs, qs);
        at2))))))

def wake.turn.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sm_1 = same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn.fin(n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, gs, xs, qs, most, hk, s3_1, sm_1, hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+hi, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn.go(n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, gs, xs, qs, most, hgs, hvs, hsp, hi,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat),
    body)

# 1. Nt.Ins.set (Ma.Op.set / Reg.put)
# -----------------------------------

def at.reg8(+i: Nat) -> {O.Left(U32.add(8, U32.from_nat(i)), 1n) == St.At(Nat.add(8n, i)) : U32}:
  %Equal.sym(U32, U32.from_nat(i), Gr.U(i), N.u32.from(i)) : {O.Left(U32.add(8, _), 1n) == O.Left(U32.from_nat(Nat.add(8n, i)), 1n) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(8n, i)), Gr.U(Nat.add(8n, i)), N.u32.from(Nat.add(8n, i))) : {O.Left(U32.add(8, Gr.U(i)), 1n) == O.Left(_, 1n) : U32}
  Equal.cong(U32, U32, x => O.Left(x, 1n), U32.add(8, Gr.U(i)), Gr.U(Nat.add(8n, i)),
    Gr.eq([i], [], Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, {==}))

def set.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: Li.Le(1n+i, 8n), +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hk: {N.fits(31n, Nat.add(8n, i)) == True{} : Bool},
  rw: Re.Is(n, w, xl, xh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(8n, i)), xl, xh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +k = Nat.add(8n, i)
  +hge6 = Li.le([i], [], Li.E.k{6n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Unit{}, {==})
  +hp2 : {T.Puts(m1, 0, O.Left(U32.add(8, U32.from_nat(i)), 1n), xl, xh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Left(U32.add(8, U32.from_nat(i)), 1n), St.At(k), at.reg8(i)) : {T.Puts(m1, 0, _, xl, xh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 0, St.At(k), xl, xh, m2, hp, {==}),
     (same.mem.put(m1, 0, St.At(k), xl, xh, m2, hp, {==}),
      ((Wr.inv.put.reg(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, i, w, xl, xh, hp, hi8, hgs, hvs, hsp, rw, hi1),
        r5.put.ctl(m1, k, xl, xh, m2, hp, hk, hge6, r5_1)),
       D.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.add(8, U32.from_nat(i)), xl, xh, fp, m2,
         ins, Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, m2, hp2), ({==}, {==}))))))

def set.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hi8: Li.Le(1n+i, 8n), +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  rw: Re.Is(n, w, xl, xh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+hi1, r5_1) = hi5
  +hr1 = inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +k = Nat.add(8n, i)
  +hk_end = Li.le([i, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (hi8, Unit{}), {==})
  +hk = Fr.room.fits(m1, top, k, hr1, hk_end)
  set.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, hgs, hvs, hsp, hk, rw, hi1, r5_1, ins,
    Fr.room.can(m1, top, k, xl, xh, hr1, hk_end))

# LAW: Ma.Op.set (Reg.put(8 + i, x, ...)) updates register i in Nt.State in <= 2 model steps
def ins.set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: Li.Le(1n+i, 8n), +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  rw: Re.Is(n, w, xl, xh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      set.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, w, e_ins, xl, xh, yl, yh, m1, pc, acc, hi8, hgs, hvs, hsp, rw, hi1, fins(m1)(ws1)(lw)))

# 2. Nt.Ins.store (Ma.Op.store)
# -----------------------------

def mem.get.set.at0(ws: List<&2, Nt.Wd>, +w: Nt.Wd) ->
  {Nt.Mem.get(Nt.Wds.set(ws, 0n, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def mem.get.set.ne1(+ws: List<&2, Nt.Wd>, b: Nat, +w: Nt.Wd, hne: {Nat.is_eq(b, 1n) == False{} : Bool}) ->
  {Nt.Mem.get(Nt.Wds.set(ws, b, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match b hne:
    case 0n _:
      mem.get.set.at0(ws, w)
    case 1n+0n hf:
      K.ft({Nt.Mem.get(Nt.Wds.set(ws, 1n, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}, hf)
    case 1n+(1n+a) _:
      Wr.mem.get.set.gt1(ws, a, w)

def mem.has.le(+b: Nat, +pg: Nat, h: {Nt.Mem.has(b, pg) == True{} : Bool}) -> Li.Le(1n+b, Q.times2(13n, pg)):
  %Fr.mul.times2(13n, pg) : Li.Le(1n+b, _)
  K.lt.le(b, Nat.mul(pg, Nt.Page.words()), h)

def inv.put.mem.any(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +b: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 1, St.At(b), lo, hi, m2),
  +hb: Li.Le(1n+b, Q.times2(13n, pg)),
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hsz2 : {W.Size(m2, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 1, St.At(b), lo, hi, m2, 1, p), hsz)
  +p0 : W.Put(m, 1, St.At(Nat.add(b, 0n)), lo, hi, m2) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : W.Put(m, 1, St.At(_), lo, hi, m2); p)
  +hle_q0 : Li.Le(1n+Nat.add(b, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hws0 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), 0n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, ws), 0n), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : {N.fits(31n, _) == True{} : Bool}; hws)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, b, w), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, b, w), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), mem.get.set.ne1(ws, b, w, hne1)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       +fws => fa => St.words.put.buf(fws, m, 1, St.At(b), lo, hi, m2, n, 2, 0n, p, {==}, fa),
       +fpg => fc => Wr.counts.put.buf(m, 1, St.At(b), lo, hi, m2, 2, 18n, fpg, p, {==}, fc)))
  (Wr.calm.put.buf(m, 1, St.At(b), lo, hi, m2, two, p, {==}, {==}, hcalm),
   (Fr.room.put(m, 1, St.At(b), lo, hi, m2, top, p, hroom),
    ((St.words.put.buf(gs, m, 1, St.At(b), lo, hi, m2, n, 0, 8n, p, {==}, hgs),
      (Rf.words.put.set(ws, b, m, 1, q, lo, hi, m2, n, w, 0n, p0, hsz2, fq, hle_q0, hws0, hr, hmem),
       (Wr.counts.put.buf(m, 1, St.At(b), lo, hi, m2, 1, 16n, pg, p, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (St.words.put.buf(vs, m, 1, St.At(b), lo, hi, m2, n, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), p, {==}, hvs),
      Wr.calls.put.buf(cs, n, top, m, 1, St.At(b), lo, hi, m2, p, {==}, hcalls)))))

def le.q.fits8(+a0: Nat, +q: Nat, +fq: {N.fits(16n, q) == True{} : Bool}, hle: Li.Le(1n+a0, Q.times2(13n, q))) ->
  {N.fits(32n, Q.times2(3n, a0)) == True{} : Bool}:
  +f29q = Fr.fits.times2(13n, 16n, q, fq)
  +f29a = N.fits.le(29n, a0, Q.times2(13n, q), Li.le([a0, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle, Unit{}), {==}), f29q)
  Fr.fits.times2(3n, 29n, a0, f29a)

def wd.plus.lo(+n: Re.Nums, a_wd: Nt.Wd, +i: Nat, +b: Nat, +xl: U32, +xh: U32,
  hplus: {Nt.Wd.plus(Some{a_wd}, i) == Some{b} : Maybe<&2, Nat>},
  ra: Re.Is(n, a_wd, xl, xh)) ->
  Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>:
  match a_wd hplus ra:
    case Nt.Wd.adr{+a0} hp Tuple{_, Tuple{elo, _}}:
      (a0, (Equal.sym(Nat, Nat.add(i, a0), b, K.some.inj(Nat, Nat.add(i, a0), b, hp)),
        Equal.trans(U32, xl, Re.Lo(n, Cd.Address(a0)), Cd.Low8(a0), elo, re.lo.k(n, Cd.Low8(a0), Cd.Word32.k{U32.shrn(U32.from_nat(a0), 29n)}))))
    case Nt.Wd.ptr{+t, +d, +a0, +u} hp Tuple{_, Tuple{elo, _}}:
      (a0, (Equal.sym(Nat, Nat.add(i, a0), b, K.some.inj(Nat, Nat.add(i, a0), b, hp)),
        Equal.trans(U32, xl, Re.Lo(n, Cd.Ref.const{Cd.Word32.k{Cd.Low8(a0)}, Cd.Ptr.high(t, d, u)}), Cd.Low8(a0), elo, re.lo.k(n, Cd.Low8(a0), Cd.Ptr.high(t, d, u)))))
    case Nt.Wd.ctor{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.odd{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.lab{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.rfl{} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.opq{} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.nil{} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.nat{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.word{_, _} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.u32{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.fun{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.exp{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.none{} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.hdr{_, _} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.fwd{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.num{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.arr{_, _, _, _} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.flat{_, _} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.slot{_, _} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)
    case Nt.Wd.raw{_} hp _:
      K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp)

def store.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eaddr: {U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  can: W.Can.two(m1, 1, St.At(b), yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp2 : {T.Puts(m1, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, yl, yh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 1, St.At(b), yl, yh, m2, hp, {==}),
     (same.mem.put(m1, 1, St.At(b), yl, yh, m2, hp, {==}),
      ((inv.put.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, w, yl, yh, hp, hb, hne1, hws, rw, hi1),
        r5.put.buf(m1, 1, St.At(b), yl, yh, m2, hp, {==}, r5_1)),
       D.none(55, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, fp, m2,
         ins, Ch.store(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, m2, hp2), ({==}, {==}))))))

def store.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +ha0_q : Li.Le(1n+a0, Q.times2(13n, q)) =
    Li.le([a0, i, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, ((%eb : Li.Le(1n+_, Q.times2(13n, q)); hle_q), Unit{}), {==})
  +hf8 = le.q.fits8(a0, q, fq, ha0_q)
  +eaddr : {U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%Equal.sym(U32, xl, Cd.Low8(a0), exl) : {U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32};
     %Equal.sym(Nat, b, Nat.add(i, a0), eb) : {U32.add(O.Right(Cd.Low8(a0), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32};
     %K.add.comm(a0, i) : {U32.add(O.Right(Cd.Low8(a0), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32};
     Rf.cell.addr(a0, i, hf8))
  store.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eaddr, hb, hne1, hws, rw, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, yl, yh, hsz, fq, hle_q))

def store.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+hi1, r5_1) = hi5
  store.body.cnt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, r5_1, ins,
    inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))

def ins.store.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  rw: Re.Is(n, w, yl, yh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh),
  hlo: Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  (+a0, (+eb, +exl)) = hlo
  +hb = mem.has.le(b, pg, hhas)
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      store.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, i, b, w, e_ins, xl, xh, yl, yh, m1, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, fins(m1)(ws1)(lw)))

# LAW: Ma.Op.store writes word w to cell/address slot b = i + a0 in buffer 1 in <= 2 model steps
def ins.store(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a_wd: Nt.Wd, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hplus: {Nt.Wd.plus(Some{a_wd}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  ra: Re.Is(n, a_wd, xl, xh), rw: Re.Is(n, w, yl, yh),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  ins.store.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, i, b, w, e_ins, xl, xh, yl, yh, c, m, pc, acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hhas, hne1, hws, rw, hi5, hat, fins, wd.plus.lo(n, a_wd, i, b, xl, xh, hplus, ra))

# 3. Nt.Ins.put (Ma.Op.add + Ma.Op.put)
# -------------------------------------

# 3a. Scratch local write for Ma.Op.add (local n = len(vs), keeping vs unchanged)

def inv.put.scratch(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m)) ->
  Inv5(n, top, two, s, vs, cs, bank, m2):
  ((calm, (+hr, (his, (hloc, hcalls)))), r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), d, fp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hvs_d, Unit{}), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  ((St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
    (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
     (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
      (St.words.put.above(vs, m, 0, k, rl, rh, m2, n, fp, p, hk, hvs_k, hloc),
       Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls))))),
   r5.put.ctl(m, k, rl, rh, m2, p, hk, hge6, r5))

def put.add.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sm_1: SameMem(m, m1), +s1_1: {Mm.Buffers.at(m1, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfit: {N.fits(31n, Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == True{} : Bool},
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  hup: Aw.Up(Md.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs_h, xs, qs}),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(xl, yl), xh)) ->
  Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k2, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(xl, yl), xh),
            Aw.At(Md.Steps(k2, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)))))))>>:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(d, fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(slot), Sp.place.comm(fp, d)) : {T.Puts(m1, 0, _, U32.add(xl, yl), xh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  turn = D.one(7, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(d), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(d), U32.add(xl, yl), xh, U32.from_nat(fp), m1, m2,
    ins, V.add(xl, xh, yl, yh, m1)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(d)), ({==}, {==}), hp2)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, gs_h, xs, qs, most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, hp, {==}), s3_1),
      (same.mem.trans(m, m1, m2, sm_1, same.mem.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, hp, {==})),
       (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), same.buf.put(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, 1, hp, {==}), s1_1),
        (inv.put.scratch(n, top, two, s, vs, cs, bank, d, U32.add(xl, yl), xh, m1, m2, hgs, hvs_d, hd_top, hsp, hp, (hi1, r5_1)),
         (W.puts.there(m1, 0, St.At(slot), U32.add(xl, yl), xh, m2, St.at.ne.next(slot, hfit), hp),
          %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
            Aw.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs);
          at2))))))))

def put.add.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(xl, yl), xh),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)))))))>>:
  (_, (+hr0, _)) = hi
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sm_1 = same.mem.low(ws1, m, m1, lw)
  +s1_1 = same.buf.low(ws1, m, m1, 1, {==}, lw)
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd_top, Unit{})), {==})
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  +hr1 = Fr.room.low(ws1, m, m1, top, lw, hr0)
  +slot = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd_top)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  put.add.put(n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, k, m, m1, pc, acc, left, b, ts, gs_h, xs, qs, most,
    hk, s3_1, sm_1, s1_1, hgs, hvs_d, hd_top, hsp, hfit, hi1, r5_1, hup, fins(m1)(ws1)(lw), Fr.room.can(m1, top, slot, U32.add(xl, yl), xh, hr1, hlt_end))

# LAW: Ma.Op.add into scratch local d >= len(vs) stores (xl + yl, xh) while keeping Inv5 unchanged
def put.add(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), U32.add(xl, yl), xh),
            Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs)))))))>>:
  (+hi, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd_top, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  put.add.go(n, top, two, s, vs, cs, bank, d, e_ins, xl, xh, yl, yh, c, m, pc, acc, gs_h, xs, qs, most, hgs, hvs_d, hd_top, hsp, hi,
    Hs.wake5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat), fins)

# 3b. Byte-in-word patching algebra for Ma.Op.put

def Cat4B(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) -> Word(32n):
  Wd.cat(16n, 16n, Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, b2, b3))

def B0(w: Word(32n)) -> Word(8n):
  Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w))

def B1(w: Word(32n)) -> Word(8n):
  Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w))

def B2(w: Word(32n)) -> Word(8n):
  Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w))

def B3(w: Word(32n)) -> Word(8n):
  Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w))

def cat4b.eta(+w: Word(32n)) -> {Cat4B(B0(w), B1(w), B2(w), B3(w)) == w : Word(32n)}:
  %Equal.sym(Word(16n), Wd.cat(8n, 8n, B0(w), B1(w)), Sd.Word.low(16n, 16n, w), Wd.cat.eta(8n, 8n, Sd.Word.low(16n, 16n, w))) :
    {Wd.cat(16n, 16n, _, Wd.cat(8n, 8n, B2(w), B3(w))) == w : Word(32n)}
  %Equal.sym(Word(16n), Wd.cat(8n, 8n, B2(w), B3(w)), Sd.Word.high(16n, 16n, w), Wd.cat.eta(8n, 8n, Sd.Word.high(16n, 16n, w))) :
    {Wd.cat(16n, 16n, Sd.Word.low(16n, 16n, w), _) == w : Word(32n)}
  Wd.cat.eta(16n, 16n, w)

def four.cat4b(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Cat4B(b0, b1, b2, b3)}, r) == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}:
  %Equal.sym(Word(16n), Sd.Word.low(16n, 16n, Cat4B(b0, b1, b2, b3)), Wd.cat(8n, 8n, b0, b1), Wd.low.cat(16n, 16n, Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, b2, b3))) :
    {Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), Con{Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, Cat4B(b0, b1, b2, b3))), Con{Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Cat4B(b0, b1, b2, b3))), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(16n), Sd.Word.high(16n, 16n, Cat4B(b0, b1, b2, b3)), Wd.cat(8n, 8n, b2, b3), Wd.high.cat(16n, 16n, Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, b2, b3))) :
    {Con{Sd.Word.low(8n, 8n, Wd.cat(8n, 8n, b0, b1)), Con{Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b0, b1)), Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, Wd.cat(8n, 8n, b0, b1)), b0, Wd.low.cat(8n, 8n, b0, b1)) :
    {Con{_, Con{Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b0, b1)), Con{Sd.Word.low(8n, 8n, Wd.cat(8n, 8n, b2, b3)), Con{Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b2, b3)), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b0, b1)), b1, Wd.high.cat(8n, 8n, b0, b1)) :
    {Con{b0, Con{_, Con{Sd.Word.low(8n, 8n, Wd.cat(8n, 8n, b2, b3)), Con{Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b2, b3)), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, Wd.cat(8n, 8n, b2, b3)), b2, Wd.low.cat(8n, 8n, b2, b3)) :
    {Con{b0, Con{b1, Con{_, Con{Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b2, b3)), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.high(8n, 8n, Wd.cat(8n, 8n, b2, b3)), b3, Wd.high.cat(8n, 8n, b2, b3)) :
    {Con{b0, Con{b1, Con{b2, Con{_, r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  {==}

def and.cat4b(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Word.and(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)) == Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3)) : Word(32n)}:
  Equal.trans(Word(32n), Word.and(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)),
    Wd.cat(16n, 16n, Word.and(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1)), Word.and(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))),
    Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3)),
    Wd.and.cat(16n, 16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)),
    (%Equal.sym(Word(16n), Word.and(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1)), Wd.cat(8n, 8n, Word.and(8n, a0, b0), Word.and(8n, a1, b1)), Wd.and.cat(8n, 8n, a0, b0, a1, b1)) :
      {Wd.cat(16n, 16n, _, Word.and(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))) == Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3)) : Word(32n)};
     %Equal.sym(Word(16n), Word.and(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)), Wd.cat(8n, 8n, Word.and(8n, a2, b2), Word.and(8n, a3, b3)), Wd.and.cat(8n, 8n, a2, b2, a3, b3)) :
      {Wd.cat(16n, 16n, Wd.cat(8n, 8n, Word.and(8n, a0, b0), Word.and(8n, a1, b1)), _) == Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3)) : Word(32n)};
     {==}))

def or.cat4b(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Word.or(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)) == Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)),
    Wd.cat(16n, 16n, Word.or(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1)), Word.or(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))),
    Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)),
    Wd.or.cat(16n, 16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)),
    (%Equal.sym(Word(16n), Word.or(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1)), Wd.cat(8n, 8n, Word.or(8n, a0, b0), Word.or(8n, a1, b1)), Wd.or.cat(8n, 8n, a0, b0, a1, b1)) :
      {Wd.cat(16n, 16n, _, Word.or(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))) == Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)) : Word(32n)};
     %Equal.sym(Word(16n), Word.or(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)), Wd.cat(8n, 8n, Word.or(8n, a2, b2), Word.or(8n, a3, b3)), Wd.or.cat(8n, 8n, a2, b2, a3, b3)) :
      {Wd.cat(16n, 16n, Wd.cat(8n, 8n, Word.or(8n, a0, b0), Word.or(8n, a1, b1)), _) == Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)) : Word(32n)};
     {==}))

def resize8.cat4b(b: Word(8n)) -> {Sd.Word.resize(8n, 32n, b) == Cat4B(b, Word.zero(8n), Word.zero(8n), Word.zero(8n)) : Word(32n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl8.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 8n) == U32{Cat4B(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl16.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 16n) == U32{Cat4B(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl24.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 24n) == U32{Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def PutByte(l: U32, y1: U32, +sh: Nat) -> U32:
  U32.or(U32.and(l, U32.xor(O.Left(255, sh), 4294967295)), O.Left(y1, sh))

def put.b0(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n) == U32{Cat4B(byte, b1, b2, b3)} : U32}:
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, byte), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)), resize8.cat4b(byte)) :
    {U32{Word.or(32n, Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Word.zero(8n), Wd.ones(8n), Wd.ones(8n), Wd.ones(8n))), _)} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Word.zero(8n), Wd.ones(8n), Wd.ones(8n), Wd.ones(8n))),
    Cat4B(Word.and(8n, b0, Word.zero(8n)), Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))),
    and.cat4b(b0, b1, b2, b3, Word.zero(8n), Wd.ones(8n), Wd.ones(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Word.zero(8n)), Word.zero(8n), Wd.and.zero(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b1, Wd.ones(8n)), b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), _, Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b2, Wd.ones(8n)), b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), b1, _, Word.and(8n, b3, Wd.ones(8n))), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b3, Wd.ones(8n)), b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), b1, b2, _), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(Word.zero(8n), b1, b2, b3), Cat4B(byte, Word.zero(8n), Word.zero(8n), Word.zero(8n))),
    Cat4B(Word.or(8n, Word.zero(8n), byte), Word.or(8n, b1, Word.zero(8n)), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n))),
    or.cat4b(Word.zero(8n), b1, b2, b3, byte, Word.zero(8n), Word.zero(8n), Word.zero(8n))) :
    {U32{_} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, Word.zero(8n), byte), byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(_, Word.or(8n, b1, Word.zero(8n)), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b1, Word.zero(8n)), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(byte, _, Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b2, Word.zero(8n)), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(byte, b1, _, Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b3, Word.zero(8n)), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(byte, b1, b2, _)} == U32{Cat4B(byte, b1, b2, b3)} : U32}
  {==}

def put.b1(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n) == U32{Cat4B(b0, byte, b2, b3)} : U32}:
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n))}, shl8.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{Cat4B(Wd.ones(8n), Word.zero(8n), Wd.ones(8n), Wd.ones(8n))}), _) == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Wd.ones(8n), Word.zero(8n), Wd.ones(8n), Wd.ones(8n))),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), Word.and(8n, b1, Word.zero(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Word.zero(8n), Wd.ones(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, Word.and(8n, b1, Word.zero(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b1, Word.zero(8n)), Word.zero(8n), Wd.and.zero(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b2, Wd.ones(8n)), b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, Word.zero(8n), _, Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b3, Wd.ones(8n)), b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, Word.zero(8n), b2, _), Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, Word.zero(8n), b2, b3), Cat4B(Word.zero(8n), byte, Word.zero(8n), Word.zero(8n))),
    Cat4B(Word.or(8n, b0, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n))),
    or.cat4b(b0, Word.zero(8n), b2, b3, Word.zero(8n), byte, Word.zero(8n), Word.zero(8n))) :
    {U32{_} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b0, Word.zero(8n)), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, Word.or(8n, Word.zero(8n), byte), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, Word.zero(8n), byte), byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, _, Word.or(8n, b2, Word.zero(8n)), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b2, Word.zero(8n)), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(b0, byte, _, Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b3, Word.zero(8n)), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(b0, byte, b2, _)} == U32{Cat4B(b0, byte, b2, b3)} : U32}
  {==}

def put.b2(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n) == U32{Cat4B(b0, b1, byte, b3)} : U32}:
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n))}, shl16.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{Cat4B(Wd.ones(8n), Wd.ones(8n), Word.zero(8n), Wd.ones(8n))}), _) == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Wd.ones(8n), Wd.ones(8n), Word.zero(8n), Wd.ones(8n))),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Word.zero(8n)), Word.and(8n, b3, Wd.ones(8n))),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Wd.ones(8n), Word.zero(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Word.zero(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b1, Wd.ones(8n)), b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, Word.and(8n, b2, Word.zero(8n)), Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b2, Word.zero(8n)), Word.zero(8n), Wd.and.zero(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, b1, _, Word.and(8n, b3, Wd.ones(8n))), Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b3, Wd.ones(8n)), b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, b1, Word.zero(8n), _), Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, b1, Word.zero(8n), b3), Cat4B(Word.zero(8n), Word.zero(8n), byte, Word.zero(8n))),
    Cat4B(Word.or(8n, b0, Word.zero(8n)), Word.or(8n, b1, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte), Word.or(8n, b3, Word.zero(8n))),
    or.cat4b(b0, b1, Word.zero(8n), b3, Word.zero(8n), Word.zero(8n), byte, Word.zero(8n))) :
    {U32{_} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b0, Word.zero(8n)), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, Word.or(8n, b1, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b1, Word.zero(8n)), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(b0, _, Word.or(8n, Word.zero(8n), byte), Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, Word.zero(8n), byte), byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, b1, _, Word.or(8n, b3, Word.zero(8n)))} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b3, Word.zero(8n)), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(b0, b1, byte, _)} == U32{Cat4B(b0, b1, byte, b3)} : U32}
  {==}

def put.b3(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n) == U32{Cat4B(b0, b1, b2, byte)} : U32}:
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte)}, shl24.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{Cat4B(Wd.ones(8n), Wd.ones(8n), Wd.ones(8n), Word.zero(8n))}), _) == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Wd.ones(8n), Wd.ones(8n), Wd.ones(8n), Word.zero(8n))),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Word.zero(8n))),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Wd.ones(8n), Wd.ones(8n), Word.zero(8n))) :
    {U32{Word.or(32n, _, Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, Word.and(8n, b1, Wd.ones(8n)), Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Word.zero(8n))), Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b1, Wd.ones(8n)), b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, Word.and(8n, b2, Wd.ones(8n)), Word.and(8n, b3, Word.zero(8n))), Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b2, Wd.ones(8n)), b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, b1, _, Word.and(8n, b3, Word.zero(8n))), Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b3, Word.zero(8n)), Word.zero(8n), Wd.and.zero(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, b1, b2, _), Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, b1, b2, Word.zero(8n)), Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), byte)),
    Cat4B(Word.or(8n, b0, Word.zero(8n)), Word.or(8n, b1, Word.zero(8n)), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte)),
    or.cat4b(b0, b1, b2, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), byte)) :
    {U32{_} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b0, Word.zero(8n)), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, Word.or(8n, b1, Word.zero(8n)), Word.or(8n, b2, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b1, Word.zero(8n)), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(b0, _, Word.or(8n, b2, Word.zero(8n)), Word.or(8n, Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, b2, Word.zero(8n)), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(b0, b1, _, Word.or(8n, Word.zero(8n), byte))} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  %Equal.sym(Word(8n), Word.or(8n, Word.zero(8n), byte), byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, b1, b2, _)} == U32{Cat4B(b0, b1, b2, byte)} : U32}
  {==}

def place.of.arith.step(+a: Nat, +p: Nat,
  res: Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, j =>
    K.P2({Nt.Place.of(p, 1n+a) == Nt.Place{b, j} : Nt.Place},
      K.P2({Nat.is_lt(j, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, 1n+a), p) == Nat.add(Q.times2(3n, b), j) : Nat}))>>) ->
  Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, j =>
    K.P2({Nt.Place.of(8n+p, a) == Nt.Place{b, j} : Nt.Place},
      K.P2({Nat.is_lt(j, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, a), 8n+p) == Nat.add(Q.times2(3n, b), j) : Nat}))>>:
  (+b, (+j, (ep, (hlt, eq)))) = res
  +e8 : {Nat.add(Q.times2(3n, 1n+a), p) == Nat.add(Q.times2(3n, a), 8n+p) : Nat} =
    (%Q.times2.out(2n, 1n+a) : {Nat.add(_, p) == Nat.add(Q.times2(3n, a), 8n+p) : Nat};
     %Q.times2.out(1n, 1n+a) : {Nat.add(Nat.double(_), p) == Nat.add(Q.times2(3n, a), 8n+p) : Nat};
     %Q.times2.out(0n, 1n+a) : {Nat.add(Nat.double(Nat.double(_)), p) == Nat.add(Q.times2(3n, a), 8n+p) : Nat};
     %Q.times2.out(2n, a) : {Nat.add(Nat.double(Nat.double(Nat.double(1n+a))), p) == Nat.add(_, 8n+p) : Nat};
     %Q.times2.out(1n, a) : {Nat.add(Nat.double(Nat.double(Nat.double(1n+a))), p) == Nat.add(Nat.double(_), 8n+p) : Nat};
     %Q.times2.out(0n, a) : {Nat.add(Nat.double(Nat.double(Nat.double(1n+a))), p) == Nat.add(Nat.double(Nat.double(_)), 8n+p) : Nat};
     Li.eq([Nat.double(Nat.double(Nat.double(a))), p], [], Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{8n}, Li.E.v{1n}}}, Unit{}, {==}, {==}))
  (b, (j, (ep, (hlt, Equal.trans(Nat, Nat.add(Q.times2(3n, a), 8n+p), Nat.add(Q.times2(3n, 1n+a), p), Nat.add(Q.times2(3n, b), j), Equal.sym(Nat, Nat.add(Q.times2(3n, 1n+a), p), Nat.add(Q.times2(3n, a), 8n+p), e8), eq)))))

# Place.of(x, a) arithmetic: 8*a + x == 8*b + j with j < 8
def place.of.arith(x: Nat, +a: Nat) ->
  Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, j =>
    K.P2({Nt.Place.of(x, a) == Nt.Place{b, j} : Nt.Place},
      K.P2({Nat.is_lt(j, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, a), x) == Nat.add(Q.times2(3n, b), j) : Nat}))>>:
  match x:
    case 8n++p:
      place.of.arith.step(a, p, place.of.arith(p, 1n+a))
    case 0n:
      (a, (0n, ({==}, ({==}, {==}))))
    case 1n:
      (a, (1n, ({==}, ({==}, {==}))))
    case 2n:
      (a, (2n, ({==}, ({==}, {==}))))
    case 3n:
      (a, (3n, ({==}, ({==}, {==}))))
    case 4n:
      (a, (4n, ({==}, ({==}, {==}))))
    case 5n:
      (a, (5n, ({==}, ({==}, {==}))))
    case 6n:
      (a, (6n, ({==}, ({==}, {==}))))
    case 7n:
      (a, (7n, ({==}, ({==}, {==}))))

def low8.add.u(+a0: Nat, +off: Nat) -> {U32.add(Cd.Low8(a0), U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, a0), off)) : U32}:
  +e1 : {Cd.Low8(a0) == Gr.U(Q.times2(3n, a0)) : U32} =
    Equal.trans(U32, Cd.Low8(a0), U32.from_nat(Q.times2(3n, a0)), Gr.U(Q.times2(3n, a0)), Q.u32.shl(3n, a0), N.u32.from(Q.times2(3n, a0)))
  %Equal.sym(U32, Cd.Low8(a0), Gr.U(Q.times2(3n, a0)), e1) : {U32.add(_, U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, a0), off)) : U32}
  %Equal.sym(U32, U32.from_nat(off), Gr.U(off), N.u32.from(off)) : {U32.add(Gr.U(Q.times2(3n, a0)), _) == Gr.U(Nat.add(Q.times2(3n, a0), off)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, a0), off)), U32.add(Gr.U(Q.times2(3n, a0)), Gr.U(off)), Gr.nat(Q.times2(3n, a0), off))

def times2_3.bits(+b: Nat) -> {N.from(32n, Q.times2(3n, b)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}:
  %Q.times2.out(2n, b) : {N.from(32n, _) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
  %Q.times2.out(1n, b) : {N.from(32n, Nat.double(_)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
  %Q.times2.out(0n, b) : {N.from(32n, Nat.double(Nat.double(_))) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
  Equal.trans(Word(32n), N.from(32n, Nat.double(Nat.double(Nat.double(b)))), WCon{False{}, N.from(31n, Nat.double(Nat.double(b)))}, WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}},
    Q.from.double(Nat.double(Nat.double(b)), 31n),
    Wd.con.eq(31n, False{}, N.from(31n, Nat.double(Nat.double(b))), WCon{False{}, WCon{False{}, N.from(29n, b)}},
      Equal.trans(Word(31n), N.from(31n, Nat.double(Nat.double(b))), WCon{False{}, N.from(30n, Nat.double(b))}, WCon{False{}, WCon{False{}, N.from(29n, b)}},
        Q.from.double(Nat.double(b), 30n),
        Wd.con.eq(30n, False{}, N.from(30n, Nat.double(b)), WCon{False{}, N.from(29n, b)}, Q.from.double(b, 29n)))))

def shl3.low5(+c0: Bool, +c1: Bool, +c2: Bool, t: Word(29n)) ->
  {U32.and(O.Left(U32{WCon{c0, WCon{c1, WCon{c2, t}}}}, 3n), 31) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, Word.zero(27n)}}}}}} : U32}:
  match t:
    case WCon{+t0, WCon{+t1, WCon{+t2, WCon{+t3, WCon{+t4, WCon{+t5, WCon{+t6, WCon{+t7, WCon{+t8, WCon{+t9, WCon{+t10, WCon{+t11, WCon{+t12, WCon{+t13, WCon{+t14, WCon{+t15, WCon{+t16, WCon{+t17, WCon{+t18, WCon{+t19, WCon{+t20, WCon{+t21, WCon{+t22, WCon{+t23, WCon{+t24, WCon{+t25, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +w27 : Word(27n) = WCon{c2, WCon{t0, WCon{t1, WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, WCon{t7, WCon{t8, WCon{t9, WCon{t10, WCon{t11, WCon{t12, WCon{t13, WCon{t14, WCon{t15, WCon{t16, WCon{t17, WCon{t18, WCon{t19, WCon{t20, WCon{t21, WCon{t22, WCon{t23, WCon{t24, WCon{t25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      %Equal.sym(Word(27n), Word.and(27n, w27, Word.zero(27n)), Word.zero(27n), Wd.and.zero(27n, w27)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(c0, True{}), WCon{Bool.and(c1, True{}), _}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, Word.zero(27n)}}}}}} : U32}
      %Equal.sym(Bool, Bool.and(c0, True{}), c0, K.and.t(c0)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(c1, True{}), Word.zero(27n)}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, Word.zero(27n)}}}}}} : U32}
      %Equal.sym(Bool, Bool.and(c1, True{}), c1, K.and.t(c1)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{_, Word.zero(27n)}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, Word.zero(27n)}}}}}} : U32}
      {==}

def shr2.low3.pick(c2: Bool, +b: Nat) -> {Gr.U(Q.bit(c2, b)) == Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b)) : U32}:
  match c2:
    case False{}:
      Equal.sym(U32, St.At(b), Gr.U(Nat.double(b)), St.at.u(b))
    case True{}:
      Equal.sym(U32, U32.add(St.At(b), 1), Gr.U(1n+Nat.double(b)), St.at.next.u(b))

def shr2.low3(+c0: Bool, +c1: Bool, +c2: Bool, +b: Nat, +hb: {N.fits(29n, b) == True{} : Bool}) ->
  {O.Right(U32{WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}}}, 2n) == Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b)) : U32}:
  +ew : {U32{WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}}} == Gr.U(Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))) : U32} =
    Equal.cong(Word(32n), U32, w => U32{w}, WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}}, N.from(32n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))),
      Equal.sym(Word(32n), N.from(32n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}},
        Equal.trans(Word(32n), N.from(32n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), WCon{c0, N.from(31n, Q.bit(c1, Q.bit(c2, b)))}, WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}},
          Q.from.bit(c0, Q.bit(c1, Q.bit(c2, b)), 31n),
          Wd.con.eq(31n, c0, N.from(31n, Q.bit(c1, Q.bit(c2, b))), WCon{c1, WCon{c2, N.from(29n, b)}},
            Equal.trans(Word(31n), N.from(31n, Q.bit(c1, Q.bit(c2, b))), WCon{c1, N.from(30n, Q.bit(c2, b))}, WCon{c1, WCon{c2, N.from(29n, b)}},
              Q.from.bit(c1, Q.bit(c2, b), 30n),
              Wd.con.eq(30n, c1, N.from(30n, Q.bit(c2, b)), WCon{c2, N.from(29n, b)}, Q.from.bit(c2, b, 29n)))))))
  +hf = Q.fits.bit(c0, Q.bit(c1, Q.bit(c2, b)), 31n, Q.fits.bit(c1, Q.bit(c2, b), 30n, Q.fits.bit(c2, b, 29n, hb)))
  +eh : {Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))) == Q.bit(c2, b) : Nat} =
    Equal.trans(Nat, Q.half(Q.half(Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))), Q.half(Q.bit(c1, Q.bit(c2, b))), Q.bit(c2, b),
      Equal.cong(Nat, Nat, k => Q.half(k), Q.half(Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), Q.bit(c1, Q.bit(c2, b)), Q.bit.half(c0, Q.bit(c1, Q.bit(c2, b)))),
      Q.bit.half(c1, Q.bit(c2, b)))
  %Equal.sym(U32, U32{WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}}}, Gr.U(Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), ew) :
    {O.Right(_, 2n) == Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b)) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), 2n), Gr.U(Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))), Nu.right(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b))), hf)) :
    {_ == Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b)) : U32}
  %Equal.sym(Nat, Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), Q.bit(c2, b), eh) :
    {Gr.U(_) == Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b)) : U32}
  shr2.low3.pick(c2, b)

def AddIncN(+b: Nat, k: Nat) -> Word(32n):
  match k:
    case 0n: WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}
    case 1n: WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}
    case 2n: WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}
    case 3n: WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}
    case 4n: WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}
    case 5n: WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}
    case 6n: WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}
    case 7n: WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}
    case _: N.from(32n, Nat.add(Q.times2(3n, b), k))

def add.inc.n(+b: Nat, k: Nat) -> {N.from(32n, Nat.add(Q.times2(3n, b), k)) == AddIncN(b, k) : Word(32n)}:
  match k:
    case 0n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 0n), Q.times2(3n, b), K.add.zero(Q.times2(3n, b))) : {N.from(32n, _) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      times2_3.bits(b)
    case 1n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 1n), 1n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 1n)) : {N.from(32n, _) == WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, w), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 2n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 2n), 2n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 2n)) : {N.from(32n, _) == WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, w)), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 3n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 3n), 3n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 3n)) : {N.from(32n, _) == WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, Word.inc(32n, w))), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 4n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 4n), 4n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 4n)) : {N.from(32n, _) == WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, w)))), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 5n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 5n), 5n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 5n)) : {N.from(32n, _) == WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, w))))), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 6n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 6n), 6n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 6n)) : {N.from(32n, _) == WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, w)))))), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 7n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 7n), 7n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 7n)) : {N.from(32n, _) == WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}} : Word(32n)}
      Equal.cong(Word(32n), Word(32n), w => Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, w))))))), N.from(32n, Q.times2(3n, b)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, times2_3.bits(b))
    case 8n+_:
      {==}

# Single 32-bit write to buffer 1 at slot b (either lo at At(b) or hi at At(b)+1) updates Inv
def holds.write.other(+m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +b: U32, +j: U32, +lo: U32, +hi: U32,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  g1: {W.Apart(b0, j0, b, j) == True{} : Bool}, g2: {W.Apart(b0, j0, b, U32.add(j, 1)) == True{} : Bool},
  h: W.Holds(m, b, j, lo, hi)) -> W.Holds(m2, b, j, lo, hi):
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, W.other(m, b0, j0, v0, m2, b, j, w, g1), x),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(j, 1)), Me.Read(m, b, U32.add(j, 1)), Some{hi}, W.other(m, b0, j0, v0, m2, b, U32.add(j, 1), w, g2), y))

def words.write.buf(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +b: U32, +i: Nat,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(b, b0) == False{} : Bool}, h: St.Words(ws, n, m, b, i)) ->
  St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, hh}}}, more}:
      ((lo, (hi, (r, holds.write.other(m, b0, j0, v0, m2, b, St.At(i), lo, hi, w, St.apart.buf(b0, j0, b, St.At(i), hne), St.apart.buf(b0, j0, b, U32.add(St.At(i), 1), hne), hh)))),
       words.write.buf(rest, m, b0, j0, v0, m2, n, b, 1n+i, w, hne, more))

def calm.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +two: U32,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: {U32.is_eq(0, b0) == False{} : Bool}, +hb3: {U32.is_eq(3, b0) == False{} : Bool},
  h: Aw.Calm(m, two)) -> Aw.Calm(m2, two):
  (bg, (r0, (r1, r4))) = h
  (Lo.big.move(m, m2, bg, W.size(m, b0, j0, v0, m2, 0, w)),
   (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, W.other(m, b0, j0, v0, m2, 0, 0, w, St.apart.buf(b0, j0, 0, 0, hb0)), r0),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, W.other(m, b0, j0, v0, m2, 0, 1, w, St.apart.buf(b0, j0, 0, 1, hb0)), r1),
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two}, W.other(m, b0, j0, v0, m2, 3, 4, w, St.apart.buf(b0, j0, 3, 4, hb3)), r4))))

def counts.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: St.Counts(m, b, i, pg)) ->
  St.Counts(m2, b, i, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(m, b0, j0, v0, m2, b, w), sz),
    (holds.write.other(m, b0, j0, v0, m2, 0, St.At(i), U32.from_nat(pg), 0, w, St.apart.buf(b0, j0, 0, St.At(i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(i), 1), hb0), hp),
     holds.write.other(m, b0, j0, v0, m2, 0, St.At(1n+i), U32.from_nat(q), 0, w, St.apart.buf(b0, j0, 0, St.At(1n+i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(1n+i), 1), hb0), hq))))))

def calls.write.buf(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: {U32.is_eq(0, b0) == False{} : Bool}, h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = List.length(&2, Fr.Saved, rest)
      ((hwle,
        (holds.write.other(m, b0, j0, v0, m2, 0, St.At(Nat.add(32n, d)), pc, U32.from_nat(Fr.Fp(d, top, bank)), w,
          St.apart.buf(b0, j0, 0, St.At(Nat.add(32n, d)), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(Nat.add(32n, d)), 1), hb0), hh),
         words.write.buf(ws, m, b0, j0, v0, m2, n, 0, Fr.Fp(d, top, bank), w, hb0, hw))),
       calls.write.buf(rest, n, top, m, b0, j0, v0, m2, w, hb0, more))

def apart.write.slot(is_hi: Bool, +b: U32, +k: Nat, +i: Nat, +hk: {N.fits(31n, k) == True{} : Bool}, +hi: {N.fits(31n, i) == True{} : Bool}, +hne: {Nat.is_eq(i, k) == False{} : Bool}) ->
  K.P2({W.Apart(b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), b, St.At(i)) == True{} : Bool},
       {W.Apart(b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), b, U32.add(St.At(i), 1)) == True{} : Bool}):
  match is_hi:
    case False{}:
      (St.apart.at.ll(b, k, i, hk, hi, hne), St.apart.at.lh(b, k, i, hk, hi))
    case True{}:
      (St.apart.at.hl(b, k, i, hk, hi), St.apart.at.hh(b, k, i, hk, hi, hne))

def word.write.at.of(+is_hi: Bool, +m: Mm.Buffers, +b: U32, +k: Nat, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +v: Nt.Wd, +i: Nat,
  +w: {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  h: St.Has(n, v, m, b, i),
  ap: K.P2({W.Apart(b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), b, St.At(i)) == True{} : Bool},
           {W.Apart(b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), b, U32.add(St.At(i), 1)) == True{} : Bool})) ->
  St.Has(n, v, m2, b, i):
  (+lo, (+hi0, (r, hh))) = h
  (g1, g2) = ap
  (lo, (hi0, (r, holds.write.other(m, b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), v0, m2, b, St.At(i), lo, hi0, w, g1, g2, hh))))

def words.write.below(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +is_hi: Bool, +k: Nat, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +w: {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(k), 1), St.At(k)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hk: {N.fits(31n, k) == True{} : Bool}, +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), i)) == True{} : Bool},
  +hlt: Li.Le(1n+k, i), h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{x, more}:
      +hi = N.fits.le(31n, i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i),
        Li.le([i, List.length(&2, Nt.Wd, rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, k), Nat.is_eq(k, i), False{}, Q.neq.sym(i, k), K.lt.ne(k, i, K.le.lt(k, i, hlt)))
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      (word.write.at.of(is_hi, m, b, k, v0, m2, n, v, i, w, x, apart.write.slot(is_hi, b, k, i, hk, hi, hne)),
       words.write.below(rest, m, b, is_hi, k, v0, m2, n, 1n+i, w, hk, hf2, K.le.succ(1n+k, i, hlt), more))

def words.write.set.go(ws: List<&2, Nt.Wd>, k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +is_hi: Bool, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w_new: Nt.Wd, +i: Nat,
  +wr: {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(Nat.add(k, i)), 1), St.At(Nat.add(k, i))), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +sz: {W.Size(m2, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +f31q: {N.fits(31n, Q.times2(13n, q)) == True{} : Bool},
  +hfk: {N.fits(31n, Nat.add(k, i)) == True{} : Bool},
  +hki: Li.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), i)) == True{} : Bool},
  hnew: St.Has(n, w_new, m2, b, Nat.add(k, i)),
  h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w_new), n, m2, b, i):
  match ws k h:
    case Nil{} 0n _:
      (hnew, Unit{})
    case Nil{} 1n++j _:
      +hi_lt = Li.le([i, j, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hki, Unit{}), {==})
      +ek = K.add.succ(j, i)
      (Rf.raw.nil.in(n, m2, b, i, Rf.buf.in.slot(m2, b, q, i, sz, fq, hi_lt)),
       words.write.set.go(Nil{}, j, m, b, q, is_hi, v0, m2, n, w_new, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : St.Has(n, w_new, m2, b, _); hnew), Unit{}))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      (hnew, words.write.below(rest, m, b, is_hi, i, v0, m2, n, 1n+i, wr, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      +hi = N.fits.le(31n, i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})))
      +ek = K.add.succ(j, i)
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      (word.write.at.of(is_hi, m, b, 1n+Nat.add(j, i), v0, m2, n, v, i, wr, x, apart.write.slot(is_hi, b, 1n+Nat.add(j, i), i, hfk, hi, hne)),
       words.write.set.go(rest, j, m, b, q, is_hi, v0, m2, n, w_new, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         hf2,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : St.Has(n, w_new, m2, b, _); hnew), more))

def inv.write.mem.any(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +b: Nat, +is_hi: Bool, +v0: U32, +w_new: Nt.Wd,
  +wr: {Me.Write(m, 1, Bool.pick(U32, is_hi, U32.add(St.At(b), 1), St.At(b)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hnew: St.Has(n, w_new, m2, 1, b),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  +j0 = Bool.pick(U32, is_hi, U32.add(St.At(b), 1), St.At(b))
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +f31q = {N.fits.more(29n, 2n, Q.times2(13n, q), Fr.fits.times2(13n, 16n, q, fq)) : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool}}
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hfk = N.fits.le(31n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle_q, Unit{}), {==}), f31q)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(m, 1, j0, v0, m2, 1, wr), hsz)
  +wr0 : {Me.Write(m, 1, Bool.pick(U32, is_hi, U32.add(St.At(Nat.add(b, 0n)), 1), St.At(Nat.add(b, 0n))), v0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {Me.Write(m, 1, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr)
  +hfk0 : {N.fits(31n, Nat.add(b, 0n)) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {N.fits(31n, _) == True{} : Bool}; hfk)
  +hle_q0 : Li.Le(1n+Nat.add(b, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hws0 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), 0n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, ws), 0n), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : {N.fits(31n, _) == True{} : Bool}; hws)
  +hnew0 : St.Has(n, w_new, m2, 1, Nat.add(b, 0n)) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : St.Has(n, w_new, m2, 1, _); hnew)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, b, w_new), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, b, w_new), Nt.Flat.at()), Nt.Mem.get(ws, Nt.Flat.at()), mem.get.set.ne1(ws, b, w_new, hne1)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       +fws => fa => words.write.buf(fws, m, 1, j0, v0, m2, n, 2, 0n, wr, {==}, fa),
       +fpg => fc => counts.write.buf(m, 1, j0, v0, m2, 2, 18n, fpg, wr, {==}, fc)))
  (calm.write.buf(m, 1, j0, v0, m2, two, wr, {==}, {==}, hcalm),
   (Fr.room.move(m, m2, top, W.size(m, 1, j0, v0, m2, 0, wr), hroom),
    ((words.write.buf(gs, m, 1, j0, v0, m2, n, 0, 8n, wr, {==}, hgs),
      (words.write.set.go(ws, b, m, 1, q, is_hi, v0, m2, n, w_new, 0n, wr0, hsz2, fq, f31q, hfk0, hle_q0, hws0, hnew0, hmem),
       (counts.write.buf(m, 1, j0, v0, m2, 1, 16n, pg, wr, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (words.write.buf(vs, m, 1, j0, v0, m2, n, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), wr, {==}, hvs),
      calls.write.buf(cs, n, top, m, 1, j0, v0, m2, wr, {==}, hcalls)))))

# Reading slot b of ws (either in-list via St.word.get, or out-of-list as Wd.raw{Nil})
def mem.get.has.case(g: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +b: Nat, +n: Re.Nums, +m: Mm.Buffers, +q: Nat,
  eg: {List.get(&2, Nt.Wd, ws, b) == g : Maybe<&2, Nt.Wd>},
  +sz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, q)),
  hmem: St.Words(ws, n, m, 1, 0n)) -> St.Has(n, Maybe.default(&2, Nt.Wd, g, Nt.Wd.raw{Nil{}}), m, 1, b):
  match g eg:
    case Some{+w} e1:
      %K.add.zero(b) : St.Has(n, Maybe.default(&2, Nt.Wd, Some{w}, Nt.Wd.raw{Nil{}}), m, 1, _)
      St.word.get(ws, b, n, m, 1, 0n, w, hmem, e1)
    case None{} _:
      Rf.raw.nil.in(n, m, 1, b, Rf.buf.in.slot(m, 1, q, b, sz, fq, hb))

def mem.get.has(+ws: List<&2, Nt.Wd>, +b: Nat, +n: Re.Nums, +m: Mm.Buffers, +q: Nat,
  +sz: {W.Size(m, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, q)),
  hmem: St.Words(ws, n, m, 1, 0n)) -> St.Has(n, Nt.Mem.get(ws, b), m, 1, b):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, b), List.get(&2, Nt.Wd, ws, b), Rf.wds.get.eq(ws, b)) :
    St.Has(n, Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}), m, 1, b)
  mem.get.has.case(List.get(&2, Nt.Wd, ws, b), ws, b, n, m, q, {==}, sz, fq, hb, hmem)

# Raw.put preservation for j in 0..7
def four.two.cat4b(+lw: Word(32n), +hw: Word(32n)) ->
  {Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})) ==
   Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}} : Re.Bs()}:
  +a0 = B0(lw)
  +a1 = B1(lw)
  +a2 = B2(lw)
  +a3 = B3(lw)
  +c0 = B0(hw)
  +c1 = B1(hw)
  +c2 = B2(hw)
  +c3 = B3(hw)
  +elw = cat4b.eta(lw)
  +ehw = cat4b.eta(hw)
  Equal.trans(Re.Bs(), Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})),
    Re.Four(U32{Cat4B(a0, a1, a2, a3)}, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})),
    Con{a0, Con{a1, Con{a2, Con{a3, Con{c0, Con{c1, Con{c2, Con{c3, Nil{}}}}}}}}},
    (%elw : {Re.Four(U32{_}, Re.Four(U32{hw}, Nil{})) == Re.Four(U32{Cat4B(a0, a1, a2, a3)}, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})) : Re.Bs()};
     %ehw : {Re.Four(U32{Cat4B(a0, a1, a2, a3)}, Re.Four(U32{_}, Nil{})) == Re.Four(U32{Cat4B(a0, a1, a2, a3)}, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})) : Re.Bs()}; {==}),
    Equal.trans(Re.Bs(), Re.Four(U32{Cat4B(a0, a1, a2, a3)}, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})),
      Con{a0, Con{a1, Con{a2, Con{a3, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})}}}},
      Con{a0, Con{a1, Con{a2, Con{a3, Con{c0, Con{c1, Con{c2, Con{c3, Nil{}}}}}}}}},
      four.cat4b(a0, a1, a2, a3, Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})),
      Equal.cong(Re.Bs(), Re.Bs(), t => Con{a0, Con{a1, Con{a2, Con{a3, t}}}},
        Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{}), Con{c0, Con{c1, Con{c2, Con{c3, Nil{}}}}}, four.cat4b(c0, c1, c2, c3, Nil{}))))

def starts.cons.l(+x: Word(8n), +xs: Re.Bs(), +y: Word(8n), +ys: Re.Bs(), h: Re.Starts(Con{x, xs}, Con{y, ys})) -> {x == y : Word(8n)}:
  (e, _) = h
  e

def starts.cons.r(+x: Word(8n), +xs: Re.Bs(), +y: Word(8n), +ys: Re.Bs(), h: Re.Starts(Con{x, xs}, Con{y, ys})) -> Re.Starts(xs, ys):
  (_, r) = h
  r

def raw.put.only_raw(+p: Nat, old: Nt.Wd, +byte: Word(8n), +w_new: Nt.Wd, +lo: U32, +hi: U32, +n: Re.Nums,
  hp: {Nt.Raw.put(1n+p, old, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, hr: Re.Is(n, old, lo, hi)) ->
  Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>:
  match old hp hr:
    case Nt.Wd.raw{+bs} h1 hr1:
      (bs, (h1, hr1))
    case Nt.Wd.ctor{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.odd{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.lab{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.rfl{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.opq{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.nil{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.nat{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.word{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.u32{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.fun{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.exp{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.ptr{_, _, _, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.none{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.hdr{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.fwd{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.adr{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.num{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.arr{_, _, _, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.flat{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)
    case Nt.Wd.slot{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>, w_new, h1)

def raw.put.b1(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw}):
  match bs hp hs:
    case Con{+x0, Nil{}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0], _); hs0)
      +sx0 = starts.cons.l(x0, Nil{}, B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, byte], Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), Re.Four(U32{hw}, Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{Cat4B(B0(lw), byte, B2(lw), B3(lw))}, put.b1(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, byte], Re.Four(_, Re.Four(U32{hw}, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), byte, B2(lw), B3(lw))}, Re.Four(U32{hw}, Nil{})), Con{B0(lw), Con{byte, Con{B2(lw), Con{B3(lw), Re.Four(U32{hw}, Nil{})}}}}, four.cat4b(B0(lw), byte, B2(lw), B3(lw), Re.Four(U32{hw}, Nil{}))) :
        Re.Starts([x0, byte], _)
      (sx0, ({==}, Unit{}))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw}), w_new, hp2)
    case Con{_, Con{_, _}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw}), w_new, hp2)

def raw.put.b2(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 2n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw}):
  match bs hp hs:
    case Con{+x0, Con{+x1, Nil{}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1], _); hs0)
      +sx0 = starts.cons.l(x0, [x1], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, Nil{}, B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, x1, byte], Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), Re.Four(U32{hw}, Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{Cat4B(B0(lw), B1(lw), byte, B3(lw))}, put.b2(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, x1, byte], Re.Four(_, Re.Four(U32{hw}, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), byte, B3(lw))}, Re.Four(U32{hw}, Nil{})), Con{B0(lw), Con{B1(lw), Con{byte, Con{B3(lw), Re.Four(U32{hw}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), byte, B3(lw), Re.Four(U32{hw}, Nil{}))) :
        Re.Starts([x0, x1, byte], _)
      (sx0, (sx1, ({==}, Unit{})))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw}), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw}), w_new, hp2)
    case Con{_, Con{_, Con{_, _}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw}), w_new, hp2)

def raw.put.b3(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 3n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}):
  match bs hp hs:
    case Con{+x0, Con{+x1, Con{+x2, Nil{}}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, Nil{}, B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, byte], Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), Re.Four(U32{hw}, Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{Cat4B(B0(lw), B1(lw), B2(lw), byte)}, put.b3(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, x1, x2, byte], Re.Four(_, Re.Four(U32{hw}, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), byte)}, Re.Four(U32{hw}, Nil{})), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{byte, Re.Four(U32{hw}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), byte, Re.Four(U32{hw}, Nil{}))) :
        Re.Starts([x0, x1, x2, byte], _)
      (sx0, (sx1, (sx2, ({==}, Unit{}))))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}), w_new, hp2)
    case Con{_, Con{_, Nil{}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, _}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}), w_new, hp2)

def raw.put.b4(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 4n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)):
  match bs hp hs:
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Nil{}}}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, x3, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2, x3], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2, x3], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2, x3], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2, x3], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2, x3], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2, x3], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, [x3], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +hs4 = starts.cons.r(x2, [x3], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +sx3 = starts.cons.l(x3, Nil{}, B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(hw), B1(hw), B2(hw), B3(hw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, put.b0(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, Nil{})), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), Re.Four(U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, Nil{}))) :
        Re.Starts([x0, x1, x2, x3, byte], _)
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, Nil{}), Con{byte, Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, four.cat4b(byte, B1(hw), B2(hw), B3(hw), Nil{})) :
        Re.Starts([x0, x1, x2, x3, byte], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), _}}}})
      (sx0, (sx1, (sx2, (sx3, ({==}, Unit{})))))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), w_new, hp2)
    case Con{_, Con{_, Nil{}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Nil{}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), w_new, hp2)

def raw.put.b5(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 5n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)):
  match bs hp hs:
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Nil{}}}}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, x3, x4, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2, x3, x4], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2, x3, x4], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2, x3, x4], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2, x3, x4], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2, x3, x4], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2, x3, x4], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, [x3, x4], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +hs4 = starts.cons.r(x2, [x3, x4], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +sx3 = starts.cons.l(x3, [x4], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +hs5 = starts.cons.r(x3, [x4], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +sx4 = starts.cons.l(x4, Nil{}, B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}, hs5)
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(hw), B1(hw), B2(hw), B3(hw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, put.b1(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, Nil{})), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), Re.Four(U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, Nil{}))) :
        Re.Starts([x0, x1, x2, x3, x4, byte], _)
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, Nil{}), Con{B0(hw), Con{byte, Con{B2(hw), Con{B3(hw), Nil{}}}}}, four.cat4b(B0(hw), byte, B2(hw), B3(hw), Nil{})) :
        Re.Starts([x0, x1, x2, x3, x4, byte], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), _}}}})
      (sx0, (sx1, (sx2, (sx3, (sx4, ({==}, Unit{}))))))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)
    case Con{_, Con{_, Nil{}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Nil{}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), w_new, hp2)

def raw.put.b6(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 6n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)):
  match bs hp hs:
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Nil{}}}}}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, x3, x4, x5, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2, x3, x4, x5], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2, x3, x4, x5], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2, x3, x4, x5], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2, x3, x4, x5], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2, x3, x4, x5], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2, x3, x4, x5], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, [x3, x4, x5], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +hs4 = starts.cons.r(x2, [x3, x4, x5], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +sx3 = starts.cons.l(x3, [x4, x5], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +hs5 = starts.cons.r(x3, [x4, x5], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +sx4 = starts.cons.l(x4, [x5], B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}, hs5)
      +hs6 = starts.cons.r(x4, [x5], B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}, hs5)
      +sx5 = starts.cons.l(x5, Nil{}, B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}, hs6)
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(hw), B1(hw), B2(hw), B3(hw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, put.b2(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, Nil{})), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), Re.Four(U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, Nil{}))) :
        Re.Starts([x0, x1, x2, x3, x4, x5, byte], _)
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, Nil{}), Con{B0(hw), Con{B1(hw), Con{byte, Con{B3(hw), Nil{}}}}}, four.cat4b(B0(hw), B1(hw), byte, B3(hw), Nil{})) :
        Re.Starts([x0, x1, x2, x3, x4, x5, byte], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), _}}}})
      (sx0, (sx1, (sx2, (sx3, (sx4, (sx5, ({==}, Unit{})))))))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Con{_, Nil{}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Nil{}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), w_new, hp2)

def raw.put.b7(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 7n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)):
  match bs hp hs:
    case Con{+x0, Con{+x1, Con{+x2, Con{+x3, Con{+x4, Con{+x5, Con{+x6, Nil{}}}}}}}} hp2 hs0:
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, x3, x4, x5, x6, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2, x3, x4, x5, x6], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2, x3, x4, x5, x6], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2, x3, x4, x5, x6], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2, x3, x4, x5, x6], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2, x3, x4, x5, x6], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2, x3, x4, x5, x6], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, [x3, x4, x5, x6], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +hs4 = starts.cons.r(x2, [x3, x4, x5, x6], B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      +sx3 = starts.cons.l(x3, [x4, x5, x6], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +hs5 = starts.cons.r(x3, [x4, x5, x6], B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, hs4)
      +sx4 = starts.cons.l(x4, [x5, x6], B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}, hs5)
      +hs6 = starts.cons.r(x4, [x5, x6], B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}, hs5)
      +sx5 = starts.cons.l(x5, [x6], B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}, hs6)
      +hs7 = starts.cons.r(x5, [x6], B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}, hs6)
      +sx6 = starts.cons.l(x6, Nil{}, B2(hw), Con{B3(hw), Nil{}}, hs7)
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(hw), B1(hw), B2(hw), B3(hw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, put.b3(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, Re.Four(U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, Nil{})), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, Nil{})}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), Re.Four(U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, Nil{}))) :
        Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], _)
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, Nil{}), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{byte, Nil{}}}}}, four.cat4b(B0(hw), B1(hw), B2(hw), byte, Nil{})) :
        Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), _}}}})
      (sx0, (sx1, (sx2, (sx3, (sx4, (sx5, (sx6, ({==}, Unit{}))))))))
    case Nil{} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Nil{}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Nil{}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Nil{}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Nil{}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}}} hp2 _:
      K.none.some(Nt.Wd, Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), w_new, hp2)

def raw.put.call(-R: Type, +p: Nat, +byte: Word(8n), +w_new: Nt.Wd, +lo: U32, +hi: U32,
  res: Sigma<&2, &2, Re.Bs(), bs => K.P2({Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))))>,
  f: @bs: Re.Bs() -> {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>} -> Re.Starts(bs, Re.Four(lo, Re.Four(hi, Nil{}))) -> R) -> R:
  (bs, (hp, hs)) = res
  f(bs)(hp)(hs)

def raw.put.eq(j: Nat, +old: Nt.Wd, +byte: Word(8n), +w_new: Nt.Wd, lo: U32, hi: U32, +n: Re.Nums,
  hput: {Nt.Raw.put(j, old, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  hr: Re.Is(n, old, lo, hi)) ->
  Re.Is(n, w_new,
    Bool.pick(U32, Nat.is_lt(j, 4n), PutByte(lo, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(j, 8n)), lo),
    Bool.pick(U32, Nat.is_lt(j, 4n), hi, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(Nat.sub(j, 4n), 8n)))):
  match j lo hi hput hj hr:
    case 0n U32{+lw} U32{+hw} hp0 _ _:
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[byte]}, w_new, hp0) : Re.Is(n, _, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([byte], Re.Four(PutByte(U32{_}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), Re.Four(U32{hw}, Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B(B0(lw), B1(lw), B2(lw), B3(lw))}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n), U32{Cat4B(byte, B1(lw), B2(lw), B3(lw))}, put.b0(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([byte], Re.Four(_, Re.Four(U32{hw}, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(byte, B1(lw), B2(lw), B3(lw))}, Re.Four(U32{hw}, Nil{})), Con{byte, Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(U32{hw}, Nil{})}}}}, four.cat4b(byte, B1(lw), B2(lw), B3(lw), Re.Four(U32{hw}, Nil{}))) :
        Re.Starts([byte], _)
      ({==}, Unit{})
    case 1n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw}), 0n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(0n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b1(bs, byte, w_new, lw, hw, n, h, s))
    case 2n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{hw}), 1n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(1n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b2(bs, byte, w_new, lw, hw, n, h, s))
    case 3n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{hw}), 2n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(2n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b3(bs, byte, w_new, lw, hw, n, h, s))
    case 4n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), 3n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(3n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b4(bs, byte, w_new, lw, hw, n, h, s))
    case 5n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), 4n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(4n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b5(bs, byte, w_new, lw, hw, n, h, s))
    case 6n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), 5n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(5n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b6(bs, byte, w_new, lw, hw, n, h, s))
    case 7n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), 6n, byte, w_new, U32{lw}, U32{hw},
        raw.put.only_raw(6n, old, byte, w_new, U32{lw}, U32{hw}, n, hp1, hr1), bs => h => s => raw.put.b7(bs, byte, w_new, lw, hw, n, h, s))
    case 8n++p U32{+lw} U32{+hw} _ hf _:
      K.ff(Re.Is(n, w_new, U32{lw}, PutByte(U32{hw}, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(Nat.sub(8n+p, 4n), 8n))), lt.zero.false(p, hf))

def put.addr.decode(+b: Nat, j: Nat, +hb: {N.fits(29n, b) == True{} : Bool}, hj: {Nat.is_lt(j, 8n) == True{} : Bool}) ->
  K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), j)), 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32},
       {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), j)), 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat}):
  match j hj:
    case 0n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 0n)), WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, add.inc.n(b, 0n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 0n)), U32{WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(False{}, False{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 0n)), U32{WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 0n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, False{}, False{}, N.from(29n, b))) :
        {U32.to_nat(_) == 0n : Nat}; {==})
    case 1n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 1n)), WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}, add.inc.n(b, 1n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 1n)), U32{WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(True{}, False{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 1n)), U32{WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 8n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, False{}, False{}, N.from(29n, b))) :
        {U32.to_nat(_) == 8n : Nat}; {==})
    case 2n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 2n)), WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}, add.inc.n(b, 2n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 2n)), U32{WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(False{}, True{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 2n)), U32{WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 16n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, True{}, False{}, N.from(29n, b))) :
        {U32.to_nat(_) == 16n : Nat}; {==})
    case 3n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 3n)), WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}, add.inc.n(b, 3n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 3n)), U32{WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(True{}, True{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 3n)), U32{WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 24n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, True{}, False{}, N.from(29n, b))) :
        {U32.to_nat(_) == 24n : Nat}; {==})
    case 4n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 4n)), WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}, add.inc.n(b, 4n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 4n)), U32{WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(False{}, False{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 4n)), U32{WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 0n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, False{}, True{}, N.from(29n, b))) :
        {U32.to_nat(_) == 0n : Nat}; {==})
    case 5n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 5n)), WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}, add.inc.n(b, 5n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 5n)), U32{WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(True{}, False{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 5n)), U32{WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 8n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, False{}, True{}, N.from(29n, b))) :
        {U32.to_nat(_) == 8n : Nat}; {==})
    case 6n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 6n)), WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}, add.inc.n(b, 6n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 6n)), U32{WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(False{}, True{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 6n)), U32{WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 16n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, True{}, True{}, N.from(29n, b))) :
        {U32.to_nat(_) == 16n : Nat}; {==})
    case 7n _:
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, b), 7n)), WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}, add.inc.n(b, 7n))
      (%Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 7n)), U32{WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(True{}, True{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), 7n)), U32{WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 24n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{True{}, WCon{True{}, N.from(29n, b)}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, True{}, True{}, N.from(29n, b))) :
        {U32.to_nat(_) == 24n : Nat}; {==})
    case 8n++p hf:
      K.ff(K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), 8n+p)), 2n) == U32.add(St.At(b), 1) : U32},
                {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), 8n+p)), 3n)) == Nat.mul(Nat.sub(8n+p, 4n), 8n) : Nat}), lt.zero.false(p, hf))

def put.byte.half.lo(+n: Re.Nums, +m1: Mm.Buffers, +b: Nat, +lo: U32, +hi: U32, +sh: Nat, +y1: U32, +w_new: Nt.Wd,
  +f31b: {N.fits(31n, b) == True{} : Bool},
  rlo: F.At(m1, 1, St.At(b), lo), rhi: F.At(m1, 1, U32.add(St.At(b), 1), hi),
  rn: Re.Is(n, w_new, PutByte(lo, y1, sh), hi),
  can: W.Can(m1, 1, St.At(b), PutByte(lo, y1, sh))) ->
  Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, St.At(b), lo),
      K.P2({Me.Write(m1, 1, St.At(b), PutByte(lo, y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>:
  (+m2, +hw) = can
  +v0 = PutByte(lo, y1, sh)
  +hhi2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(St.At(b), 1)), Me.Read(m1, 1, U32.add(St.At(b), 1)), Some{hi},
    W.other(m1, 1, St.At(b), v0, m2, 1, U32.add(St.At(b), 1), hw, St.apart.at.lh(1, b, b, f31b, f31b)), rhi)
  (m2, (rlo, (hw, (v0, (hi, (rn, (W.there(m1, 1, St.At(b), v0, m2, hw), hhi2)))))))

def put.byte.half.hi(+n: Re.Nums, +m1: Mm.Buffers, +b: Nat, +lo: U32, +hi: U32, +sh: Nat, +y1: U32, +w_new: Nt.Wd,
  +f31b: {N.fits(31n, b) == True{} : Bool},
  rlo: F.At(m1, 1, St.At(b), lo), rhi: F.At(m1, 1, U32.add(St.At(b), 1), hi),
  rn: Re.Is(n, w_new, lo, PutByte(hi, y1, sh)),
  can: W.Can(m1, 1, U32.add(St.At(b), 1), PutByte(hi, y1, sh))) ->
  Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, U32.add(St.At(b), 1), hi),
      K.P2({Me.Write(m1, 1, U32.add(St.At(b), 1), PutByte(hi, y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>:
  (+m2, +hw) = can
  +v0 = PutByte(hi, y1, sh)
  +hlo2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, St.At(b)), Me.Read(m1, 1, St.At(b)), Some{lo},
    W.other(m1, 1, U32.add(St.At(b), 1), v0, m2, 1, St.At(b), hw, St.apart.at.hl(1, b, b, f31b, f31b)), rlo)
  (m2, (rhi, (hw, (lo, (v0, (rn, (hlo2, W.there(m1, 1, U32.add(St.At(b), 1), v0, m2, hw))))))))

def put.byte.half(is_lo: Bool, +n: Re.Nums, +m1: Mm.Buffers, +b: Nat, +lo: U32, +hi: U32, +sh: Nat, +y1: U32, +w_new: Nt.Wd,
  +f31b: {N.fits(31n, b) == True{} : Bool},
  in0: W.In(m1, 1, St.At(b)), in1: W.In(m1, 1, U32.add(St.At(b), 1)),
  rlo: F.At(m1, 1, St.At(b), lo), rhi: F.At(m1, 1, U32.add(St.At(b), 1), hi),
  rnew: Re.Is(n, w_new, Bool.pick(U32, is_lo, PutByte(lo, y1, sh), lo), Bool.pick(U32, is_lo, hi, PutByte(hi, y1, sh)))) ->
  Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Bool.pick(U32, is_lo, lo, hi)),
      K.P2({Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), PutByte(Bool.pick(U32, is_lo, lo, hi), y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>:
  match is_lo rnew:
    case True{} rn:
      put.byte.half.lo(n, m1, b, lo, hi, sh, y1, w_new, f31b, rlo, rhi, rn, W.can(m1, 1, St.At(b), PutByte(lo, y1, sh), in0))
    case False{} rn:
      put.byte.half.hi(n, m1, b, lo, hi, sh, y1, w_new, f31b, rlo, rhi, rn, W.can(m1, 1, U32.add(St.At(b), 1), PutByte(hi, y1, sh), in1))

def not.pick.u32(c: Bool, +a: U32, +b: U32) -> {Bool.pick(U32, c, a, b) == Bool.pick(U32, Bool.not(c), b, a) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def put.byte.body.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +is_lo: Bool, +sh: Nat, +e_ins: U32, +y1: U32, +x1: U32, +lo: U32, +hi0: U32, +w_new: Nt.Wd, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eidx: {O.Right(x1, 2n) == Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)) : U32},
  +esh: {Mw.Bits(O.Left(x1, 3n)) == sh : Nat},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, x1, xh, y1, yh),
  hstep: Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(F.At(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), Bool.pick(U32, is_lo, lo, hi0)),
      K.P2({Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)) == Some{m2} : Maybe<&2, Mm.Buffers>},
        St.Has(n, w_new, m2, 1, b)))>) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+m2, (rat, (+hw, hhas2))) = hstep
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +v0 = PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)
  +hw_hi : {Me.Write(m1, 1, Bool.pick(U32, Bool.not(is_lo), U32.add(St.At(b), 1), St.At(b)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%not.pick.u32(is_lo, St.At(b), U32.add(St.At(b), 1)) : {Me.Write(m1, 1, _, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw)
  +rat_ch : F.At(m1, 1, O.Right(x1, 2n), Bool.pick(U32, is_lo, lo, hi0)) =
    (%Equal.sym(U32, O.Right(x1, 2n), Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), eidx) : F.At(m1, 1, _, Bool.pick(U32, is_lo, lo, hi0)); rat)
  +hw_ch : {Me.Write(m1, 1, O.Right(x1, 2n), PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, Mw.Bits(O.Left(x1, 3n)))) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Right(x1, 2n), Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), eidx) : {Me.Write(m1, 1, _, PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, Mw.Bits(O.Left(x1, 3n)))) == Some{m2} : Maybe<&2, Mm.Buffers>};
     %Equal.sym(Nat, Mw.Bits(O.Left(x1, 3n)), sh, esh) : {Me.Write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, _)) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw)
  (m2,
    (Bl.same3.write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}),
     (same.mem.write(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}),
      ((inv.write.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, b, Bool.not(is_lo), v0, w_new, hw_hi, hb, hne1, hws, hhas2, hi1),
        r5.write.buf(m1, 1, Bool.pick(U32, is_lo, St.At(b), U32.add(St.At(b), 1)), v0, m2, hw, {==}, r5_1)),
       D.none(56, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, x1, xh, fp, m2,
         ins, Ch.put(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, Bool.pick(U32, is_lo, lo, hi0), m2, rat_ch, hw_ch), ({==}, {==}))))))

def pick.sh.elim(c: Bool, +a: Nat, +b: Nat, +lo: U32, +hi0: U32, +y1: U32, +n: Re.Nums, +w_new: Nt.Wd,
  r: Re.Is(n, w_new, Bool.pick(U32, c, PutByte(lo, y1, a), lo), Bool.pick(U32, c, hi0, PutByte(hi0, y1, b)))) ->
  Re.Is(n, w_new, Bool.pick(U32, c, PutByte(lo, y1, Bool.pick(Nat, c, a, b)), lo), Bool.pick(U32, c, hi0, PutByte(hi0, y1, Bool.pick(Nat, c, a, b)))):
  match c r:
    case True{} r0: r0
    case False{} r0: r0

def put.byte.body.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +f31b: {N.fits(31n, b) == True{} : Bool}, +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh),
  hhas: St.Has(n, Nt.Mem.get(ws, b), m1, 1, b),
  hin: K.P2(W.In(m1, 1, St.At(b)), W.In(m1, 1, U32.add(St.At(b), 1))),
  hdec: K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), j)), 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32},
             {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), j)), 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat})) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+lo, (+hi0, (rold, (rlo, rhi)))) = hhas
  (in0, in1) = hin
  (eidx, esh) = hdec
  +is_lo = Nat.is_lt(j, 4n)
  +sh = Bool.pick(Nat, is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n))
  +y1 : U32 = U32{Sd.Word.resize(8n, 32n, byte)}
  +x1 = Gr.U(Nat.add(Q.times2(3n, b), j))
  +rnew0 = raw.put.eq(j, Nt.Mem.get(ws, b), byte, w_new, lo, hi0, n, hput, hj, rold)
  +rnew = pick.sh.elim(is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n), lo, hi0, y1, n, w_new, rnew0)
  put.byte.body.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, is_lo, sh, e_ins, y1, x1, lo, hi0, w_new, xh, yh, m1, pc, acc, eidx, esh, hb, hne1, hws, hi1, r5_1, ins,
    put.byte.half(is_lo, n, m1, b, lo, hi0, sh, y1, w_new, f31b, in0, in1, rlo, rhi, rnew))

def put.byte.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh),
  hmem: St.Words(ws, n, m1, 1, 0n),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+q, (hle_pq, (hlt_q, (+hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Fr.fits.times2(13n, 16n, q, fq)
  +f29b = N.fits.le(29n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle_q, Unit{}), {==}), f29q)
  +f31b = {N.fits.more(29n, 2n, b, f29b) : {N.fits(31n, b) == True{} : Bool}}
  put.byte.body.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, f31b, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    mem.get.has(ws, b, n, m1, q, hsz, fq, hle_q, hmem),
    Rf.buf.in.slot(m1, 1, q, b, hsz, fq, hle_q),
    put.addr.decode(b, j, f29b, hj))

def put.byte.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hj: {Nat.is_lt(j, 8n) == True{} : Bool},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, Gr.U(Nat.add(Q.times2(3n, b), j)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2),
      S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2))))>:
  (+hi1, r5_1) = hi5
  put.byte.body.cnt(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1, r5_1, ins,
    inv.mem.words(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1),
    inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))

def Place.word(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{a, _}: a

def Place.byte(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{_, k}: k

def ins.put.byte.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh),
  harith: Sigma<&2, &2, Nat, b1 => Sigma<&2, &2, Nat, j1 =>
    K.P2({Nt.Place.of(off, a0) == Nt.Place{b1, j1} : Nt.Place},
      K.P2({Nat.is_lt(j1, 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), j1) : Nat}))>>) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  (+b1, (+j1, (ep1, (hj1, eq1)))) = harith
  +ep : {Nt.Place{b1, j1} == Nt.Place{b, j} : Nt.Place} = Equal.trans(Nt.Place, Nt.Place{b1, j1}, Nt.Place.of(off, a0), Nt.Place{b, j}, Equal.sym(Nt.Place, Nt.Place.of(off, a0), Nt.Place{b1, j1}, ep1), epl)
  +eb : {b1 == b : Nat} = Equal.cong(Nt.Place, Nat, p => Place.word(p), Nt.Place{b1, j1}, Nt.Place{b, j}, ep)
  +ej : {j1 == j : Nat} = Equal.cong(Nt.Place, Nat, p => Place.byte(p), Nt.Place{b1, j1}, Nt.Place{b, j}, ep)
  +hj : {Nat.is_lt(j, 8n) == True{} : Bool} = (%ej : {Nat.is_lt(_, 8n) == True{} : Bool}; hj1)
  +eq : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b), j) : Nat} =
    (%eb : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, _), j) : Nat};
     %ej : {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), _) : Nat}; eq1)
  +ex1 : {U32.add(Cd.Low8(a0), U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, b), j)) : U32} =
    Equal.trans(U32, U32.add(Cd.Low8(a0), U32.from_nat(off)), Gr.U(Nat.add(Q.times2(3n, a0), off)), Gr.U(Nat.add(Q.times2(3n, b), j)),
      low8.add.u(a0, off), Equal.cong(Nat, U32, k => Gr.U(k), Nat.add(Q.times2(3n, a0), off), Nat.add(Q.times2(3n, b), j), eq))
  +hb = mem.has.le(b, pg, hhas)
  wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      put.byte.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, b, j, byte, w_new, e_ins, xh, yh, m1, pc, acc, hj, hb, hne1, hws, hput, hi1,
        (%ex1 : S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, _, xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh); fins(m1)(ws1)(lw))))

# LAW: Ma.Op.put writes byte `byte` at Place{b, j} (with x1 = Low8(a0) + off == 8*b + j) in buffer 1, matching Nt.State.put
def ins.put.byte(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: {Nt.Mem.has(b, pg) == True{} : Bool}, +hne1: {Nat.is_eq(b, 1n) == False{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh)) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  ins.put.byte.of(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a0, off, b, j, byte, w_new, e_ins, xh, yh, c, m, pc, acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, epl, hhas, hne1, hws, hput, hi5, hat, fins, place.of.arith(off, a0))

# 4. Flat-array zero-tail invariant, Nt.Ins.flat_get (Ma.Op.flat_get), Nt.Ins.flat_set (Ma.Op.flat_set)
# -----------------------------------------------------------------------------------------------------

def BufWord(m: Mm.Buffers, b: U32, i: U32) -> Word(32n):
  Maybe.default(&2, Word(32n), Maybe.map(&2, Mm.Buffer, Word(32n), buf => Mm.Buffer.word(buf, i), Mm.Buffers.at(m, b)), Word.zero(32n))

def TreeZero(t: Tr.Tree<Word(32n)>, d: Nat, +acc: Nat, +stride: Nat, +bound: Nat) -> Data:
  match t d:
    case Tr.Tree.none{} _: Unit
    case Tr.Tree.leaf{x} 0n: Bool.pick(Data, Nat.is_le(bound, acc), {x == Word.zero(32n) : Word(32n)}, Unit)
    case Tr.Tree.leaf{_} 1n+_: Unit
    case Tr.Tree.node{_, _} 0n: Unit
    case Tr.Tree.node{lo, hi} 1n+p:
      K.P2(TreeZero(lo, p, acc, Nat.double(stride), bound),
           TreeZero(hi, p, Nat.add(acc, stride), Nat.double(stride), bound))

def BufTreeZero(mb: Maybe<&2, Mm.Buffer>, +bound: Nat) -> Data:
  match mb:
    case None{}: Unit
    case Some{Mm.Buffer{_, ws, _}}: TreeZero(ws, 32n, 0n, 1n, bound)

# Every 64-bit slot j >= k in buffer 2 has both 32-bit words equal to Word.zero(32n)
def FlatZero(+m: Mm.Buffers, +k: Nat) -> Data:
  BufTreeZero(Mm.Buffers.at(m, 2), Nat.double(k))

def double.eq.add(a: Nat) -> {Nat.double(a) == Nat.add(a, a) : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(p), Nat.add(p, p), double.eq.add(p))

def mul.one.r(a: Nat) -> {Nat.mul(a, 1n) == a : Nat}:
  match a:
    case 0n: {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.mul(p, 1n), p, mul.one.r(p))

def mul.double.r(v: Nat, +s: Nat) -> {Nat.mul(Nat.double(v), s) == Nat.mul(v, Nat.double(s)) : Nat}:
  match v:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.double(p), s), Nat.mul(p, Nat.double(s)), mul.double.r(p, s)) :
        {Nat.add(s, Nat.add(s, _)) == Nat.add(Nat.double(s), Nat.mul(p, Nat.double(s))) : Nat}
      %Equal.sym(Nat, Nat.double(s), Nat.add(s, s), double.eq.add(s)) :
        {Nat.add(s, Nat.add(s, Nat.mul(p, Nat.double(s)))) == Nat.add(_, Nat.mul(p, Nat.double(s))) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(s, s), Nat.mul(p, Nat.double(s))), Nat.add(s, Nat.add(s, Nat.mul(p, Nat.double(s)))),
        K.add.assoc(s, s, Nat.mul(p, Nat.double(s))))

def le.double(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.double(a), Nat.double(b)):
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+_ 0n h0: h0
    case 1n+p 1n+q h0: le.double(p, q, h0)

def le.gt.false(a: Nat, b: Nat, h: Li.Le(1n+a, b)) -> {Nat.is_le(b, a) == False{} : Bool}:
  match a b h:
    case 0n 0n h0: K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h0))
    case 0n 1n+_ _: {==}
    case 1n+_ 0n h0: K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, h0))
    case 1n+p 1n+q h0: le.gt.false(p, q, h0)

def pick.zero.weaken(c1: Bool, c2: Bool, +x: Word(32n), +b1: Nat, +b2: Nat, +acc: Nat,
  +hle: Li.Le(b1, b2),
  e1: {Nat.is_le(b1, acc) == c1 : Bool}, e2: {Nat.is_le(b2, acc) == c2 : Bool},
  h: Bool.pick(Data, c1, {x == Word.zero(32n) : Word(32n)}, Unit)) ->
  Bool.pick(Data, c2, {x == Word.zero(32n) : Word(32n)}, Unit):
  match c1 c2 h:
    case True{} True{} eq: eq
    case True{} False{} _: Unit{}
    case False{} False{} _: Unit{}
    case False{} True{} _:
      +hb1 = K.le.trans(b1, b2, acc, hle, e2)
      K.ft({x == Word.zero(32n) : Word(32n)},
        Equal.trans(Bool, True{}, Nat.is_le(b1, acc), False{}, Equal.sym(Bool, Nat.is_le(b1, acc), True{}, hb1), e1))

def tree.zero.weaken(t: Tr.Tree<Word(32n)>, d: Nat, +acc: Nat, +stride: Nat, +b1: Nat, +b2: Nat,
  +hle: Li.Le(b1, b2), h: TreeZero(t, d, acc, stride, b1)) -> TreeZero(t, d, acc, stride, b2):
  match t d h:
    case Tr.Tree.none{} _ _: Unit{}
    case Tr.Tree.leaf{+x} 0n h0:
      pick.zero.weaken(Nat.is_le(b1, acc), Nat.is_le(b2, acc), x, b1, b2, acc, hle, {==}, {==}, h0)
    case Tr.Tree.leaf{_} 1n+_ _: Unit{}
    case Tr.Tree.node{_, _} 0n _: Unit{}
    case Tr.Tree.node{lo, hi} 1n++p Tuple{hl, hh}:
      (tree.zero.weaken(lo, p, acc, Nat.double(stride), b1, b2, hle, hl),
       tree.zero.weaken(hi, p, Nat.add(acc, stride), Nat.double(stride), b1, b2, hle, hh))

def buf.tree.zero.weaken(mb: Maybe<&2, Mm.Buffer>, +b1: Nat, +b2: Nat, +hle: Li.Le(b1, b2), h: BufTreeZero(mb, b1)) ->
  BufTreeZero(mb, b2):
  match mb h:
    case None{} _: Unit{}
    case Some{Mm.Buffer{_, ws, _}} hz: tree.zero.weaken(ws, 32n, 0n, 1n, b1, b2, hle, hz)

def flat.zero.weaken(+m: Mm.Buffers, +k1: Nat, +k2: Nat, +hle: Li.Le(k1, k2), fz: FlatZero(m, k1)) -> FlatZero(m, k2):
  buf.tree.zero.weaken(Mm.Buffers.at(m, 2), Nat.double(k1), Nat.double(k2), le.double(k1, k2, hle), fz)

def tree.zero.get(d: Nat, k: Word(d), +acc: Nat, +stride: Nat, +bound: Nat, t: Tr.Tree<Word(32n)>,
  +hle: Li.Le(bound, Nat.add(acc, Nat.mul(Word.to_nat(d, k), stride))),
  h: TreeZero(t, d, acc, stride, bound)) ->
  {Maybe.default(&2, Word(32n), Tr.Tree.get.go(Word(32n), d, k, t), Word.zero(32n)) == Word.zero(32n) : Word(32n)}:
  match d k:
    case 0n WNil{}:
      match t h:
        case Tr.Tree.none{} _: {==}
        case Tr.Tree.node{_, _} _: {==}
        case Tr.Tree.leaf{+x} h0:
          +hb : {Nat.is_le(bound, acc) == True{} : Bool} = (%K.add.zero(acc) : Li.Le(bound, _); hle)
          (%hb : Bool.pick(Data, _, {x == Word.zero(32n) : Word(32n)}, Unit); h0)
    case 1n++p WCon{bit, +r}:
      match bit t h:
        case False{} Tr.Tree.node{lo, _} Tuple{hl, _}:
          +hle1 : Li.Le(bound, Nat.add(acc, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(bound, Nat.add(acc, _)); hle)
          tree.zero.get(p, r, acc, Nat.double(stride), bound, lo, hle1, hl)
        case True{} Tr.Tree.node{_, hi} Tuple{_, hh}:
          +hle1 : Li.Le(bound, Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride))))) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(bound, Nat.add(acc, Nat.add(stride, _))); hle)
          +hle2 : Li.Le(bound, Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) =
            (%Equal.sym(Nat, Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))),
               Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))),
               K.add.assoc(acc, stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) : Li.Le(bound, _); hle1)
          tree.zero.get(p, r, Nat.add(acc, stride), Nat.double(stride), bound, hi, hle2, hh)
        case False{} Tr.Tree.none{} _: {==}
        case True{} Tr.Tree.none{} _: {==}
        case False{} Tr.Tree.leaf{_} _: {==}
        case True{} Tr.Tree.leaf{_} _: {==}

def tree.zero.set(d: Nat, k: Word(d), +v: Word(32n), +acc: Nat, +stride: Nat, +b1: Nat, +b2: Nat, t: Tr.Tree<Word(32n)>,
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+Nat.add(acc, Nat.mul(Word.to_nat(d, k), stride)), b2),
  h: TreeZero(t, d, acc, stride, b1)) -> TreeZero(Tr.Tree.set.go(Word(32n), d, k, v, t), d, acc, stride, b2):
  match d k:
    case 0n WNil{}:
      +hlt0 : Li.Le(1n+acc, b2) = (%K.add.zero(acc) : Li.Le(1n+_, b2); hlt)
      +ef = le.gt.false(acc, b2, hlt0)
      %Equal.sym(Bool, Nat.is_le(b2, acc), False{}, ef) : Bool.pick(Data, _, {v == Word.zero(32n) : Word(32n)}, Unit)
      Unit{}
    case 1n++p WCon{bit, +r}:
      match bit t h:
        case False{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, lo, hle, hlt1, hl),
           tree.zero.weaken(hi, p, Nat.add(acc, stride), Nat.double(stride), b1, b2, hle, hh))
        case True{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%Equal.sym(Nat, Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))),
               Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))),
               K.add.assoc(acc, stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) : Li.Le(1n+_, b2); hlt1)
          (tree.zero.weaken(lo, p, acc, Nat.double(stride), b1, b2, hle, hl),
           tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, hi, hle, hlt2, hh))
        case False{} Tr.Tree.none{} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt1, Unit{}), Unit{})
        case True{} Tr.Tree.none{} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%Equal.sym(Nat, Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))),
               Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))),
               K.add.assoc(acc, stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) : Li.Le(1n+_, b2); hlt1)
          (Unit{}, tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt2, Unit{}))
        case False{} Tr.Tree.leaf{_} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt1, Unit{}), Unit{})
        case True{} Tr.Tree.leaf{_} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))), b2) =
            (%mul.double.r(Word.to_nat(p, r), stride) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))), b2) =
            (%Equal.sym(Nat, Nat.add(Nat.add(acc, stride), Nat.mul(Word.to_nat(p, r), Nat.double(stride))),
               Nat.add(acc, Nat.add(stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))),
               K.add.assoc(acc, stride, Nat.mul(Word.to_nat(p, r), Nat.double(stride)))) : Li.Le(1n+_, b2); hlt1)
          (Unit{}, tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt2, Unit{}))

def buf.tree.zero.get(mb: Maybe<&2, Mm.Buffer>, +bound: Nat, +idx: Nat, +i: U32,
  +e: {i == Gr.U(idx) : U32}, +hf: {N.fits(32n, idx) == True{} : Bool}, +hle: Li.Le(bound, idx),
  h: BufTreeZero(mb, bound)) ->
  {Maybe.default(&2, Word(32n), Maybe.map(&2, Mm.Buffer, Word(32n), buf => Mm.Buffer.word(buf, i), mb), Word.zero(32n)) == Word.zero(32n) : Word(32n)}:
  match mb h:
    case None{} _: {==}
    case Some{Mm.Buffer{_, +ws, _}} hz:
      %Equal.sym(U32, i, Gr.U(idx), e) :
        {Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), ws, _), Word.zero(32n)) == Word.zero(32n) : Word(32n)}
      +eto : {Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n) == idx : Nat} =
        Equal.trans(Nat, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n), Word.to_nat(32n, N.from(32n, idx)), idx,
          mul.one.r(Word.to_nat(32n, N.from(32n, idx))), N.fits.eq(32n, idx, hf))
      +hle1 : Li.Le(bound, Nat.add(0n, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n))) =
        (%Equal.sym(Nat, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n), idx, eto) : Li.Le(bound, _); hle)
      tree.zero.get(32n, N.from(32n, idx), 0n, 1n, bound, ws, hle1, hz)

def flat.zero.at(+m: Mm.Buffers, +k: Nat, +j: Nat, +hle: Li.Le(k, j), +hfj: {N.fits(31n, j) == True{} : Bool}, +fz: FlatZero(m, k)) ->
  K.P2({BufWord(m, 2, St.At(j)) == Word.zero(32n) : Word(32n)},
       {BufWord(m, 2, U32.add(St.At(j), 1)) == Word.zero(32n) : Word(32n)}):
  +hle0 = le.double(k, j, hle)
  +hle1 = Li.le([Nat.double(k), Nat.double(j)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hle0, Unit{}), {==})
  (buf.tree.zero.get(Mm.Buffers.at(m, 2), Nat.double(k), Nat.double(j), St.At(j), St.at.u(j), Q.fits.double(j, 31n, hfj), hle0, fz),
   buf.tree.zero.get(Mm.Buffers.at(m, 2), Nat.double(k), 1n+Nat.double(j), U32.add(St.At(j), 1), St.at.next.u(j), Q.fits.bit(True{}, j, 31n, hfj), hle1, fz))

def flat.zero.move(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +e: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, fz: FlatZero(m, k)) ->
  FlatZero(m2, k):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e) : BufTreeZero(_, Nat.double(k))
  fz

def buf.word.zero.read.of(+m: Mm.Buffers, +b: U32, +i: U32,
  +hz: {BufWord(m, b, i) == Word.zero(32n) : Word(32n)},
  hd: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) ->
  {Me.Read(m, b, i) == Some{0} : Maybe<&2, U32>}:
  (+d, (+hat, +hhas)) = hd
  +ez : {Mm.Buffer.word(d, i) == Word.zero(32n) : Word(32n)} =
    (%hat : {Maybe.default(&2, Word(32n), Maybe.map(&2, Mm.Buffer, Word(32n), buf => Mm.Buffer.word(buf, i), _), Word.zero(32n)) == Word.zero(32n) : Word(32n)}; hz)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, hat) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{0} : Maybe<&2, U32>}
  %Equal.sym(Bool, Me.Has(d, i), True{}, hhas) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{0} : Maybe<&2, U32>}
  Equal.cong(Word(32n), Maybe<&2, U32>, w => Some{U32{w}}, Mm.Buffer.word(d, i), Word.zero(32n), ez)

def buf.word.zero.read(+m: Mm.Buffers, +b: U32, +i: U32, hin: W.In(m, b, i), hz: {BufWord(m, b, i) == Word.zero(32n) : Word(32n)}) ->
  {Me.Read(m, b, i) == Some{0} : Maybe<&2, U32>}:
  (+sz, (esz, hlt)) = hin
  buf.word.zero.read.of(m, b, i, hz, W.in.of(Mm.Buffers.at(m, b), i, sz, esz, hlt))

def flat.zero.has.of(n: Re.Nums, +m: Mm.Buffers, +j: Nat,
  hin: K.P2(W.In(m, 2, St.At(j)), W.In(m, 2, U32.add(St.At(j), 1))),
  hz: K.P2({BufWord(m, 2, St.At(j)) == Word.zero(32n) : Word(32n)}, {BufWord(m, 2, U32.add(St.At(j), 1)) == Word.zero(32n) : Word(32n)})) ->
  St.Has(n, Nt.Flat.word(), m, 2, j):
  match n:
    case Re.Nums{_, _}:
      (in0, in1) = hin
      (z0, z1) = hz
      (0, (0, ((({==}, Unit{}), ({==}, {==})), (buf.word.zero.read(m, 2, St.At(j), in0, z0), buf.word.zero.read(m, 2, U32.add(St.At(j), 1), in1, z1)))))

def flat.zero.has(+n: Re.Nums, +m: Mm.Buffers, +q: Nat, +k: Nat, +j: Nat,
  +sz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hj_q: Li.Le(1n+j, Q.times2(13n, q)), +hle: Li.Le(k, j), +fz: FlatZero(m, k)) ->
  St.Has(n, Nt.Flat.word(), m, 2, j):
  +f31q = {N.fits.more(29n, 2n, Q.times2(13n, q), Fr.fits.times2(13n, 16n, q, fq)) : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool}}
  +hfj = N.fits.le(31n, j, Q.times2(13n, q), Li.le([j, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hj_q, Unit{}), {==}), f31q)
  flat.zero.has.of(n, m, j, Rf.buf.in.slot(m, 2, q, j, sz, fq, hj_q), flat.zero.at(m, k, j, hle, hfj, fz))

def flat.get.has.go(fws: List<&2, Nt.Wd>, a: Nat, +n: Re.Nums, +m: Mm.Buffers, +q: Nat, +i: Nat,
  +sz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +ha_q: Li.Le(1n+Nat.add(a, i), Q.times2(13n, q)),
  hfmem: St.Words(fws, n, m, 2, i),
  +fz: FlatZero(m, Nat.add(List.length(&2, Nt.Wd, fws), i))) ->
  St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m, 2, Nat.add(a, i)):
  match fws a hfmem:
    case Nil{} +a0 _:
      flat.zero.has(n, m, q, i, Nat.add(a0, i), sz, fq, ha_q, Li.le([a0, i], [], Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}), fz)
    case Con{_, _} 0n Tuple{h0, _}:
      h0
    case Con{_, +rest} 1n++p Tuple{_, more}:
      +ek = K.add.succ(p, i)
      +er = K.add.succ(List.length(&2, Nt.Wd, rest), i)
      %ek : St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(rest, p), Nt.Flat.word()), m, 2, _)
      flat.get.has.go(rest, p, n, m, q, 1n+i, sz, fq,
        (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); ha_q),
        more,
        (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), er) : FlatZero(m, _); fz))

def flat.get.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +rl: U32, +rh: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfit: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == True{} : Bool},
  +hge6: Li.Le(6n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  rw: Re.Is(n, w, rl, rh),
  rlo: F.At(m1, 2, O.Right(Cd.Low8(a), 2n), rl), rhi: F.At(m1, 2, U32.add(O.Right(Cd.Low8(a), 2n), 1), rh),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh),
  can: W.Can.two(m1, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), St.At(slot), Sp.place.comm(fp, List.length(&2, Nt.Wd, vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}),
     (same.flat.put(m1, 0, St.At(slot), rl, rh, m2, hp, {==}),
      (same.buf.put(m1, 0, St.At(slot), rl, rh, m2, 2, hp, {==}),
       ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, w, rl, rh, m1, m2, hgs, hvs, hsp, hp, rw, hi1),
         r5.put.ctl(m1, slot, rl, rh, m2, hp, hfit, hge6, r5_1)),
        D.one(43, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, U32.from_nat(List.length(&2, Nt.Wd, vs)), rl, rh, U32.from_nat(fp), m1, m2,
          ins, Rs.flat_get(Cd.Low8(a), xh, yl, yh, m1, rl, rh, rlo, rhi)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(e_ins)(U32.from_nat(List.length(&2, Nt.Wd, vs))), ({==}, {==}), hp2))))))

def flat.get.body.has(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  +hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh),
  hhas: St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m1, 2, Nat.add(a, 0n))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (+rl, (+rh, (rw0, (rlo0, rhi0)))) = hhas
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +rw : Re.Is(n, w, rl, rh) = (%ew : Re.Is(n, _, rl, rh); rw0)
  +rlo : F.At(m1, 2, O.Right(Cd.Low8(a), 2n), rl) =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : F.At(m1, 2, _, rl);
     %K.add.zero(a) : F.At(m1, 2, St.At(_), rl); rlo0)
  +rhi : F.At(m1, 2, U32.add(O.Right(Cd.Low8(a), 2n), 1), rh) =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : F.At(m1, 2, U32.add(_, 1), rh);
     %K.add.zero(a) : F.At(m1, 2, U32.add(St.At(_), 1), rh); rhi0)
  +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  +hge6 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  flat.get.body.put(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, rl, rh, xh, yl, yh, m1, pc, acc, hgs, hvs, hsp, hfit, hge6, rw, rlo, rhi, hi1, r5_1, ins,
    Fr.room.can(m1, top, slot, rl, rh, hr1, hlt_end))

def flat.get.body.arr(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +ha: Li.Le(1n+a, Q.times2(13n, fpg)),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: FlatZero(m1, List.length(&2, Nt.Wd, fws)), hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh),
  harr0: K.P2(St.Words(fws, n, m1, 2, 0n), St.Counts(m1, 2, 18n, fpg))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (hfmem, (+q, (hle_pq, (hlt_q, (hsz, _))))) = harr0
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(fpg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = le.q.fits8(a, q, fq, hle_q)
  +eright = Rf.low8.right2(a, hf8)
  +ha0 : Li.Le(1n+Nat.add(a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +fz0 : FlatZero(m1, Nat.add(List.length(&2, Nt.Wd, fws), 0n)) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, fws), 0n), List.length(&2, Nt.Wd, fws), K.add.zero(List.length(&2, Nt.Wd, fws))) : FlatZero(m1, _); fz1)
  flat.get.body.has(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, a, w, e_ins, xh, yl, yh, m1, pc, acc, hgs, hvs, hsp, eright, ew, hr1, hi1, r5_1, ins,
    flat.get.has.go(fws, a, n, m1, q, 0n, hsz, fq, ha0, hfmem, fz0))

def flat.get.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz1: FlatZero(m1, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +hr1 = inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +harr = inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.get.body.arr(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), a, w, e_ins, xh, yl, yh, m1, pc, acc, hgs, hvs, hsp, ha, ew, fz1, hr1, hi1, r5_1, ins, harr)

def ins.flat_get.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Nat>,
  +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sf_1: SameFlat(m, m1), fz1: FlatZero(m1, List.length(&2, Nt.Wd, fws)),
  hup: Aw.Up(Md.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs_h, xs, qs}),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2), K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(FlatZero(m2, List.length(&2, Nt.Wd, fws)),
        Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+m2, (+s3_2, (sf_2, (+s2_2, (hi2, turn))))) = hbody
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, gs_h, xs, qs, most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (flat.zero.move(m1, m2, List.length(&2, Nt.Wd, fws), s2_2, fz1),
         %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
           Aw.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs);
         at2)))))))

def ins.flat_get.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hvs_le: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2), K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sf_1 = same.flat.low(ws1, m, m1, lw)
  +s2_1 = same.buf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs_le, hsp, calm1, hi)
  +fz1 = flat.zero.move(m, m1, List.length(&2, Nt.Wd, fws), s2_1, fz)
  ins.flat_get.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, w, c, m, m1, k, left, b, ts, pc, acc, gs_h, xs, qs, most, hk, s3_1, sf_1, fz1, hup,
    flat.get.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, m1, pc, acc, hgs, hvs, hsp, ha, ew, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

# LAW: Ma.Op.flat_get reads slot a of buffer 2 (matching Nt.Flat.get, including zero-initialized slots) and appends to vs in <= 2 steps
def ins.flat_get(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 43, e_ins, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2), K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
        Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), hsp, htop)
  ins.flat_get.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, yl, yh, c, m, pc, acc, gs_h, xs, qs, most,
    hgs, hvs, hvs_le, hsp, mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), ew, fz, hi,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi), r5, nz, hat), fins)

# 4b. Nt.Ins.flat_set (Ma.Op.flat_set) with Nt.Flat.sets and FlatZero preservation

def buf.tree.zero.write.buf(d: Mm.Buffer, +i: U32, +v: U32, +idx: Nat, +b1: Nat, +b2: Nat,
  +e: {i == Gr.U(idx) : U32}, +hf: {N.fits(32n, idx) == True{} : Bool},
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+idx, b2),
  hz: BufTreeZero(Some{d}, b1)) ->
  BufTreeZero(Some{Mm.Buffer.with_word(d, i, Me.Word.of(v))}, b2):
  match d hz:
    case Mm.Buffer{_, +ws, _} hz0:
      %Equal.sym(U32, i, Gr.U(idx), e) : TreeZero(Tr.Tree.set(Word(32n), ws, _, Me.Word.of(v)), 32n, 0n, 1n, b2)
      +eto : {Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n) == idx : Nat} =
        Equal.trans(Nat, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n), Word.to_nat(32n, N.from(32n, idx)), idx,
          mul.one.r(Word.to_nat(32n, N.from(32n, idx))), N.fits.eq(32n, idx, hf))
      +hlt1 : Li.Le(1n+Nat.add(0n, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n)), b2) =
        (%Equal.sym(Nat, Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n), idx, eto) : Li.Le(1n+_, b2); hlt)
      tree.zero.set(32n, N.from(32n, idx), Me.Word.of(v), 0n, 1n, b1, b2, ws, hle, hlt1, hz0)

def buf.tree.zero.write.of(+m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +idx: Nat, +b1: Nat, +b2: Nat,
  +e: {i == Gr.U(idx) : U32}, +hf: {N.fits(32n, idx) == True{} : Bool},
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+idx, b2),
  hz: BufTreeZero(Mm.Buffers.at(m, 2), b1), hc: W.Changed(m, 2, i, v, m2)) ->
  BufTreeZero(Mm.Buffers.at(m2, 2), b2):
  (+d, (+hat, (_, em))) = hc
  %em : BufTreeZero(Mm.Buffers.at(_, 2), b2)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, 2, i, v, d), 2), Some{Mm.Buffer.with_word(d, i, Me.Word.of(v))},
    W.with.same(m, 2, Mm.Buffer.with_word(d, i, Me.Word.of(v)))) : BufTreeZero(_, b2)
  buf.tree.zero.write.buf(d, i, v, idx, b1, b2, e, hf, hle, hlt, (%hat : BufTreeZero(_, b1); hz))

def buf.tree.zero.write(+m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +idx: Nat, +b1: Nat, +b2: Nat,
  +e: {i == Gr.U(idx) : U32}, +hf: {N.fits(32n, idx) == True{} : Bool},
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+idx, b2),
  w: {Me.Write(m, 2, i, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  hz: BufTreeZero(Mm.Buffers.at(m, 2), b1)) ->
  BufTreeZero(Mm.Buffers.at(m2, 2), b2):
  buf.tree.zero.write.of(m, i, v, m2, idx, b1, b2, e, hf, hle, hlt, hz, W.changed(m, 2, i, v, m2, w))

def flat.sets.len(fws: List<&2, Nt.Wd>, a: Nat, +w: Nt.Wd) ->
  K.P2(Li.Le(List.length(&2, Nt.Wd, fws), List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))),
       Li.Le(1n+a, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w)))):
  match fws a:
    case Nil{} 0n:
      ({==}, {==})
    case Nil{} 1n++p:
      ({==}, K.p2.snd(Li.Le(0n, List.length(&2, Nt.Wd, Nt.Flat.sets(Nil{}, p, w))), Li.Le(1n+p, List.length(&2, Nt.Wd, Nt.Flat.sets(Nil{}, p, w))), flat.sets.len(Nil{}, p, w)))
    case Con{_, +rest} 0n:
      (K.le.refl(1n+List.length(&2, Nt.Wd, rest)), Li.le([List.length(&2, Nt.Wd, rest)], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}))
    case Con{_, +rest} 1n++p:
      flat.sets.len(rest, p, w)

def flat.zero.put.go(+m: Mm.Buffers, +m2: Mm.Buffers, +k1: Nat, +k2: Nat, +a: Nat, +lo: U32, +hi: U32,
  +hfa: {N.fits(31n, a) == True{} : Bool}, +hlen1: Li.Le(k1, k2), +hlen2: Li.Le(1n+a, k2),
  fz: FlatZero(m, k1),
  hf: Sigma<&2, &2, Mm.Buffers, c => K.P2({Me.Write(m, 2, St.At(a), lo) == Some{c} : Maybe<&2, Mm.Buffers>}, {Me.Write(c, 2, U32.add(St.At(a), 1), hi) == Some{m2} : Maybe<&2, Mm.Buffers>})>) ->
  FlatZero(m2, k2):
  (+c, (w1, w2)) = hf
  +hd1 = le.double(k1, k2, hlen1)
  +hd2 = le.double(1n+a, k2, hlen2)
  +hlt0 = Li.le([Nat.double(a), Nat.double(k2)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hd2, Unit{}), {==})
  +fzc = buf.tree.zero.write(m, St.At(a), lo, c, Nat.double(a), Nat.double(k1), Nat.double(k2), St.at.u(a), Q.fits.double(a, 31n, hfa), hd1, hlt0, w1, fz)
  buf.tree.zero.write(c, U32.add(St.At(a), 1), hi, m2, 1n+Nat.double(a), Nat.double(k2), Nat.double(k2), St.at.next.u(a), Q.fits.bit(True{}, a, 31n, hfa), K.le.refl(Nat.double(k2)), hd2, w2, fzc)

def flat.zero.put.of(+m: Mm.Buffers, +m2: Mm.Buffers, +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 2, St.At(a), lo, hi, m2), +hfa: {N.fits(31n, a) == True{} : Bool}, fz: FlatZero(m, List.length(&2, Nt.Wd, fws)),
  hlens: K.P2(Li.Le(List.length(&2, Nt.Wd, fws), List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))),
              Li.Le(1n+a, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))))) ->
  FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))):
  (+hlen1, +hlen2) = hlens
  flat.zero.put.go(m, m2, List.length(&2, Nt.Wd, fws), List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w)), a, lo, hi, hfa, hlen1, hlen2, fz,
    W.first(m, 2, St.At(a), lo, hi, m2, p))

def flat.zero.put(+m: Mm.Buffers, +m2: Mm.Buffers, +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 2, St.At(a), lo, hi, m2), +hfa: {N.fits(31n, a) == True{} : Bool}, fz: FlatZero(m, List.length(&2, Nt.Wd, fws))) ->
  FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))):
  flat.zero.put.of(m, m2, fws, a, w, lo, hi, p, hfa, fz, flat.sets.len(fws, a, w))

def words.put.flat_sets.go(fws: List<&2, Nt.Wd>, a: Nat, +m: Mm.Buffers, +q: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, 2, St.At(Nat.add(a, i)), l0, h0, m2),
  +sz: {W.Size(m, 2) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +f31q: {N.fits(31n, Q.times2(13n, q)) == True{} : Bool},
  +hfk: {N.fits(31n, Nat.add(a, i)) == True{} : Bool},
  +hai: Li.Le(1n+Nat.add(a, i), Q.times2(13n, q)),
  +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, fws), i)) == True{} : Bool},
  hr: Re.Is(n, w, l0, h0), h: St.Words(fws, n, m, 2, i), +fz: FlatZero(m, Nat.add(List.length(&2, Nt.Wd, fws), i))) ->
  St.Words(Nt.Flat.sets(fws, a, w), n, m2, 2, i):
  match fws a h:
    case Nil{} 0n _:
      ((l0, (h0, (hr, W.puts.there(m, 2, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))), Unit{})
    case Nil{} 1n++j _:
      +hi_lt = Li.le([i, j, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}, (hai, Unit{}), {==})
      +hfi = N.fits.le(31n, i, Q.times2(13n, q), Li.le([i, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hi_lt, Unit{}), {==}), f31q)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})))
      +h0_m = flat.zero.has(n, m, q, i, i, sz, fq, hi_lt, K.le.refl(i), fz)
      +ek = K.add.succ(j, i)
      (St.word.put.at(m, 2, 1n+Nat.add(j, i), l0, h0, m2, n, Nt.Flat.word(), i, p, hfk, hfi, hne, h0_m),
       words.put.flat_sets.go(Nil{}, j, m, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, 2, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hai),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q), hr, Unit{},
         flat.zero.weaken(m, i, 1n+i, Li.le([i], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), fz)))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      ((l0, (h0, (hr, W.puts.there(m, 2, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))),
       Rf.words.put.below(rest, m, 2, i, l0, h0, m2, n, 1n+i, p, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      +hfi = N.fits.le(31n, i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==})))
      +ek = K.add.succ(j, i)
      +er = K.add.succ(List.length(&2, Nt.Wd, rest), i)
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), er) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      (St.word.put.at(m, 2, 1n+Nat.add(j, i), l0, h0, m2, n, v, i, p, hfk, hfi, hne, x),
       words.put.flat_sets.go(rest, j, m, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, 2, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : {N.fits(31n, _) == True{} : Bool}; hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hai),
         hf2, hr, more,
         (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), er) : FlatZero(m, _); fz)))

def buf.in.read.of(+m: Mm.Buffers, +b: U32, +i: U32,
  hd: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Me.Has(d, i) == True{} : Bool})>) ->
  Sigma<&2, &2, U32, x => {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}>:
  (+d, (+hat, +hhas)) = hd
  (U32{Mm.Buffer.word(d, i)},
    (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, hat) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
     %Equal.sym(Bool, Me.Has(d, i), True{}, hhas) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{U32{Mm.Buffer.word(d, i)}} : Maybe<&2, U32>};
     {==}))

def buf.in.read(+m: Mm.Buffers, +b: U32, +i: U32, hin: W.In(m, b, i)) ->
  Sigma<&2, &2, U32, x => {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}>:
  (+sz, (esz, hlt)) = hin
  buf.in.read.of(m, b, i, W.in.of(Mm.Buffers.at(m, b), i, sz, esz, hlt))

def buf.slot.holds.fin(+m: Mm.Buffers, +b: U32, +k: Nat,
  r0: Sigma<&2, &2, U32, lo => {Me.Read(m, b, St.At(k)) == Some{lo} : Maybe<&2, U32>}>,
  r1: Sigma<&2, &2, U32, hi => {Me.Read(m, b, U32.add(St.At(k), 1)) == Some{hi} : Maybe<&2, U32>}>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m, b, St.At(k), lo, hi)>>:
  (+lo, hlo) = r0
  (+hi, hhi) = r1
  (lo, (hi, (hlo, hhi)))

def buf.slot.holds.of(+m: Mm.Buffers, +b: U32, +k: Nat,
  hin: K.P2(W.In(m, b, St.At(k)), W.In(m, b, U32.add(St.At(k), 1)))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m, b, St.At(k), lo, hi)>>:
  (in0, in1) = hin
  buf.slot.holds.fin(m, b, k, buf.in.read(m, b, St.At(k), in0), buf.in.read(m, b, U32.add(St.At(k), 1), in1))

def buf.slot.holds(+m: Mm.Buffers, +pg: Nat, +k: Nat, +hpg: Li.Le(1n, pg), +hk: Li.Le(1n+k, 8192n),
  hcnt: St.Counts(m, 1, 16n, pg)) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m, 1, St.At(k), lo, hi)>>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_1q = K.le.trans(1n, pg, q, hpg, hle_pq)
  +hle_k : Li.Le(1n+k, Q.times2(13n, q)) =
    K.le.trans(1n+k, 8192n, Q.times2(13n, q), hk,
      (%Fr.mul.times2(13n, q) : Li.Le(8192n, _); Fr.mul.le.l(1n, q, 8192n, hle_1q)))
  buf.slot.holds.of(m, 1, k, Rf.buf.in.slot(m, 1, q, k, hsz, fq, hle_k))

def slot.has.unit(+n: Re.Nums, +m2: Mm.Buffers, +k: Nat, +w: Nt.Wd, ru: @+lo: U32 -> @+hi: U32 -> Re.Is(n, w, lo, hi),
  h: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m2, 1, St.At(k), lo, hi)>>) ->
  St.Has(n, w, m2, 1, k):
  (+lo, (+hi, hh)) = h
  (lo, (hi, (ru(lo)(hi), hh)))

def words.set.flat.any(ws: List<&2, Nt.Wd>, +n: Re.Nums, +m2: Mm.Buffers, +pg: Nat, +fws2: List<&2, Nt.Wd>, +fpg: Nat,
  +hpg: Li.Le(1n, pg), +hcnt: St.Counts(m2, 1, 16n, pg), h: St.Words(ws, n, m2, 1, 0n)) ->
  St.Words(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{fws2, fpg}), n, m2, 1, 0n):
  match ws h:
    case Nil{} _:
      (slot.has.unit(n, m2, 0n, Nt.Wd.raw{Nil{}}, +lo => +hi => Unit{}, buf.slot.holds(m2, pg, 0n, hpg, {==}, hcnt)),
       (slot.has.unit(n, m2, 1n, Nt.Wd.flat{fws2, fpg}, +lo => +hi => Unit{}, buf.slot.holds(m2, pg, 1n, hpg, {==}, hcnt)),
        Unit{}))
    case Con{_, Nil{}} Tuple{h0, _}:
      (h0, (slot.has.unit(n, m2, 1n, Nt.Wd.flat{fws2, fpg}, +lo => +hi => Unit{}, buf.slot.holds(m2, pg, 1n, hpg, {==}, hcnt)), Unit{}))
    case Con{_, Con{_, _}} Tuple{h0, Tuple{Tuple{+lo, Tuple{+hi, Tuple{_, hh}}}, hrest}}:
      (h0, ((lo, (hi, (Unit{}, hh))), hrest))

def arrays.put.flat_sets.of(+fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +m: Mm.Buffers, +m2: Mm.Buffers, +n: Re.Nums,
  +p: W.Put(m, 2, St.At(a), lo, hi, m2),
  +ha: Li.Le(1n+a, Q.times2(13n, fpg)),
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, fws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), +fz: FlatZero(m, List.length(&2, Nt.Wd, fws)),
  harr: K.P2(St.Words(fws, n, m, 2, 0n), St.Counts(m, 2, 18n, fpg))) ->
  K.P2(St.Arrays(Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}, n, m2), FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w)))):
  (hfmem, (+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq)))))) = harr
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(fpg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +f31q = {N.fits.more(29n, 2n, Q.times2(13n, q), Fr.fits.times2(13n, 16n, q, fq)) : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool}}
  +hfa = N.fits.le(31n, a, Q.times2(13n, q), Li.le([a, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle_q, Unit{}), {==}), f31q)
  +p0 : W.Put(m, 2, St.At(Nat.add(a, 0n)), lo, hi, m2) = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : W.Put(m, 2, St.At(_), lo, hi, m2); p)
  +hle_q0 : Li.Le(1n+Nat.add(a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hfa0 : {N.fits(31n, Nat.add(a, 0n)) == True{} : Bool} = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {N.fits(31n, _) == True{} : Bool}; hfa)
  +hfws0 : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, fws), 0n)) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, fws), 0n), List.length(&2, Nt.Wd, fws), K.add.zero(List.length(&2, Nt.Wd, fws))) : {N.fits(31n, _) == True{} : Bool}; hfws)
  +fz0 : FlatZero(m, Nat.add(List.length(&2, Nt.Wd, fws), 0n)) =
    (%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, fws), 0n), List.length(&2, Nt.Wd, fws), K.add.zero(List.length(&2, Nt.Wd, fws))) : FlatZero(m, _); fz)
  ((words.put.flat_sets.go(fws, a, m, q, lo, hi, m2, n, w, 0n, p0, hsz, fq, f31q, hfa0, hle_q0, hfws0, hr, hfmem, fz0),
    Wr.counts.put.buf(m, 2, St.At(a), lo, hi, m2, 2, 18n, fpg, p, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq))))))),
   flat.zero.put(m, m2, fws, a, w, lo, hi, p, hfa, fz))

def inv.put.flat_sets.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +hpg: Li.Le(1n, pg),
  +p: W.Put(m, 2, St.At(a), lo, hi, m2),
  hcalm: Aw.Calm(m, two), hroom: Fr.Room(m, top), hgs: St.Words(gs, n, m, 0, 8n), hmem: St.Words(ws, n, m, 1, 0n),
  hcnt: St.Counts(m, 1, 16n, pg), hvs: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), hcalls: Fr.Calls(cs, n, top, m),
  haf: K.P2(St.Arrays(Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}, n, m2), FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))))) ->
  K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
       FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w)))):
  (harr1, fz2) = haf
  +hcnt2 = Wr.counts.put.buf(m, 2, St.At(a), lo, hi, m2, 1, 16n, pg, p, {==}, hcnt)
  +harr2 : St.Arrays(Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), Nt.Flat.at()), n, m2) =
    (%Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), Nt.Flat.at()), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg},
      Wr.mem.get.set.at1(ws, Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg})) : St.Arrays(_, n, m2); harr1)
  ((Wr.calm.put.buf(m, 2, St.At(a), lo, hi, m2, two, p, {==}, {==}, hcalm),
    (Fr.room.put(m, 2, St.At(a), lo, hi, m2, top, p, hroom),
     ((St.words.put.buf(gs, m, 2, St.At(a), lo, hi, m2, n, 0, 8n, p, {==}, hgs),
       (words.set.flat.any(ws, n, m2, pg, Nt.Flat.sets(fws, a, w), fpg, hpg, hcnt2, St.words.put.buf(ws, m, 2, St.At(a), lo, hi, m2, n, 1, 0n, p, {==}, hmem)),
        (hcnt2, harr2))),
      (St.words.put.buf(vs, m, 2, St.At(a), lo, hi, m2, n, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), p, {==}, hvs),
       Wr.calls.put.buf(cs, n, top, m, 2, St.At(a), lo, hi, m2, p, {==}, hcalls))))),
   fz2)

def inv.put.flat_sets(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +hpg: Li.Le(1n, pg),
  +p: W.Put(m, 2, St.At(a), lo, hi, m2),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
       FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w)))):
  (hcalm, (hroom, ((hgs, (hmem, (hcnt, harr))), (hvs, hcalls)))) = hinv
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  inv.put.flat_sets.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, m, m2, a, w, lo, hi, hpg, p, hcalm, hroom, hgs, hmem, hcnt, hvs, hcalls,
    arrays.put.flat_sets.of(fws, fpg, a, w, lo, hi, m, m2, n, p, ha, hfws, hr, fz, harr))

def flat.set.body.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hp: W.Put(m1, 2, St.At(a), lo, hi, m2), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  hif: K.P2(Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
            FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameFlat(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m3),
          P2T(FlatZero(m3, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m3)))))>:
  (hi2, fz2) = hif
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +hp_ch : {T.Puts(m1, 2, O.Right(Cd.Low8(a), 2n), lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, O.Right(Cd.Low8(a), 2n), St.At(a), eright) : {T.Puts(m1, 2, _, lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 2, St.At(a), lo, hi, m2, hp, {==}),
     (same.flat.put(m1, 2, St.At(a), lo, hi, m2, hp, {==}),
      ((hi2, r5.put.buf(m1, 2, St.At(a), lo, hi, m2, hp, {==}, r5_1)),
       (fz2,
        D.none(57, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, Cd.Low8(a), xh, fp, m2,
          ins, Ch.flat_set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m1, m2, hp_ch), ({==}, {==})))))))

def flat.set.body.can(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))), +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: FlatZero(m1, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  can: W.Can.two(m1, 2, St.At(a), lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameFlat(m1, m2),
        P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          P2T(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (+m2, +hp) = can
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  flat.set.body.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, e_ins, xh, lo, hi, m1, m2, pc, acc, hp, eright, r5_1, ins,
    inv.put.flat_sets(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m2, a, w, lo, hi, hpg, hp, ha, hfws, hr, fz1, hi1))

def flat.set.body.arr(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: FlatZero(m1, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi),
  harr0: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m1)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameFlat(m1, m2),
        P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          P2T(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (_, (+q, (hle_pq, (hlt_q, (hsz, _))))) = harr0
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Fr.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(fpg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = le.q.fits8(a, q, fq, hle_q)
  +eright = Rf.low8.right2(a, hf8)
  flat.set.body.can(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, eright, hfws, hr, fz1, hi1, r5_1, ins,
    Rf.buf.can(m1, 2, q, a, lo, hi, hsz, fq, hle_q))

def flat.set.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz1: FlatZero(m1, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameFlat(m1, m2),
        P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
          P2T(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>:
  (+hi1, r5_1) = hi5
  +harr = inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1)
  flat.set.body.arr(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, hi1, r5_1, ins, harr)

def ins.flat_set.fin(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +k: Nat, +left: U32, +b: Nat, +ts: List<&2, Nat>,
  +pc: U32, +acc: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sf_1: SameFlat(m, m1),
  hup: Aw.Up(Md.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs_h, xs, qs}),
  hbody: Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameFlat(m1, m2),
        P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
          P2T(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m2)))))>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2),
      K.P2(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))),
          Aw.At(Md.Steps(k0, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+m2, (+s3_2, (sf_2, (hi2, (fz2, turn))))) = hbody
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, gs_h, xs, qs, most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.flat.trans(m, m1, m2, sf_1, sf_2),
       (hi2,
        (fz2,
         %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
           Aw.At(_, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs);
         at2)))))))

def ins.flat_set.woke(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +hpg: Li.Le(1n, pg),
  +ha: Li.Le(1n+a, Q.times2(13n, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())))),
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi0: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs, most),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2),
      K.P2(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +fws = Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at()))
  +fpg = Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sf_1 = same.flat.low(ws1, m, m1, lw)
  +s2_1 = same.buf.low(ws1, m, m1, 2, {==}, lw)
  +hi1 = Sp.inv.low(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi0)
  +fz1 = flat.zero.move(m, m1, List.length(&2, Nt.Wd, fws), s2_1, fz)
  ins.flat_set.fin(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, fws, fpg, a, w, c, m, m1, k, left, b, ts, pc, acc, gs_h, xs, qs, most, hk, s3_1, sf_1, hup,
    flat.set.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, m1, pc, acc, hpg, ha, hfws, hr, fz1, (hi1, r5_1), fins(m1)(ws1)(lw)))

# LAW: Ma.Op.flat_set writes w at slot a of buffer 2 (matching Nt.Flat.set / Nt.Flat.sets), preserving Inv5, FlatZero, Bl.Same3, SameFlat in <= 2 steps
def ins.flat_set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top), +hpg: Li.Le(1n, pg),
  +hhas: {Nt.Mem.has(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))) == True{} : Bool},
  +hfws: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi), fz: FlatZero(m, List.length(&2, Nt.Wd, Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2),
      K.P2(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w), Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at()))}), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())), a, w))),
          Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs))))))>>:
  (+hi0, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), hsp, htop)
  ins.flat_set.woke(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a, w, e_ins, xh, lo, hi, c, m, pc, acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, hpg, mem.has.le(a, Nt.Flat.pages(Nt.Mem.get(ws, Nt.Flat.at())), hhas), hfws, hr, fz, hi0,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m, hi0), r5, nz, hat), fins)

# 5. Cell allocation: Cell.put (Ma.Op.cell, Ma.Op.cell_two, Q0 pair, Fields.put, Ma.Op.new) -> Nt.State.cell
# ----------------------------------------------------------------------------------------------------------

# 5a. Bit-4 (Data flag) and Ptr.high arithmetic

def bool.and.f(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def u32.shl7.low5(k: U32) ->
  Sigma<&2, &2, Word(27n), s => {U32.shln(k, 7n) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}} : U32}>:
  match k:
    case U32{WCon{k0, WCon{k1, WCon{k2, WCon{k3, WCon{k4, WCon{k5, WCon{k6, WCon{k7, WCon{k8, WCon{k9, WCon{k10, WCon{k11, WCon{k12, WCon{k13, WCon{k14, WCon{k15, WCon{k16, WCon{k17, WCon{k18, WCon{k19, WCon{k20, WCon{k21, WCon{k22, WCon{k23, WCon{k24, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (WCon{False{}, WCon{False{}, WCon{k0, WCon{k1, WCon{k2, WCon{k3, WCon{k4, WCon{k5, WCon{k6, WCon{k7, WCon{k8, WCon{k9, WCon{k10, WCon{k11, WCon{k12, WCon{k13, WCon{k14, WCon{k15, WCon{k16, WCon{k17, WCon{k18, WCon{k19, WCon{k20, WCon{k21, WCon{k22, WCon{k23, WCon{k24, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==})

def high.and16.of(+k: U32, fl: U32,
  h: Sigma<&2, &2, Word(27n), s => {U32.shln(k, 7n) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}} : U32}>) ->
  {U32.and(Wo.High(k, fl), 16) == U32.and(fl, 16) : U32}:
  match fl h:
    case U32{WCon{+f0, WCon{+f1, WCon{+f2, WCon{+f3, WCon{+b4, +r}}}}}} Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.and(U32.or(_, U32{WCon{f0, WCon{f1, WCon{f2, WCon{f3, WCon{b4, r}}}}}}), 16) == U32.and(U32{WCon{f0, WCon{f1, WCon{f2, WCon{f3, WCon{b4, r}}}}}}, 16) : U32}
      +e1 : {Word.and(27n, Word.or(27n, s, r), Word.zero(27n)) == Word.zero(27n) : Word(27n)} = Wd.and.zero(27n, Word.or(27n, s, r))
      +e2 : {Word.and(27n, r, Word.zero(27n)) == Word.zero(27n) : Word(27n)} = Wd.and.zero(27n, r)
      %Equal.sym(Word(27n), Word.and(27n, Word.or(27n, s, r), Word.zero(27n)), Word.zero(27n), e1) :
        {U32{WCon{Bool.and(f0, False{}), WCon{Bool.and(f1, False{}), WCon{Bool.and(f2, False{}), WCon{Bool.and(f3, False{}), WCon{Bool.and(b4, True{}), _}}}}}} == U32{WCon{Bool.and(f0, False{}), WCon{Bool.and(f1, False{}), WCon{Bool.and(f2, False{}), WCon{Bool.and(f3, False{}), WCon{Bool.and(b4, True{}), Word.and(27n, r, Word.zero(27n))}}}}}} : U32}
      %Equal.sym(Word(27n), Word.and(27n, r, Word.zero(27n)), Word.zero(27n), e2) :
        {U32{WCon{Bool.and(f0, False{}), WCon{Bool.and(f1, False{}), WCon{Bool.and(f2, False{}), WCon{Bool.and(f3, False{}), WCon{Bool.and(b4, True{}), Word.zero(27n)}}}}}} == U32{WCon{Bool.and(f0, False{}), WCon{Bool.and(f1, False{}), WCon{Bool.and(f2, False{}), WCon{Bool.and(f3, False{}), WCon{Bool.and(b4, True{}), _}}}}}} : U32}
      {==}

def high.and16(+k: U32, fl: U32) -> {U32.and(Wo.High(k, fl), 16) == U32.and(fl, 16) : U32}:
  high.and16.of(k, fl, u32.shl7.low5(k))

def shr29.and16(x: U32) -> {U32.and(U32.shrn(x, 29n), 16) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b29, False{}), False{}, bool.and.f(b29)) :
        {U32{WCon{_, WCon{Bool.and(b30, False{}), WCon{Bool.and(b31, False{}), Word.zero(29n)}}}} == 0 : U32}
      %Equal.sym(Bool, Bool.and(b30, False{}), False{}, bool.and.f(b30)) :
        {U32{WCon{False{}, WCon{_, WCon{Bool.and(b31, False{}), Word.zero(29n)}}}} == 0 : U32}
      %Equal.sym(Bool, Bool.and(b31, False{}), False{}, bool.and.f(b31)) :
        {U32{WCon{False{}, WCon{False{}, WCon{_, Word.zero(29n)}}}} == 0 : U32}
      {==}

def ptr.flags.and16(d: Bool, u: Bool, m: Nat, hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 16) == Bool.pick(U32, d, 16, 0) : U32}:
  match d u m hm:
    case False{} False{} 0n _: {==}
    case False{} False{} 1n _: {==}
    case False{} False{} 2n _: {==}
    case False{} False{} 3n _: {==}
    case False{} False{} 4n _: {==}
    case False{} False{} 5n _: {==}
    case False{} False{} 6n _: {==}
    case False{} False{} 7n _: {==}
    case False{} False{} 8n _: {==}
    case False{} False{} 9n _: {==}
    case False{} False{} 10n _: {==}
    case False{} False{} 11n _: {==}
    case False{} False{} 12n _: {==}
    case False{} False{} 13n _: {==}
    case False{} False{} 14n _: {==}
    case False{} False{} 15n _: {==}
    case False{} True{} 0n _: {==}
    case False{} True{} 1n _: {==}
    case False{} True{} 2n _: {==}
    case False{} True{} 3n _: {==}
    case False{} True{} 4n _: {==}
    case False{} True{} 5n _: {==}
    case False{} True{} 6n _: {==}
    case False{} True{} 7n _: {==}
    case False{} True{} 8n _: {==}
    case False{} True{} 9n _: {==}
    case False{} True{} 10n _: {==}
    case False{} True{} 11n _: {==}
    case False{} True{} 12n _: {==}
    case False{} True{} 13n _: {==}
    case False{} True{} 14n _: {==}
    case False{} True{} 15n _: {==}
    case True{} False{} 0n _: {==}
    case True{} False{} 1n _: {==}
    case True{} False{} 2n _: {==}
    case True{} False{} 3n _: {==}
    case True{} False{} 4n _: {==}
    case True{} False{} 5n _: {==}
    case True{} False{} 6n _: {==}
    case True{} False{} 7n _: {==}
    case True{} False{} 8n _: {==}
    case True{} False{} 9n _: {==}
    case True{} False{} 10n _: {==}
    case True{} False{} 11n _: {==}
    case True{} False{} 12n _: {==}
    case True{} False{} 13n _: {==}
    case True{} False{} 14n _: {==}
    case True{} False{} 15n _: {==}
    case True{} True{} 0n _: {==}
    case True{} True{} 1n _: {==}
    case True{} True{} 2n _: {==}
    case True{} True{} 3n _: {==}
    case True{} True{} 4n _: {==}
    case True{} True{} 5n _: {==}
    case True{} True{} 6n _: {==}
    case True{} True{} 7n _: {==}
    case True{} True{} 8n _: {==}
    case True{} True{} 9n _: {==}
    case True{} True{} 10n _: {==}
    case True{} True{} 11n _: {==}
    case True{} True{} 12n _: {==}
    case True{} True{} 13n _: {==}
    case True{} True{} 14n _: {==}
    case True{} True{} 15n _: {==}
    case d0 u0 16n+p hf:
      K.ff({U32.and(Cd.Ptr.flags(d0, u0, 16n+p), 16) == Bool.pick(U32, d0, 16, 0) : U32}, lt.zero.false(p, hf))

def ptr.high.and16(n: Re.Nums, t: Nt.Cell, +d: Bool, +u: Bool, hh: Re.Held(n, t)) ->
  {U32.and(Re.Number(n, Cd.Ptr.high(t, d, u)), 16) == Bool.pick(U32, d, 16, 0) : U32}:
  match n t hh:
    case Re.Nums{_, +ls} Nt.Cell.ctor{+k, +m} Tuple{_, Tuple{_, hm}}:
      Equal.trans(U32, U32.and(Wo.High(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), Cd.Ptr.flags(d, u, m)), 16),
        U32.and(Cd.Ptr.flags(d, u, m), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), Cd.Ptr.flags(d, u, m)),
        ptr.flags.and16(d, u, m, hm))
    case Re.Nums{_, _} Nt.Cell.pair{+q} _:
      Equal.trans(U32, U32.and(Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), 16),
        U32.and(Cd.Ptr.flags(d, u, 2n), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), ptr.flags.and16(d, u, 2n, {==}))
    case Re.Nums{_, _} Nt.Cell.con{} _:
      Equal.trans(U32, U32.and(Wo.High(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n)), 16),
        U32.and(Cd.Ptr.flags(d, u, 2n), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n)), ptr.flags.and16(d, u, 2n, {==}))
    case Re.Nums{_, _} Nt.Cell.fun{} _:
      Equal.trans(U32, U32.and(Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n)), 16),
        U32.and(Cd.Ptr.flags(d, u, 0n), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n)), ptr.flags.and16(d, u, 0n, {==}))
    case Re.Nums{_, _} Nt.Cell.exp{} _:
      Equal.trans(U32, U32.and(Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n)), 16),
        U32.and(Cd.Ptr.flags(d, u, 0n), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n)), ptr.flags.and16(d, u, 0n, {==}))
    case Re.Nums{_, _} Nt.Cell.frame{} _:
      Equal.trans(U32, U32.and(Wo.High(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n)), 16),
        U32.and(Cd.Ptr.flags(d, u, 0n), 16), Bool.pick(U32, d, 16, 0),
        high.and16(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n)), ptr.flags.and16(d, u, 0n, {==}))

def arr.tag.and16(u: Bool) -> {U32.and(Bool.pick(U32, u, 80, 16), 16) == 16 : U32}:
  match u:
    case True{}: {==}
    case False{}: {==}

def wd.flagged.bit4(w: Nt.Wd, n: Re.Nums, +lo: U32, +hi: U32,
  hf: {Nt.Wd.is_flagged(w) == True{} : Bool}, hr: Re.Is(n, w, lo, hi)) ->
  {U32.and(hi, 16) == Bool.pick(U32, Nt.Wd.is_data(w), 16, 0) : U32}:
  match w n hf hr:
    case Nt.Wd.ptr{+t, +d, _, +u} Re.Nums{+ps, +ls} _ Tuple{Tuple{_, hh}, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Re.Number(Re.Nums{ps, ls}, Cd.Ptr.high(t, d, u)), ehi) : {U32.and(_, 16) == Bool.pick(U32, d, 16, 0) : U32}
      ptr.high.and16(Re.Nums{ps, ls}, t, d, u, hh)
    case Nt.Wd.ctor{+k} Re.Nums{_, +ls} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      high.and16(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), 16)
    case Nt.Wd.odd{+k} Re.Nums{_, +ls} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      high.and16(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), 0)
    case Nt.Wd.lab{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.lab(), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      {==}
    case Nt.Wd.rfl{} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.rfl(), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      {==}
    case Nt.Wd.opq{} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.opq(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.nil{} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.nil(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.nat{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.nat(), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      {==}
    case Nt.Wd.word{+m, _} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.word(m), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      high.and16(Wo.Kind.word(m), 16)
    case Nt.Wd.u32{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.u32(), 16), ehi) : {U32.and(_, 16) == 16 : U32}
      {==}
    case Nt.Wd.fun{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.fun(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.exp{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.exp(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.none{} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)
    case Nt.Wd.hdr{+m, _} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High.hdr(m), ehi) : {U32.and(_, 16) == 0 : U32}
      high.and16(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0)
    case Nt.Wd.fwd{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.fwd(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.adr{+a} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, U32.shrn(U32.from_nat(a), 29n), ehi) : {U32.and(_, 16) == 0 : U32}
      shr29.and16(U32.from_nat(a))
    case Nt.Wd.num{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, 0, ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.arr{_, +s, +k, +u} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)), ehi) : {U32.and(_, 16) == 16 : U32}
      Equal.trans(U32, U32.and(Wo.High(U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)), 16),
        U32.and(Bool.pick(U32, u, 80, 16), 16), 16,
        high.and16(U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k))), Bool.pick(U32, u, 80, 16)),
        arr.tag.and16(u))
    case Nt.Wd.flat{_, _} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)
    case Nt.Wd.slot{_, _} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)
    case Nt.Wd.raw{_} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)

def word.adc.zero(n: Nat, w: Word(n)) -> {Word.adc(n, w, Word.zero(n), False{}, False{}) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Wd.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, word.adc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      Wd.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, word.adc.zero(p, t))

def u32.add.zero(x: U32) -> {U32.add(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.add(32n, w, Word.zero(32n)), w, word.adc.zero(32n, w))

def add16.bit4.false(b0: Bool, b1: Bool, b2: Bool, b3: Bool, +r: Word(27n)) ->
  {U32.add(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{False{}, r}}}}}}, 16) ==
   U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, r}}}}}} : U32}:
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} False{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} False{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} False{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} True{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} True{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} True{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case False{} True{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} False{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} False{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} False{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} False{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} True{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} True{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} True{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))
    case True{} True{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, z}}}}}}, Word.add(27n, r, Word.zero(27n)), r, word.adc.zero(27n, r))

def high.add16.flags.of(+k: U32, m: Nat, hm: {Nat.is_lt(m, 16n) == True{} : Bool},
  h: Sigma<&2, &2, Word(27n), s => {U32.shln(k, 7n) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}} : U32}>) ->
  {U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, m)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, m)) : U32}:
  match m hm h:
    case 0n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 0n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 0n)) : U32}
      add16.bit4.false(False{}, False{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 0n)))))
    case 1n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 1n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 1n)) : U32}
      add16.bit4.false(True{}, False{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 1n)))))
    case 2n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 2n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 2n)) : U32}
      add16.bit4.false(False{}, True{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 2n)))))
    case 3n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 3n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 3n)) : U32}
      add16.bit4.false(True{}, True{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 3n)))))
    case 4n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 4n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 4n)) : U32}
      add16.bit4.false(False{}, False{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 4n)))))
    case 5n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 5n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 5n)) : U32}
      add16.bit4.false(True{}, False{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 5n)))))
    case 6n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 6n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 6n)) : U32}
      add16.bit4.false(False{}, True{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 6n)))))
    case 7n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 7n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 7n)) : U32}
      add16.bit4.false(True{}, True{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 7n)))))
    case 8n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 8n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 8n)) : U32}
      add16.bit4.false(False{}, False{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 8n)))))
    case 9n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 9n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 9n)) : U32}
      add16.bit4.false(True{}, False{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 9n)))))
    case 10n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 10n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 10n)) : U32}
      add16.bit4.false(False{}, True{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 10n)))))
    case 11n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 11n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 11n)) : U32}
      add16.bit4.false(True{}, True{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 11n)))))
    case 12n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 12n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 12n)) : U32}
      add16.bit4.false(False{}, False{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 12n)))))
    case 13n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 13n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 13n)) : U32}
      add16.bit4.false(True{}, False{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 13n)))))
    case 14n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 14n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 14n)) : U32}
      add16.bit4.false(False{}, True{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 14n)))))
    case 15n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 15n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 15n)) : U32}
      add16.bit4.false(True{}, True{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, 15n)))))
    case 16n+p hf _:
      K.ff({U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, 16n+p)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, 16n+p)) : U32}, lt.zero.false(p, hf))

def high.add16.flags(+k: U32, m: Nat, hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, m)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, m)) : U32}:
  high.add16.flags.of(k, m, hm, u32.shl7.low5(k))

def ptr.high.add.true(n: Re.Nums, t: Nt.Cell, hh: Re.Held(n, t)) ->
  {U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), 16) == Re.Number(n, Cd.Ptr.high(t, True{}, True{})) : U32}:
  match n t hh:
    case Re.Nums{_, +ls} Nt.Cell.ctor{+k, +m} Tuple{_, Tuple{_, hm}}:
      high.add16.flags(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), m, hm)
    case Re.Nums{_, _} Nt.Cell.pair{+q} _:
      high.add16.flags(Wo.Kind.pair(q), 2n, {==})
    case Re.Nums{_, _} Nt.Cell.con{} _:
      high.add16.flags(Wo.Kind.con(), 2n, {==})
    case Re.Nums{_, _} Nt.Cell.fun{} _:
      high.add16.flags(Wo.Kind.fun(), 0n, {==})
    case Re.Nums{_, _} Nt.Cell.exp{} _:
      high.add16.flags(Wo.Kind.exp(), 0n, {==})
    case Re.Nums{_, _} Nt.Cell.frame{} _:
      high.add16.flags(Wo.Kind.frame(), 0n, {==})

def ptr.high.add(+n: Re.Nums, +t: Nt.Cell, d: Bool, hh: Re.Held(n, t)) ->
  {U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), Bool.pick(U32, d, 16, 0)) == Re.Number(n, Cd.Ptr.high(t, d, True{})) : U32}:
  match d:
    case False{}:
      u32.add.zero(Re.Number(n, Cd.Ptr.high(t, False{}, True{})))
    case True{}:
      ptr.high.add.true(n, t, hh)

# 5b. Bitwise acc helpers for Cell.put

def bool.and.assoc.b(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def bool.and.comm.b(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def word.and.assoc(n: Nat, a: Word(n), b: Word(n), c: Word(n)) ->
  {Word.and(n, Word.and(n, a, b), c) == Word.and(n, a, Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +xr} WCon{+y, +yr} WCon{+z, +zr}:
      Wd.con2.eq(p, Bool.and(Bool.and(x, y), z), Bool.and(x, Bool.and(y, z)),
        Word.and(p, Word.and(p, xr, yr), zr), Word.and(p, xr, Word.and(p, yr, zr)),
        bool.and.assoc.b(x, y, z), word.and.assoc(p, xr, yr, zr))

def word.and.comm(n: Nat, a: Word(n), b: Word(n)) -> {Word.and(n, a, b) == Word.and(n, b, a) : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +xr} WCon{+y, +yr}:
      Wd.con2.eq(p, Bool.and(x, y), Bool.and(y, x), Word.and(p, xr, yr), Word.and(p, yr, xr),
        bool.and.comm.b(x, y), word.and.comm(p, xr, yr))

def u32.and.assoc(x: U32, y: U32, z: U32) -> {U32.and(U32.and(x, y), z) == U32.and(x, U32.and(y, z)) : U32}:
  match x y z:
    case U32{a} U32{b} U32{c}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.and(32n, a, b), c), Word.and(32n, a, Word.and(32n, b, c)), word.and.assoc(32n, a, b, c))

def u32.and.comm(x: U32, y: U32) -> {U32.and(x, y) == U32.and(y, x) : U32}:
  match x y:
    case U32{a} U32{b}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, a, b), Word.and(32n, b, a), word.and.comm(32n, a, b))

def and16.pick(ok: Bool, d: Bool) -> {U32.and(Bool.pick(U32, ok, 16, 0), Bool.pick(U32, d, 16, 0)) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}:
  match ok d:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def acc.and.step(+acc: U32, +hi: U32, +ok: Bool, +d: Bool,
  +ha: {U32.and(acc, 16) == Bool.pick(U32, ok, 16, 0) : U32},
  +hb: {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}) ->
  {U32.and(U32.and(acc, hi), 16) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}:
  +e1 : {U32.and(U32.and(acc, hi), 16) == U32.and(U32.and(acc, 16), U32.and(hi, 16)) : U32} =
    Equal.trans(U32, U32.and(U32.and(acc, hi), 16), U32.and(U32.and(acc, hi), U32.and(16, 16)), U32.and(U32.and(acc, 16), U32.and(hi, 16)), {==},
      Equal.trans(U32, U32.and(U32.and(acc, hi), U32.and(16, 16)), U32.and(acc, U32.and(hi, U32.and(16, 16))), U32.and(U32.and(acc, 16), U32.and(hi, 16)),
        u32.and.assoc(acc, hi, U32.and(16, 16)),
        Equal.trans(U32, U32.and(acc, U32.and(hi, U32.and(16, 16))), U32.and(acc, U32.and(16, U32.and(hi, 16))), U32.and(U32.and(acc, 16), U32.and(hi, 16)),
          Equal.cong(U32, U32, z => U32.and(acc, z), U32.and(hi, U32.and(16, 16)), U32.and(16, U32.and(hi, 16)),
            Equal.trans(U32, U32.and(hi, U32.and(16, 16)), U32.and(U32.and(hi, 16), 16), U32.and(16, U32.and(hi, 16)),
              Equal.sym(U32, U32.and(U32.and(hi, 16), 16), U32.and(hi, U32.and(16, 16)), u32.and.assoc(hi, 16, 16)),
              u32.and.comm(U32.and(hi, 16), 16))),
          Equal.sym(U32, U32.and(U32.and(acc, 16), U32.and(hi, 16)), U32.and(acc, U32.and(16, U32.and(hi, 16))), u32.and.assoc(acc, 16, U32.and(hi, 16))))))
  %Equal.sym(U32, U32.and(U32.and(acc, hi), 16), U32.and(U32.and(acc, 16), U32.and(hi, 16)), e1) : {_ == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}
  %Equal.sym(U32, U32.and(acc, 16), Bool.pick(U32, ok, 16, 0), ha) : {U32.and(_, U32.and(hi, 16)) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}
  %Equal.sym(U32, U32.and(hi, 16), Bool.pick(U32, d, 16, 0), hb) : {U32.and(Bool.pick(U32, ok, 16, 0), _) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}
  and16.pick(ok, d)

def u32.and.zero(x: U32) -> {U32.and(x, 0) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, z => U32{z}, Word.and(32n, w, Word.zero(32n)), Word.zero(32n), Wd.and.zero(32n, w))

# 5c. Single-word write to buffer 0 word 16 (Reg.hp low half) for Ma.Op.new

def low8.u(+a: Nat) -> {Cd.Low8(a) == Gr.U(Q.times2(3n, a)) : U32}:
  Equal.trans(U32, Cd.Low8(a), U32.from_nat(Q.times2(3n, a)), Gr.U(Q.times2(3n, a)), Q.u32.shl(3n, a), N.u32.from(Q.times2(3n, a)))

def times2_3.add(+a: Nat, +b: Nat) -> {Nat.add(Q.times2(3n, a), Q.times2(3n, b)) == Q.times2(3n, Nat.add(b, a)) : Nat}:
  %Q.times2.out(2n, a) : {Nat.add(_, Q.times2(3n, b)) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(1n, a) : {Nat.add(Nat.double(_), Q.times2(3n, b)) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(0n, a) : {Nat.add(Nat.double(Nat.double(_)), Q.times2(3n, b)) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(2n, b) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), _) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(1n, b) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(_)) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(0n, b) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(_))) == Q.times2(3n, Nat.add(b, a)) : Nat}
  %Q.times2.out(2n, Nat.add(b, a)) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))) == _ : Nat}
  %Q.times2.out(1n, Nat.add(b, a)) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))) == Nat.double(_) : Nat}
  %Q.times2.out(0n, Nat.add(b, a)) : {Nat.add(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))) == Nat.double(Nat.double(_)) : Nat}
  Li.eq([a, b], [], Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{1n}}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}}}, Unit{}, {==}, {==})

def low8.add(+a: Nat, +b: Nat) -> {U32.add(Cd.Low8(a), Cd.Low8(b)) == Cd.Low8(Nat.add(b, a)) : U32}:
  Equal.trans(U32, U32.add(Cd.Low8(a), Cd.Low8(b)), U32.add(Gr.U(Q.times2(3n, a)), Gr.U(Q.times2(3n, b))), Cd.Low8(Nat.add(b, a)),
    Equal.trans(U32, U32.add(Cd.Low8(a), Cd.Low8(b)), U32.add(Gr.U(Q.times2(3n, a)), Cd.Low8(b)), U32.add(Gr.U(Q.times2(3n, a)), Gr.U(Q.times2(3n, b))),
      Equal.cong(U32, U32, z => U32.add(z, Cd.Low8(b)), Cd.Low8(a), Gr.U(Q.times2(3n, a)), low8.u(a)),
      Equal.cong(U32, U32, z => U32.add(Gr.U(Q.times2(3n, a)), z), Cd.Low8(b), Gr.U(Q.times2(3n, b)), low8.u(b))),
    Equal.trans(U32, U32.add(Gr.U(Q.times2(3n, a)), Gr.U(Q.times2(3n, b))), Gr.U(Nat.add(Q.times2(3n, a), Q.times2(3n, b))), Cd.Low8(Nat.add(b, a)),
      Gr.eq([Q.times2(3n, a), Q.times2(3n, b)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==}),
      Equal.trans(U32, Gr.U(Nat.add(Q.times2(3n, a), Q.times2(3n, b))), Gr.U(Q.times2(3n, Nat.add(b, a))), Cd.Low8(Nat.add(b, a)),
        Equal.cong(Nat, U32, k => Gr.U(k), Nat.add(Q.times2(3n, a), Q.times2(3n, b)), Q.times2(3n, Nat.add(b, a)), times2_3.add(a, b)),
        Equal.sym(U32, Cd.Low8(Nat.add(b, a)), Gr.U(Q.times2(3n, Nat.add(b, a))), low8.u(Nat.add(b, a))))))

def words.write.ctl16.above(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +v: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hf: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, ws), i)) == True{} : Bool},
  +hgt: Li.Le(9n, i), h: St.Words(ws, n, m, 0, i)) -> St.Words(ws, n, m2, 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, Tuple{rlo, rhi}}}}, more}:
      +hfi = N.fits.le(31n, i, 1n+Nat.add(List.length(&2, Nt.Wd, rest), i),
        Li.le([i, List.length(&2, Nt.Wd, rest)], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Unit{}, {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, 8n), Nat.is_eq(8n, i), False{}, Q.neq.sym(i, 8n), K.lt.ne(8n, i, K.le.lt(8n, i, hgt)))
      +hf2 = {(%Equal.sym(Nat, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i), 1n+Nat.add(List.length(&2, Nt.Wd, rest), i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : {N.fits(31n, _) == True{} : Bool}; hf) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, rest), 1n+i)) == True{} : Bool}}
      ((lo, (hi, (hr,
         (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(i)), Me.Read(m, 0, St.At(i)), Some{lo},
            W.other(m, 0, 16, v, m2, 0, St.At(i), w, St.apart.at.ll(0, 8n, i, {==}, hfi, hne)), rlo),
          Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(i), 1)), Me.Read(m, 0, U32.add(St.At(i), 1)), Some{hi},
            W.other(m, 0, 16, v, m2, 0, U32.add(St.At(i), 1), w, St.apart.at.lh(0, 8n, i, {==}, hfi)), rhi))))),
       words.write.ctl16.above(rest, m, v, m2, n, 1n+i, w, hf2,
         Li.le([i], [Li.Two{Li.E.k{9n}, Li.E.v{0n}}], Li.E.k{9n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (hgt, Unit{}), {==}), more))

def counts.write.ctl16(+m: Mm.Buffers, +v: U32, +m2: Mm.Buffers, +b: U32, +j: Nat, +pg: Nat,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hj: {N.fits(31n, 1n+j) == True{} : Bool}, +hgt: Li.Le(9n, j), h: St.Counts(m, b, j, pg)) ->
  St.Counts(m2, b, j, pg):
  (+q, (le, (lt, (sz, ((rp0, rp1), (rq0, rq1)))))) = h
  +hj0 = N.fits.le(31n, j, 1n+j, Li.le([j], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hj)
  +ne0 = Equal.trans(Bool, Nat.is_eq(j, 8n), Nat.is_eq(8n, j), False{}, Q.neq.sym(j, 8n), K.lt.ne(8n, j, K.le.lt(8n, j, hgt)))
  +ne1 = Equal.trans(Bool, Nat.is_eq(1n+j, 8n), Nat.is_eq(8n, 1n+j), False{}, Q.neq.sym(1n+j, 8n),
    K.lt.ne(8n, 1n+j, K.le.lt(8n, 1n+j, Li.le([j], [Li.Two{Li.E.k{9n}, Li.E.v{0n}}], Li.E.k{9n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, (hgt, Unit{}), {==}))))
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(m, 0, 16, v, m2, b, w), sz),
    ((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(j)), Me.Read(m, 0, St.At(j)), Some{U32.from_nat(pg)}, W.other(m, 0, 16, v, m2, 0, St.At(j), w, St.apart.at.ll(0, 8n, j, {==}, hj0, ne0)), rp0),
      Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(j), 1)), Me.Read(m, 0, U32.add(St.At(j), 1)), Some{0}, W.other(m, 0, 16, v, m2, 0, U32.add(St.At(j), 1), w, St.apart.at.lh(0, 8n, j, {==}, hj0)), rp1)),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(1n+j)), Me.Read(m, 0, St.At(1n+j)), Some{U32.from_nat(q)}, W.other(m, 0, 16, v, m2, 0, St.At(1n+j), w, St.apart.at.ll(0, 8n, 1n+j, {==}, hj, ne1)), rq0),
      Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(1n+j), 1)), Me.Read(m, 0, U32.add(St.At(1n+j), 1)), Some{0}, W.other(m, 0, 16, v, m2, 0, U32.add(St.At(1n+j), 1), w, St.apart.at.lh(0, 8n, 1n+j, {==}, hj)), rq1)))))))

def calls.write.ctl16(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +v: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hr: Fr.Room(m, top),
  +hsp: Li.Le(List.length(&2, Fr.Saved, cs), 16n), h: Fr.Calls(cs, n, top, m)) -> Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{Tuple{hh0, hh1}, hw}}, more}:
      +d = List.length(&2, Fr.Saved, rest)
      +hd32 = Li.le([d, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (hsp, Unit{}), {==})
      +hd = Fr.room.fits(m, top, Nat.add(32n, d), hr, hd32)
      +hne = Equal.trans(Bool, Nat.is_eq(Nat.add(32n, d), 8n), Nat.is_eq(8n, Nat.add(32n, d)), False{}, Q.neq.sym(Nat.add(32n, d), 8n),
        K.lt.ne(8n, Nat.add(32n, d), K.le.lt(8n, Nat.add(32n, d), Li.le([d], [], Li.E.k{9n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Unit{}, {==}))))
      +hfp9 = Li.le([Fr.Fp(d, top, bank)], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{9n}, Li.E.v{0n}, (Fr.fp.ge64(d, top, bank), Unit{}), {==})
      +hend = Li.le([List.length(&2, Nt.Wd, ws), top, Fr.Fp(d, top, bank), Nat.mul(1n+d, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
        [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
        Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hwle, (Fr.fp.end(d, top, bank), (Fr.mul.le.l(1n+d, 16n, Nat.double(top), hsp), Unit{}))), {==})
      +hff = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fr.Fp(d, top, bank)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
      ((hwle,
        ((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(32n, d))), Me.Read(m, 0, St.At(Nat.add(32n, d))), Some{pc},
            W.other(m, 0, 16, v, m2, 0, St.At(Nat.add(32n, d)), w, St.apart.at.ll(0, 8n, Nat.add(32n, d), {==}, hd, hne)), hh0),
          Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(Nat.add(32n, d)), 1)), Me.Read(m, 0, U32.add(St.At(Nat.add(32n, d)), 1)), Some{U32.from_nat(Fr.Fp(d, top, bank))},
            W.other(m, 0, 16, v, m2, 0, U32.add(St.At(Nat.add(32n, d)), 1), w, St.apart.at.lh(0, 8n, Nat.add(32n, d), {==}, hd)), hh1)),
         words.write.ctl16.above(ws, m, v, m2, n, Fr.Fp(d, top, bank), w, hff, hfp9, hw))),
       calls.write.ctl16(rest, n, top, m, v, m2, w, hr,
         Li.le([d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==}), more))

def adr.is.zero.hi.of(n: Re.Nums, +a: Nat,
  efit: {Nt.Nat.fits(a) == True{} : Bool}, eshr: {U32.shrn(U32.from_nat(a), 29n) == 0 : U32}) ->
  Re.Is(n, Nt.Wd.adr{a}, Cd.Low8(a), 0):
  match n:
    case Re.Nums{_, _}:
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.adr{a}), Nt.Nat.fits(a), True{}, efit), Unit{}),
       ({==}, Equal.sym(U32, U32.shrn(U32.from_nat(a), 29n), 0, eshr)))

def adr.is.zero.hi(+n: Re.Nums, +a: Nat, +hf8: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}) ->
  Re.Is(n, Nt.Wd.adr{a}, Cd.Low8(a), 0):
  +fa : {N.fits(32n, a) == True{} : Bool} = Ei.small.fits(a, hf8)
  +efit : {Nt.Nat.fits(a) == True{} : Bool} = Equal.trans(Bool, Nt.Nat.fits(a), N.fits(32n, a), True{}, Rf.fits.u32.nat(a), fa)
  +eshr : {U32.shrn(U32.from_nat(a), 29n) == 0 : U32} =
    K.p2.fst({U32.shrn(Su.U(a), 29n) == 0 : U32}, {U32.shln(Su.U(a), 3n) == Su.U(Q.times2(3n, a)) : U32}, Ei.small(a, hf8))
  adr.is.zero.hi.of(n, a, efit, eshr)

def adr.hi.zero(n: Re.Nums, +h: Nat, +lo0: U32, +hi0: U32, +hf8_1: {N.fits(32n, Q.times2(3n, h)) == True{} : Bool},
  rh0: Re.Is(n, Nt.Wd.adr{h}, lo0, hi0)) -> {hi0 == 0 : U32}:
  match n rh0:
    case Re.Nums{_, _} Tuple{_, Tuple{_, ehi}}:
      Equal.trans(U32, hi0, U32.shrn(U32.from_nat(h), 29n), 0, ehi,
        K.p2.fst({U32.shrn(Su.U(h), 29n) == 0 : U32}, {U32.shln(Su.U(h), 3n) == Su.U(Q.times2(3n, h)) : U32}, Ei.small(h, hf8_1)))

def inv.write.hp(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +h2: Nat,
  +hw: {Me.Write(m, 0, 16, Cd.Low8(h2)) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hf8_1: {N.fits(32n, Q.times2(3n, h)) == True{} : Bool},
  +hf8_2: {N.fits(32n, Q.times2(3n, h2)) == True{} : Bool},
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2):
  ((bg, (r0, (r1, r4))), (+hroom, (((((+lo0, (+hi0, (rh0, (_, rhi0)))), hgs_r)), (hmem, (hcnt, harr))), (hvs_w, hcalls)))) = hinv
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hcalm2 : Aw.Calm(m2, two) =
    (Lo.big.move(m, m2, bg, W.size(m, 0, 16, Cd.Low8(h2), m2, 0, hw)),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 0, hw, {==}), r0),
      (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 1, hw, {==}), r1),
       Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, 4), Me.Read(m, 3, 4), Some{two}, W.other(m, 0, 16, Cd.Low8(h2), m2, 3, 4, hw, {==}), r4))))
  +hroom2 = Fr.room.move(m, m2, top, W.size(m, 0, 16, Cd.Low8(h2), m2, 0, hw), hroom)
  +ehi0 = adr.hi.zero(n, h, lo0, hi0, hf8_1, rh0)
  +rhi2 : {Me.Read(m2, 0, 17) == Some{0} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 17), Me.Read(m, 0, 17), Some{0},
      W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 17, hw, {==}),
      (%ehi0 : {Me.Read(m, 0, 17) == Some{_} : Maybe<&2, U32>}; rhi0))
  +hf_gsr = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, gs_rest), 9n), 16n,
    Li.le([List.length(&2, Nt.Wd, gs_rest)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{9n}}, Li.E.k{16n}, (hgs, Unit{}), {==}), {==})
  +hgs2 : St.Words(Con{Nt.Wd.adr{h2}, gs_rest}, n, m2, 0, 8n) =
    ((Cd.Low8(h2), (0, (adr.is.zero.hi(n, h2, hf8_2), (W.there(m, 0, 16, Cd.Low8(h2), m2, hw), rhi2)))),
     words.write.ctl16.above(gs_rest, m, Cd.Low8(h2), m2, n, 9n, hw, hf_gsr, K.le.refl(9n), hgs_r))
  +harr2 : St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m2) =
    St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
      +fws => fa => words.write.buf(fws, m, 0, 16, Cd.Low8(h2), m2, n, 2, 0n, hw, {==}, fa),
      +fpg => fc => counts.write.ctl16(m, Cd.Low8(h2), m2, 2, 18n, fpg, hw, {==}, {==}, fc))
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hfp_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hroom))
  +hfp9 = Li.le([fp], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{9n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  (hcalm2,
   (hroom2,
    ((hgs2,
      (words.write.buf(ws, m, 0, 16, Cd.Low8(h2), m2, n, 1, 0n, hw, {==}, hmem),
       (counts.write.ctl16(m, Cd.Low8(h2), m2, 1, 16n, pg, hw, {==}, {==}, hcnt),
        harr2))),
     (words.write.ctl16.above(vs, m, Cd.Low8(h2), m2, n, fp, hw, hfp_fit, hfp9, hvs_w),
      calls.write.ctl16(cs, n, top, m, Cd.Low8(h2), m2, hw, hroom, hsp16, hcalls)))))

# 5d. Helper: Wds.set length fits in 31 bits, hp read from Inv, Wds.set commutation

def wds.set.len.le(ws: List<&2, Nt.Wd>, k: Nat, +w: Nt.Wd, +bound: Nat,
  hws: Li.Le(List.length(&2, Nt.Wd, ws), bound), hk: Li.Le(1n+k, bound)) ->
  Li.Le(List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)), bound):
  match ws k bound hws hk:
    case Nil{} 0n 1n+b _ _:
      Li.le([b], [], Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})
    case Nil{} 0n 0n _ h0:
      h0
    case Nil{} 1n+p 1n+b _ h0:
      wds.set.len.le(Nil{}, p, w, b, Li.le([b], [], Li.E.k{0n}, Li.E.v{0n}, Unit{}, {==}), h0)
    case Nil{} 1n+p 0n _ h0:
      h0
    case Con{_, rest} 0n 1n+b h0 _:
      h0
    case Con{_, _} 0n 0n h0 _:
      h0
    case Con{_, rest} 1n+p 1n+b h0 h1:
      wds.set.len.le(rest, p, w, b, h0, h1)
    case Con{_, _} 1n+p 0n h0 _:
      h0

def le.of.lt.false(a: Nat, b: Nat, hf: {Nat.is_lt(a, b) == False{} : Bool}) -> Li.Le(b, a):
  match a b hf:
    case _ 0n _:
      {==}
    case 0n 1n+_ h0:
      K.ft({False{} == True{} : Bool}, h0)
    case 1n+p 1n+q h0:
      le.of.lt.false(p, q, h0)

def wds.set.fits31.if(lt: Bool, +ws: List<&2, Nt.Wd>, +k: Nat, +w: Nt.Wd, +q: Nat,
  +hk: Li.Le(1n+k, Q.times2(13n, q)),
  +f31q: {N.fits(31n, Q.times2(13n, q)) == True{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  elt: {Nat.is_lt(List.length(&2, Nt.Wd, ws), Q.times2(13n, q)) == lt : Bool}) ->
  {N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w))) == True{} : Bool}:
  match lt elt:
    case True{} ht:
      +hle_ws = Li.le([List.length(&2, Nt.Wd, ws), Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (K.lt.le(List.length(&2, Nt.Wd, ws), Q.times2(13n, q), ht), Unit{}), {==})
      N.fits.le(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)), Q.times2(13n, q),
        wds.set.len.le(ws, k, w, Q.times2(13n, q), hle_ws, hk), f31q)
    case False{} hf:
      +hq_ws = le.of.lt.false(List.length(&2, Nt.Wd, ws), Q.times2(13n, q), hf)
      N.fits.le(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)), List.length(&2, Nt.Wd, ws),
        wds.set.len.le(ws, k, w, List.length(&2, Nt.Wd, ws), K.le.refl(List.length(&2, Nt.Wd, ws)), K.le.trans(1n+k, Q.times2(13n, q), List.length(&2, Nt.Wd, ws), hk, hq_ws)), hws)

def wds.set.fits31(+ws: List<&2, Nt.Wd>, +k: Nat, +w: Nt.Wd, +q: Nat,
  +fq: {N.fits(16n, q) == True{} : Bool}, +hk: Li.Le(1n+k, Q.times2(13n, q)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w))) == True{} : Bool}:
  +f31q = {N.fits.more(29n, 2n, Q.times2(13n, q), Fr.fits.times2(13n, 16n, q, fq)) : {N.fits(31n, Q.times2(13n, q)) == True{} : Bool}}
  wds.set.fits31.if(Nat.is_lt(List.length(&2, Nt.Wd, ws), Q.times2(13n, q)), ws, k, w, q, hk, f31q, hws, {==})

def hp.read.of(n: Re.Nums, +h: Nat, +lo: U32, +hi: U32, +m: Mm.Buffers,
  hr: Re.Is(n, Nt.Wd.adr{h}, lo, hi), rlo: F.At(m, 0, 16, lo)) -> F.At(m, 0, 16, Cd.Low8(h)):
  match n hr:
    case Re.Nums{_, _} Tuple{_, Tuple{elo, _}}:
      (%elo : F.At(m, 0, 16, _); rlo)

def hp.read(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m)) ->
  F.At(m, 0, 16, Cd.Low8(h)):
  (_, (_, ((((+lo, (+hi0, (hr, (rlo, _)))), _), _), _))) = hi
  hp.read.of(n, h, lo, hi0, m, hr, rlo)

def wds.set.comm.succ(ws: List<&2, Nt.Wd>, h: Nat, +wx: Nt.Wd, +wy: Nt.Wd) ->
  {Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx) == Nt.Wds.set(Nt.Wds.set(ws, h, wx), 1n+h, wy) : List<&2, Nt.Wd>}:
  match ws h:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+p:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, r => Con{Nt.Wd.raw{Nil{}}, r},
        Nt.Wds.set(Nt.Wds.set(Nil{}, 1n+p, wy), p, wx), Nt.Wds.set(Nt.Wds.set(Nil{}, p, wx), 1n+p, wy),
        wds.set.comm.succ(Nil{}, p, wx, wy))
    case Con{_, _} 0n:
      {==}
    case Con{z, rest} 1n+p:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, r => Con{z, r},
        Nt.Wds.set(Nt.Wds.set(rest, 1n+p, wy), p, wx), Nt.Wds.set(Nt.Wds.set(rest, p, wx), 1n+p, wy),
        wds.set.comm.succ(rest, p, wx, wy))

def at.succ(+k: Nat) -> {U32.add(St.At(k), 2) == St.At(1n+k) : U32}:
  Equal.trans(U32, U32.add(St.At(k), 2), U32.add(Gr.U(Nat.double(k)), Gr.U(2n)), St.At(1n+k),
    Equal.cong(U32, U32, z => U32.add(z, 2), St.At(k), Gr.U(Nat.double(k)), St.at.u(k)),
    Equal.trans(U32, U32.add(Gr.U(Nat.double(k)), Gr.U(2n)), Gr.U(Nat.double(1n+k)), St.At(1n+k),
      Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.n{Li.E.k{2n}}}, Gr.G.n{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, {==}),
      Equal.sym(U32, St.At(1n+k), Gr.U(Nat.double(1n+k)), St.at.u(1n+k))))

def ge2.ne1(+k: Nat, hge: Li.Le(2n, k)) -> {Nat.is_eq(k, 1n) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(k, 1n), Nat.is_eq(1n, k), False{}, Q.neq.sym(k, 1n), K.lt.ne(1n, k, K.le.lt(1n, k, hge)))

# 5e. Single-instruction lemmas: Ma.Op.cell (59), Ma.Op.cell_two (60), Ma.Op.new (49)

def wds.set.fits31.inv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +ws0: List<&2, Nt.Wd>, +k: Nat, +w: Nt.Wd,
  +hb: Li.Le(1n+k, Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws0)) == True{} : Bool},
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  {N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws0, k, w))) == True{} : Bool}:
  ((_, (_, ((_, (_, ((+q, (hle_pq, (hlt_q, _))), _))), _))), _) = hi5
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+k, Q.times2(13n, q)) =
    K.le.trans(1n+k, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  wds.set.fits31(ws0, k, w, q, fq, hle_q, hws)

type StepA6 is Data:
  StepA6.low{ws: List<&2, Lo.Low>, m1: Mm.Buffers}
  StepA6.buf0{m1: Mm.Buffers}

def SameAbove6.go(ss: List<&2, StepA6>, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      {m == m2 : Mm.Buffers}
    case Con{StepA6.low{ws, +m1}, rest}:
      K.P2(Lo.Lows(ws, m, m1), SameAbove6.go(rest, m1, m2))
    case Con{StepA6.buf0{+m1}, rest}:
      K.P2({Mm.Buffers.at(m1, 0) == Mm.Buffers.at(m, 0) : Maybe<&2, Mm.Buffer>}, SameAbove6.go(rest, m1, m2))

def SameAbove6(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, List<&2, StepA6>, ss => SameAbove6.go(ss, m, m2)>

def same_above6.refl(+m: Mm.Buffers) -> SameAbove6(m, m):
  (Nil{}, {==})

def same_above6.app(ss1: List<&2, StepA6>, +ss2: List<&2, StepA6>, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameAbove6.go(ss1, m, m1), h2: SameAbove6.go(ss2, m1, m2)) -> SameAbove6.go(List.append(&2, StepA6, ss1, ss2), m, m2):
  match ss1 h1:
    case Nil{} e:
      %Equal.sym(Mm.Buffers, m, m1, e) : SameAbove6.go(ss2, _, m2)
      h2
    case Con{StepA6.low{ws, +ma}, rest} Tuple{l, more}:
      (l, same_above6.app(rest, ss2, ma, m1, m2, more, h2))
    case Con{StepA6.buf0{+ma}, rest} Tuple{e, more}:
      (e, same_above6.app(rest, ss2, ma, m1, m2, more, h2))

def same_above6.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameAbove6(m, m1), h2: SameAbove6(m1, m2)) -> SameAbove6(m, m2):
  (+ss1, g1) = h1
  (+ss2, g2) = h2
  (List.append(&2, StepA6, ss1, ss2), same_above6.app(ss1, ss2, m, m1, m2, g1, g2))

def same_above6.low(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(ws, m, m2)) -> SameAbove6(m, m2):
  ([StepA6.low{ws, m2}], (l, {==}))

def same_above6.put.buf1(+m: Mm.Buffers, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, 1, j, l0, h0, m2)) -> SameAbove6(m, m2):
  ([StepA6.buf0{m2}], (same.buf.put(m, 1, j, l0, h0, m2, 0, p, {==}), {==}))

def read.of.buf0(+m: Mm.Buffers, +m1: Mm.Buffers, +j: U32,
  e: {Mm.Buffers.at(m1, 0) == Mm.Buffers.at(m, 0) : Maybe<&2, Mm.Buffer>}) ->
  {Me.Read(m1, 0, j) == Me.Read(m, 0, j) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, mb => Maybe.bind(&2, Mm.Buffer, U32, mb, c => Me.Read.of(c, j)),
    Mm.Buffers.at(m1, 0), Mm.Buffers.at(m, 0), e)

def same_above6.read.go(ss: List<&2, StepA6>, +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  +hf: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k),
  h: SameAbove6.go(ss, m, m2)) ->
  K.P2({Me.Read(m2, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>},
       {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}):
  match ss h:
    case Nil{} e:
      %e : K.P2({Me.Read(_, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(_, 0, U32.add(St.At(k), 1)) == Me.Read(m, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>})
      ({==}, {==})
    case Con{StepA6.low{+ws, +m1}, rest} Tuple{+l, more}:
      +pr = same_above6.read.go(rest, m1, m2, k, hf, hge, more)
      (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(k)), Me.Read(m1, 0, St.At(k)), Me.Read(m, 0, St.At(k)),
         K.p2.fst({Me.Read(m2, 0, St.At(k)) == Me.Read(m1, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m1, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr),
         Lo.other(ws, m, m1, 0, St.At(k), l, St.at.far.lo(k, hf, hge))),
       Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(k), 1)), Me.Read(m1, 0, U32.add(St.At(k), 1)), Me.Read(m, 0, U32.add(St.At(k), 1)),
         K.p2.snd({Me.Read(m2, 0, St.At(k)) == Me.Read(m1, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m1, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr),
         Lo.other(ws, m, m1, 0, U32.add(St.At(k), 1), l, St.at.far.hi(k, hf, hge))))
    case Con{StepA6.buf0{+m1}, rest} Tuple{+e, more}:
      +pr = same_above6.read.go(rest, m1, m2, k, hf, hge, more)
      (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(k)), Me.Read(m1, 0, St.At(k)), Me.Read(m, 0, St.At(k)),
         K.p2.fst({Me.Read(m2, 0, St.At(k)) == Me.Read(m1, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m1, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr),
         read.of.buf0(m, m1, St.At(k), e)),
       Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, U32.add(St.At(k), 1)), Me.Read(m1, 0, U32.add(St.At(k), 1)), Me.Read(m, 0, U32.add(St.At(k), 1)),
         K.p2.snd({Me.Read(m2, 0, St.At(k)) == Me.Read(m1, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m1, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}, pr),
         read.of.buf0(m, m1, U32.add(St.At(k), 1), e)))

def same_above6.read(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  +hf: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k),
  h: SameAbove6(m, m2)) ->
  K.P2({Me.Read(m2, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>},
       {Me.Read(m2, 0, U32.add(St.At(k), 1)) == Me.Read(m, 0, U32.add(St.At(k), 1)) : Maybe<&2, U32>}):
  (+ss, g) = h
  same_above6.read.go(ss, m, m2, k, hf, hge, g)

def StepTo0(+max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  -c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Type:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &1, Nat, k => Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(L.Le(k, max_k),
      P2T(Bl.Same3(m, m3),
        P2T(SameMem(m, m3),
          P2T(SameAbove6(m, m3),
            P2T(Inv5(n, top, two, s2, vs2, cs, bank, m3),
              Aw.At(Md.Steps(k, c, most), m3, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs, xs, qs))))))>>

def step.to0.drop(+max_k: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  st: StepTo0(max_k, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most)) ->
  StepTo(max_k, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+k, (+m3, (hk, (s3, (sm, (_, (hi5, at))))))) = st
  (k, (m3, (hk, (s3, (sm, (hi5, at))))))

def wake.turn0.fin(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m1), sm_1: SameMem(m, m1), sa6_1: SameAbove6(m, m1),
  hup: Aw.Up(Md.Steps(k, c, most), m1, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  res: Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(SameAbove6(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2)))))>) ->
  StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+m2, (+s3_2, (sm_2, (sa6_2, (hi2, turn))))) = res
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m1, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc2, m2, b, ts, gs, xs, qs, most, hup, turn)
  (1n+k, (m2,
    (hk,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (same_above6.trans(m, m1, m2, sa6_1, sa6_2),
        (hi2,
         %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
           Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs, xs, qs);
         at2)))))))

def wake.turn0.go(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  wk: Hs.Woke5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(SameAbove6(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2)))))>) ->
  StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+k, (+m1, (+ws1, (+left, (+b, (+ts, (+hk, (+lw, (calm1, (r5_1, hup)))))))))) = wk
  +s3_1 = Bl.same3.low(ws1, m, m1, lw)
  +sm_1 = same.mem.low(ws1, m, m1, lw)
  +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws1, m, m1, lw, hgs, hvs, hsp, calm1, hi)
  wake.turn0.fin(n, top, two, s2, vs2, cs, bank, c, k, m, m1, pc, acc, pc2, acc2, left, b, ts, gs, xs, qs, most, hk, s3_1, sm_1, same_above6.low(ws1, m, m1, lw), hup,
    body(m1)(ws1)(lw)((hi1, r5_1)))

def wake.turn0(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(SameAbove6(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, pc2, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc2, m2)))))>) ->
  StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+hi, r5) = hi5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  wake.turn0.go(n, top, two, s, vs, s2, vs2, cs, bank, c, m, pc, acc, pc2, acc2, gs, xs, qs, most, hgs, hvs, hsp, hi,
    Hs.wake5(c, m, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most,
      inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat), body)

def cell.body.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh),
  can: W.Can.two(m1, 1, St.At(Nat.add(i, h)), lo, hi)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameMem(m1, m2),
        P2T(SameAbove6(m1, m2),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, hi), m2)))))>:
  (+m2, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +b = Nat.add(i, h)
  +hp_ch : {T.Puts(m1, 1, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, lo, hi) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp)
  (m2,
    (Bl.same3.put(m1, 1, St.At(b), lo, hi, m2, hp, {==}),
     (same.mem.put(m1, 1, St.At(b), lo, hi, m2, hp, {==}),
      (same_above6.put.buf1(m1, St.At(b), lo, hi, m2, hp),
       ((inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m2, b, w, lo, hi, hp, hb, hne1, hws, hr, hi1),
         r5.put.buf(m1, 1, St.At(b), lo, hi, m2, hp, {==}, r5_1)),
        D.none(59, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), lo, hi, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, hi), U32.from_nat(i), lo, hi, fp, m2,
          ins, Ch.cell(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), lo, hi, yl, yh, m1, Cd.Low8(h), m2, hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), hp_ch), ({==}, {==})))))))

def cell.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameMem(m1, m2),
        P2T(SameAbove6(m1, m2),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, hi), m2)))))>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +b = Nat.add(i, h)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hf8 = le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hle_q, Unit{}), {==}))
  +eaddr : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%K.add.comm(h, i) : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32}; Rf.cell.addr(h, i, hf8))
  +hne1 = ge2.ne1(b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h2, Unit{}), {==}))
  cell.body.of(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, hb, hne1, eaddr, hws, hr, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, lo, hi, hsz, fq, hle_q))

def cell.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2),
      P2T(SameMem(m1, m2),
        P2T(SameAbove6(m1, m2),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, hi), m2)))))>:
  (+hi1, r5_1) = hi5
  cell.body.cnt(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, h2, hb, hws, hr, hi1, r5_1, ins,
    inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1))

# LAW: Ma.Op.cell writes w to cell slot h + i and updates acc := acc & hi in <= 2 steps
def cell.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr: Re.Is(n, w, lo, hi),
  +hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh)) ->
  P2T({N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, Nat.add(i, h), w))) == True{} : Bool},
      StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most)):
  (wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, Nat.add(i, h), w, hb, hws, hi5),
   wake.turn0(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
     Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most,
     hgs, hvs, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
       cell.body(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, m1, pc, acc, h2, hb, hws, hr, hi1, fins(m1)(ws1)(lw))))

def cell_two.body.of2(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hb1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool}, +hne2: {Nat.is_eq(1n+Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +eaddr2: {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+Nat.add(i, h)) : U32},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hws2: {N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, Nat.add(i, h), w1))) == True{} : Bool},
  +hp1: W.Put(m1, 1, St.At(Nat.add(i, h)), l1, h1, m2),
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  can2: W.Can.two(m2, 1, St.At(1n+Nat.add(i, h)), l2, h2w)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(SameAbove6(m1, m3),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+m3, +hp2) = can2
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = U32.from_nat(Fr.Fp(sp, top, bank))
  +alt = U32.from_nat(Fr.Alt(sp, top, bank))
  +b = Nat.add(i, h)
  +hi2 = inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m2, b, w1, l1, h1, hp1, hb1, hne1, hws, hr1, hi1)
  +r5_2 = r5.put.buf(m1, 1, St.At(b), l1, h1, m2, hp1, {==}, r5_1)
  +hi3 = inv.put.mem.any(n, top, two, Nt.Wds.set(ws, b, w1), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m2, m3, 1n+b, w2, l2, h2w, hp2, hb2, hne2, hws2, hr2, hi2)
  +r5_3 = r5.put.buf(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==}, r5_2)
  +hp1_ch : {T.Puts(m1, 1, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr) : {T.Puts(m1, 1, _, l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp1)
  +hp2_ch : {T.Puts(m2, 1, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), l2, h2w) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), St.At(1n+b), eaddr2) : {T.Puts(m2, 1, _, l2, h2w) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp2)
  (m3,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3),
       Bl.same3.put(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==}), Bl.same3.put(m1, 1, St.At(b), l1, h1, m2, hp1, {==})),
     (same.mem.trans(m1, m2, m3, same.mem.put(m1, 1, St.At(b), l1, h1, m2, hp1, {==}), same.mem.put(m2, 1, St.At(1n+b), l2, h2w, m3, hp2, {==})),
      (same_above6.trans(m1, m2, m3, same_above6.put.buf1(m1, St.At(b), l1, h1, m2, hp1), same_above6.put.buf1(m2, St.At(1n+b), l2, h2w, m3, hp2)),
       ((hi3, r5_3),
        D.none(60, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), l1, h1, l2, h2w, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, U32.and(h1, h2w)), U32.from_nat(i), l1, h1, fp, m3,
          ins, Ch.cell_two(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), l1, h1, l2, h2w, m1, Cd.Low8(h), m2, m3, hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1), hp1_ch, hp2_ch), ({==}, {==})))))))

def cell_two.body.of1(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +q: Nat, +hsz: {W.Size(m1, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool},
  +hb1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hle_q1: Li.Le(1n+Nat.add(i, h), Q.times2(13n, q)), +hle_q2: Li.Le(1n+(1n+Nat.add(i, h)), Q.times2(13n, q)),
  +hne1: {Nat.is_eq(Nat.add(i, h), 1n) == False{} : Bool}, +hne2: {Nat.is_eq(1n+Nat.add(i, h), 1n) == False{} : Bool},
  +eaddr: {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(Nat.add(i, h)) : U32},
  +eaddr2: {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+Nat.add(i, h)) : U32},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  can1: W.Can.two(m1, 1, St.At(Nat.add(i, h)), l1, h1)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(SameAbove6(m1, m3),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+m2, +hp1) = can1
  +b = Nat.add(i, h)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m1, 1, St.At(b), l1, h1, m2, 1, hp1), hsz)
  +hws2 = wds.set.fits31(ws, b, w1, q, fq, hle_q1, hws)
  cell_two.body.of2(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, m2, pc, acc,
    hb1, hb2, hne1, hne2, eaddr, eaddr2, hws, hws2, hp1, hr1, hr2, hi1, r5_1, ins,
    Rf.buf.can(m2, 1, q, 1n+b, l2, h2w, hsz2, fq, hle_q2))

def cell_two.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(SameAbove6(m1, m3),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+q, (hle_pq, (hlt_q, (+hsz, _)))) = hcnt
  +b = Nat.add(i, h)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hb1 = Li.le([b, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hb2, Unit{}), {==})
  +hle_q2 : Li.Le(1n+(1n+b), Q.times2(13n, q)) =
    K.le.trans(1n+(1n+b), Q.times2(13n, pg), Q.times2(13n, q), hb2,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hle_q1 = Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hle_q2, Unit{}), {==})
  +hf8 = le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
    Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}, (hle_q1, Unit{}), {==}))
  +eaddr : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32} =
    (%K.add.comm(h, i) : {U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)) == St.At(_) : U32}; Rf.cell.addr(h, i, hf8))
  +eaddr2 : {U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2) == St.At(1n+b) : U32} =
    Equal.trans(U32, U32.add(U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), 2), U32.add(St.At(b), 2), St.At(1n+b),
      Equal.cong(U32, U32, z => U32.add(z, 2), U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n)), St.At(b), eaddr),
      at.succ(b))
  +hne1 = ge2.ne1(b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (hge2, Unit{}), {==}))
  +hne2 = ge2.ne1(1n+b, Li.le([i, h], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}], Li.E.k{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, (hge2, Unit{}), {==}))
  cell_two.body.of1(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc,
    q, hsz, fq, hb1, hb2, hle_q1, hle_q2, hne1, hne2, eaddr, eaddr2, hws, hr1, hr2, hi1, r5_1, ins,
    Rf.buf.can(m1, 1, q, b, l1, h1, hsz, fq, hle_q1))

def cell_two.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(SameAbove6(m1, m3),
          P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m3),
            S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), U32.and(acc, U32.and(h1, h2w)), m3)))))>:
  (+hi1, r5_1) = hi5
  cell_two.body.cnt(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc, hge2, hb2, hws, hr1, hr2, hi1, r5_1, ins,
    inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1))

# LAW: Ma.Op.cell_two writes w1 at h + i and w2 at 1 + h + i and updates acc := acc & (h1 & h2w) in <= 2 steps
def cell_two.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  +hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w)) ->
  P2T({N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2))) == True{} : Bool},
      StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), gs_h, xs, qs, most)):
  +b = Nat.add(i, h)
  +hb1 = Li.le([b, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hb2, Unit{}), {==})
  +hws1 = wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, b, w1, hb1, hws, hi5)
  +hws2 = wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, Nt.Wds.set(ws, b, w1), 1n+b, w2, hb2,
    hws1, hi5)
  (hws2,
   wake.turn0(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
     Nt.State{Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), gs_h, xs, qs, most,
     hgs, hvs, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
       cell_two.body(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2w, m1, pc, acc, hge2, hb2, hws, hr1, hr2, hi1, fins(m1)(ws1)(lw))))

def fits.to.fits8(+a: Nat, h: {N.fits(32n, Q.times2(3n, a)) == True{} : Bool}) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Nat.fits8(a), N.fits(32n, Nat.double(Nat.double(Nat.double(a)))), Rf.fits.u32.nat(Nat.double(Nat.double(Nat.double(a))))) : {_ == True{} : Bool}
  %Equal.sym(Nat, Nat.double(Q.times2(0n, a)), Q.times2(1n, a), Q.times2.out(0n, a)) : {N.fits(32n, Nat.double(Nat.double(_))) == True{} : Bool}
  %Equal.sym(Nat, Nat.double(Q.times2(1n, a)), Q.times2(2n, a), Q.times2.out(1n, a)) : {N.fits(32n, Nat.double(_)) == True{} : Bool}
  %Equal.sym(Nat, Nat.double(Q.times2(2n, a)), Q.times2(3n, a), Q.times2.out(2n, a)) : {N.fits(32n, _) == True{} : Bool}
  h

def ptr.is.of(n: Re.Nums, +t: Nt.Cell, +d: Bool, +h: Nat,
  hh: Re.Held(n, t), +hf8: {N.fits(32n, Q.times2(3n, h)) == True{} : Bool}) ->
  Re.Is(n, Nt.Wd.ptr{t, d, h, True{}}, Cd.Low8(h), Re.Number(n, Cd.Ptr.high(t, d, True{}))):
  match n hh:
    case Re.Nums{_, _} hh0:
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.ptr{t, d, h, True{}}), Nt.Nat.fits8(h), True{}, fits.to.fits8(h, hf8)), hh0), ({==}, {==}))

def new.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfit: {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) == True{} : Bool},
  +hge6: Li.Le(6n, Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  +hw16: {Me.Write(m1, 0, 16, Cd.Low8(Nat.add(len, h))) == Some{m2} : Maybe<&2, Mm.Buffers>},
  rhp: F.At(m1, 0, 16, Cd.Low8(h)),
  rptr: Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))),
  hi2: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
  r5_2: Ov.Reads(m2, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  can_put: W.Can.two(m2, 0, St.At(Nat.add(List.length(&2, Nt.Wd, vs), Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), Cd.Low8(h), U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t))))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), 4294967295, m3))))>:
  (+m3, +hp) = can_put
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +h2 = Nat.add(len, h)
  +rh = U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))
  +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hp_ch : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(List.length(&2, Nt.Wd, vs))), St.At(slot), Sp.place.comm(fp, List.length(&2, Nt.Wd, vs))) : {T.Puts(m2, 0, _, Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hw16_ch : {Me.Write(m1, 0, 16, U32.add(Cd.Low8(h), Cd.Low8(len))) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, U32.add(Cd.Low8(h), Cd.Low8(len)), Cd.Low8(h2), low8.add(h, len)) : {Me.Write(m1, 0, 16, _) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw16)
  (m3,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3),
       Bl.same3.put(m2, 0, St.At(slot), Cd.Low8(h), rh, m3, hp, {==}), Bl.same3.write(m1, 0, 16, Cd.Low8(h2), m2, hw16, {==})),
     (same.mem.trans(m1, m2, m3, same.mem.write(m1, 0, 16, Cd.Low8(h2), m2, hw16, {==}), same.mem.put(m2, 0, St.At(slot), Cd.Low8(h), rh, m3, hp, {==})),
      ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h2}, gs_rest}, pg, cap, ok}, vs, cs, bank, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh, m2, m3, hgs, hvs, hsp, hp, rptr, hi2),
        r5.put.ctl(m2, slot, Cd.Low8(h), rh, m3, hp, hfit, hge6, r5_2)),
       D.one(49, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, False{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), 4294967295, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Low8(h), rh, U32.from_nat(fp), m2, m3,
         ins, Ch.new(two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})), m1, Cd.Low8(h), m2, rhp, hw16_ch), ({==}, {==}), hp_ch)))))

def new.body.w16(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hf8_1: {N.fits(32n, Q.times2(3n, h)) == True{} : Bool},
  +hf8_2: {N.fits(32n, Q.times2(3n, Nat.add(len, h))) == True{} : Bool},
  +hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  rhp: F.At(m1, 0, 16, Cd.Low8(h)),
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  can16: W.Can(m1, 0, 16, Cd.Low8(Nat.add(len, h)))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), 4294967295, m3))))>:
  (+m2, +hw16) = can16
  +hr1 = inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +h2 = Nat.add(len, h)
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hi2 = inv.write.hp(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, m2, h2, hw16, hf8_1, hf8_2, hgs, hvs_le, hsp, hi1)
  +r5_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Some{0}, W.other(m1, 0, 16, Cd.Low8(h2), m2, 0, 5, hw16, {==}), r5_1)
  +hr2 = Fr.room.move(m1, m2, top, W.size(m1, 0, 16, Cd.Low8(h2), m2, 0, hw16), hr1)
  +rh = U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), U32.and(acc, Cd.Cell.asks(t)))
  +erh : {rh == Re.Number(n, Cd.Ptr.high(t, is_d, True{})) : U32} =
    Equal.trans(U32, rh, U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), Bool.pick(U32, is_d, 16, 0)), Re.Number(n, Cd.Ptr.high(t, is_d, True{})),
      Equal.cong(U32, U32, z => U32.add(Re.Number(n, Cd.Ptr.high(t, False{}, True{})), z), U32.and(acc, Cd.Cell.asks(t)), Bool.pick(U32, is_d, 16, 0), hacc),
      ptr.high.add(n, t, is_d, hheld))
  +rptr : Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh) =
    (%Equal.sym(U32, rh, Re.Number(n, Cd.Ptr.high(t, is_d, True{})), erh) : Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), _);
     ptr.is.of(n, t, is_d, h, hheld, hf8_1))
  +slot = Nat.add(List.length(&2, Nt.Wd, vs), fp)
  +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m2, top, slot, hr2, hlt_end)
  +hge6 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  new.body.put(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, m2, pc, acc,
    hgs, hvs, hsp, hfit, hge6, hw16, rhp, rptr, hi2, r5_2, ins,
    Fr.room.can(m2, top, slot, Cd.Low8(h), rh, hr2, hlt_end))

def new.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  +hi1: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{}))),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), 4294967295, m3))))>:
  (+q, (hle_pq, (hlt_q, _))) = hcnt
  +hr1 = inv.room(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1, hi1)
  +h2 = Nat.add(len, h)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(h2, Q.times2(13n, q)) =
    K.le.trans(h2, Q.times2(13n, pg), Q.times2(13n, q), hlen,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Fr.fits.times2(13n, 16n, q, fq)
  +hf8_2 = Fr.fits.times2(3n, 29n, h2, N.fits.le(29n, h2, Q.times2(13n, q), hle_q, f29q))
  +hf8_1 = Fr.fits.times2(3n, 29n, h, N.fits.le(29n, h, Q.times2(13n, q),
    Li.le([len, h, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{1n}, Li.E.v{2n}, (hle_q, Unit{}), {==}), f29q))
  +rhp = hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1)
  +h16_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.E.k{9n}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Unit{}, {==})
  +in16 = K.p2.fst(W.In(m1, 0, St.At(8n)), W.In(m1, 0, U32.add(St.At(8n), 1)), Fr.room.in.slot(m1, top, 8n, hr1, h16_end))
  new.body.w16(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc,
    hgs, hvs, hsp, hf8_1, hf8_2, hheld, hacc, rhp, hi1, r5_1, ins,
    W.can(m1, 0, 16, Cd.Low8(h2), in16))

def new.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          S.Turns(two, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), 4294967295, m3))))>:
  (+hi1, r5_1) = hi5
  new.body.cnt(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, hgs, hvs, hsp, hlen, hheld, hacc, hi1, r5_1, ins,
    inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi1))

# LAW: Ma.Op.new advances Reg.hp by len, appends Nt.Wd.ptr{t, is_d, h, True{}} to vs, and resets acc to 4294967295 in <= 2 steps
def new.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  StepTo(2n, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, U32.add(pc, 4), 4294967295, gs_h, xs, qs, most):
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  wake.turn(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, pc, acc, U32.add(pc, 4), 4294967295, gs_h, xs, qs, most,
    hgs, hvs_le, hsp, htop, hi5, hat, +m1 => +ws1 => lw => hi1 =>
      new.body(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, hgs, hvs, hsp, hlen, hheld, hacc, hi1, fins(m1)(ws1)(lw)))

# 5f. Composed Cell.put: Fields.put inductive lemma + Q0 pair, 2-field cell, general cell -> Nt.State.cell

def FieldsSteps(vals: List<&2, Nt.Wd>) -> Nat:
  match vals:
    case Nil{}:
      0n
    case Con{_, Nil{}}:
      1n
    case Con{_, Con{_, rest}}:
      1n+FieldsSteps(rest)

def FieldsIns(vals: List<&2, Nt.Wd>, +n: Re.Nums, +m0: Mm.Buffers, +pc: U32, +fp: U32, +i: Nat) -> Type:
  match vals:
    case Nil{}:
      Unit
    case Con{+w, Nil{}}:
      Sigma<&2, &1, U32, e_ins => Sigma<&2, &1, U32, lo => Sigma<&2, &1, U32, hi => Sigma<&2, &1, U32, yl => Sigma<&2, &1, U32, yh =>
        P2T(Re.Is(n, w, lo, hi),
          @+m1: Mm.Buffers -> Bl.Same3(m0, m1) -> SameAbove6(m0, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
            S.Ins(m2, pc, fp, 59, e_ins, U32.from_nat(i), lo, hi, yl, yh))>>>>>
    case Con{+w1, Con{+w2, rest}}:
      Sigma<&2, &1, U32, e_ins => Sigma<&2, &1, U32, l1 => Sigma<&2, &1, U32, h1 => Sigma<&2, &1, U32, l2 => Sigma<&2, &1, U32, h2 =>
        P2T(Re.Is(n, w1, l1, h1), P2T(Re.Is(n, w2, l2, h2),
          P2TT(@+m1: Mm.Buffers -> Bl.Same3(m0, m1) -> SameAbove6(m0, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
                 S.Ins(m2, pc, fp, 60, e_ins, U32.from_nat(i), l1, h1, l2, h2),
               FieldsIns(rest, n, m0, U32.add(pc, 4), fp, 2n+i))))>>>>>

def fields.ins.move(vals: List<&2, Nt.Wd>, +n: Re.Nums, +m0: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +fp: U32, +i: Nat,
  +s3: Bl.Same3(m0, m1), +sa6: SameAbove6(m0, m1), fi: FieldsIns(vals, n, m0, pc, fp, i)) -> FieldsIns(vals, n, m1, pc, fp, i):
  match vals fi:
    case Nil{} _:
      Unit{}
    case Con{_, Nil{}} Tuple{+e_ins, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{hr, f}}}}}}:
      (e_ins, (lo, (hi, (yl, (yh, (hr, +m2 => s32 => sa62 => f(m2)(Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s32, s3))(same_above6.trans(m0, m1, m2, sa6, sa62))))))))
    case Con{_, Con{_, rest}} Tuple{+e_ins, Tuple{+l1, Tuple{+h1, Tuple{+l2, Tuple{+h2, Tuple{hr1, Tuple{hr2, Tuple{f, more}}}}}}}}:
      (e_ins, (l1, (h1, (l2, (h2, (hr1, (hr2, (+m2 => s32 => sa62 => f(m2)(Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m0, 3), s32, s3))(same_above6.trans(m0, m1, m2, sa6, sa62)),
        fields.ins.move(rest, n, m0, m1, U32.add(pc, 4), fp, 2n+i, s3, sa6, more)))))))))

def FieldsAcc(+asks: U32, +acc: U32, +ok: Bool) -> Data:
  {U32.and(acc, asks) == Bool.pick(U32, Bool.and(U32.is_eq(asks, 16), ok), 16, 0) : U32}

def FieldsFlagged(+asks: U32, vals: List<&2, Nt.Wd>) -> Data:
  Bool.pick(Data, U32.is_eq(asks, 16), {Nt.Wd.all_flagged(vals) == True{} : Bool}, Unit)

def fields.acc.step.of(+asks: U32, b: Bool, +eq: {U32.is_eq(asks, 16) == b : Bool}, +acc: U32, +hi: U32, +ok: Bool, +d: Bool,
  +ha: {U32.and(acc, asks) == Bool.pick(U32, Bool.and(b, ok), 16, 0) : U32},
  fbit: Bool.pick(Data, b, {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}, Unit),
  +hasks: Bool.pick(Data, b, Unit, {asks == 0 : U32})) ->
  {U32.and(U32.and(acc, hi), asks) == Bool.pick(U32, Bool.and(b, Bool.and(ok, d)), 16, 0) : U32}:
  match b eq ha fbit hasks:
    case True{} +eq16 ha0 fbit0 _:
      +e16 = Q.eq.of(asks, 16, eq16)
      %Equal.sym(U32, asks, 16, e16) : {U32.and(U32.and(acc, hi), _) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}
      acc.and.step(acc, hi, ok, d, (%e16 : {U32.and(acc, _) == Bool.pick(U32, ok, 16, 0) : U32}; ha0), fbit0)
    case False{} _ _ _ +e0:
      %Equal.sym(U32, asks, 0, e0) : {U32.and(U32.and(acc, hi), _) == 0 : U32}
      u32.and.zero(U32.and(acc, hi))

def fields.acc.step(+asks: U32, +acc: U32, +hi: U32, +ok: Bool, +d: Bool,
  +ha: FieldsAcc(asks, acc, ok),
  fbit: Bool.pick(Data, U32.is_eq(asks, 16), {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}, Unit),
  +hasks: Bool.pick(Data, U32.is_eq(asks, 16), Unit, {asks == 0 : U32})) ->
  FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok, d)):
  fields.acc.step.of(asks, U32.is_eq(asks, 16), {==}, acc, hi, ok, d, ha, fbit, hasks)

def fields.fbit.head(b: Bool, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +n: Re.Nums, +lo: U32, +hi: U32,
  hfl: Bool.pick(Data, b, {Nt.Wd.all_flagged(Con{w, rest}) == True{} : Bool}, Unit),
  hr: Re.Is(n, w, lo, hi)) ->
  Bool.pick(Data, b, {U32.and(hi, 16) == Bool.pick(U32, Nt.Wd.is_data(w), 16, 0) : U32}, Unit):
  match b hfl:
    case True{} hf0:
      wd.flagged.bit4(w, n, lo, hi, K.and.l(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), hf0), hr)
    case False{} _:
      Unit{}

def fields.fl.tail(b: Bool, +w: Nt.Wd, +rest: List<&2, Nt.Wd>,
  hfl: Bool.pick(Data, b, {Nt.Wd.all_flagged(Con{w, rest}) == True{} : Bool}, Unit)) ->
  Bool.pick(Data, b, {Nt.Wd.all_flagged(rest) == True{} : Bool}, Unit):
  match b hfl:
    case True{} hf0:
      K.and.r(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), hf0)
    case False{} _:
      Unit{}

def u32.add.mul4(+pc: U32, +k: Nat) -> {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)) : U32}:
  +ek : {U32.shln(U32.from_nat(k), 2n) == Gr.U(Q.times2(2n, k)) : U32} =
    Equal.trans(U32, U32.shln(U32.from_nat(k), 2n), U32.from_nat(Q.times2(2n, k)), Gr.U(Q.times2(2n, k)), Q.u32.shl(2n, k), N.u32.from(Q.times2(2n, k)))
  +ek1 : {U32.shln(U32.from_nat(1n+k), 2n) == Gr.U(Q.times2(2n, 1n+k)) : U32} =
    Equal.trans(U32, U32.shln(U32.from_nat(1n+k), 2n), U32.from_nat(Q.times2(2n, 1n+k)), Gr.U(Q.times2(2n, 1n+k)), Q.u32.shl(2n, 1n+k), N.u32.from(Q.times2(2n, 1n+k)))
  %Equal.sym(U32, U32.shln(U32.from_nat(k), 2n), Gr.U(Q.times2(2n, k)), ek) : {U32.add(U32.add(pc, 4), _) == U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)) : U32}
  %Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 2n), Gr.U(Q.times2(2n, 1n+k)), ek1) : {U32.add(U32.add(pc, 4), Gr.U(Q.times2(2n, k))) == U32.add(pc, _) : U32}
  %Q.times2.out(1n, k) : {U32.add(U32.add(pc, 4), Gr.U(_)) == U32.add(pc, Gr.U(Q.times2(2n, 1n+k))) : U32}
  %Q.times2.out(0n, k) : {U32.add(U32.add(pc, 4), Gr.U(Nat.double(_))) == U32.add(pc, Gr.U(Q.times2(2n, 1n+k))) : U32}
  %Q.times2.out(1n, 1n+k) : {U32.add(U32.add(pc, 4), Gr.U(Nat.double(Nat.double(k)))) == U32.add(pc, Gr.U(_)) : U32}
  %Q.times2.out(0n, 1n+k) : {U32.add(U32.add(pc, 4), Gr.U(Nat.double(Nat.double(k)))) == U32.add(pc, Gr.U(Nat.double(_))) : U32}
  Gr.eq([k], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{4n}}}, Gr.G.n{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.d{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}}}, {==})

def bool.and.assoc(a: Bool, +b: Bool, +c: Bool) -> {Bool.and(Bool.and(a, b), c) == Bool.and(a, Bool.and(b, c)) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def bool.and.true(a: Bool) -> {Bool.and(a, True{}) == a : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def fields.put.join(+n: Re.Nums, +top: Nat, +two: U32, +ws_end: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +asks: U32, +ok_d: Bool, +w1: Nt.Wd, +w2: Nt.Wd, +rest: List<&2, Nt.Wd>,
  +c: Md.Cfg, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +j1: Nat,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hj1: L.Le(j1, 2n), +s3_1: Bl.Same3(m, m1), sm_1: SameMem(m, m1),
  res2: Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))),
      StepTo(Nat.double(FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, Md.Steps(j1, c, most), m1, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(FieldsSteps(rest)), 2n)), acc2, gs_h, xs, qs, most))>) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))),
      StepTo(Nat.double(1n+FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(1n+FieldsSteps(rest)), 2n)), acc2, gs_h, xs, qs, most))>:
  (+acc2, (hacc_end, (+j2, (+m2, (+hj2, (+s3_2, (sm_2, (hi2, hat2)))))))) = res2
  +eacc : {Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest)) == Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)))) : Bool} =
    Equal.trans(Bool, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest)),
      Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))),
      Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)))),
      bool.and.assoc(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)),
      bool.and.assoc(ok_d, Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))
  +sp = List.length(&2, Fr.Saved, cs)
  +epc = u32.add.mul4(pc, FieldsSteps(rest))
  +hj = Li.le([j1, j2, FieldsSteps(rest)], [Li.Two{Li.E.v{0n}, Li.E.k{2n}}, Li.Two{Li.E.v{1n}, Li.E.d{Li.E.v{2n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{2n}}}, (hj1, (hj2, Unit{})), {==})
  +hat_end : Aw.At(Md.Steps(Nat.add(j1, j2), c, most), m2, U32.add(pc, U32.shln(U32.from_nat(1n+FieldsSteps(rest)), 2n)), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs_h, xs, qs) =
    (%epc : Aw.At(Md.Steps(Nat.add(j1, j2), c, most), m2, _, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs_h, xs, qs);
     %Equal.sym(Md.Cfg, Md.Steps(Nat.add(j1, j2), c, most), Md.Steps(j2, Md.Steps(j1, c, most), most), Hs.steps.add(j1, j2, c, most)) :
       Aw.At(_, m2, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(FieldsSteps(rest)), 2n)), U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc2, gs_h, xs, qs);
     hat2)
  (acc2,
    ((%eacc : FieldsAcc(asks, acc2, _); hacc_end),
     (Nat.add(j1, j2), (m2,
       (hj,
        (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
         (same.mem.trans(m, m1, m2, sm_1, sm_2),
          (hi2, hat_end))))))))

def fields.put.after1(+n: Re.Nums, +top: Nat, +two: U32, +ws1: List<&2, Nt.Wd>, +ws_end: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +asks: U32, +ok_d: Bool, +w1: Nt.Wd, +w2: Nt.Wd, +rest: List<&2, Nt.Wd>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc1: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  res1: P2T({N.fits(31n, List.length(&2, Nt.Wd, ws1)) == True{} : Bool},
    StepTo0(2n, n, top, two, Nt.State{ws1, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc1, gs_h, xs, qs, most)),
  go: @+j1: Nat -> @+m1: Mm.Buffers -> {N.fits(31n, List.length(&2, Nt.Wd, ws1)) == True{} : Bool} -> Bl.Same3(m, m1) -> SameAbove6(m, m1) ->
    Inv5(n, top, two, Nt.State{ws1, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1) ->
    Aw.At(Md.Steps(j1, c, most), m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc1, gs_h, xs, qs) ->
    Sigma<&2, &2, U32, acc2 =>
      K.P2(FieldsAcc(asks, acc2, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))),
        StepTo(Nat.double(FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, Md.Steps(j1, c, most), m1, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(FieldsSteps(rest)), 2n)), acc2, gs_h, xs, qs, most))>) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))),
      StepTo(Nat.double(1n+FieldsSteps(rest)), n, top, two, Nt.State{ws_end, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(1n+FieldsSteps(rest)), 2n)), acc2, gs_h, xs, qs, most))>:
  (+hws2, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (hi1, hat1)))))))) = res1
  fields.put.join(n, top, two, ws_end, h, gs_rest, pg, cap, ok, vs, cs, bank, asks, ok_d, w1, w2, rest, c, m, m1, pc, j1, gs_h, xs, qs, most, hj1, s3_1, sm_1,
    go(j1)(m1)(hws2)(s3_1)(sa6_1)(hi1)(hat1))

def cell.step.drop(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -A: Data, r: P2T(A, StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most))) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most):
  (_, st) = r
  step.to0.drop(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most, st)

# LAW: Fields.put writes vals into cell memory from h + i on (computing Nt.Mem.put(vals, ws, h + i)) and tracks data bits in acc
def fields.put.step(vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +asks: U32, +ok_d: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, vals), Nat.add(i, h)), Q.times2(13n, pg)),
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hasks: Bool.pick(Data, U32.is_eq(asks, 16), Unit, {asks == 0 : U32}),
  +hacc: FieldsAcc(asks, acc, ok_d),
  +hfl: FieldsFlagged(asks, vals),
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs),
  fi: FieldsIns(vals, n, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), i)) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(ok_d, Nt.Wd.all_data(vals))),
      StepTo(Nat.double(FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, Nat.add(i, h)), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), acc2, gs_h, xs, qs, most))>:
  match vals hlen hfl fi:
    case Nil{} _ _ _:
      (acc,
        ((%Equal.sym(Bool, Bool.and(ok_d, True{}), ok_d, bool.and.true(ok_d)) : FieldsAcc(asks, acc, _); hacc),
         (0n, (m, ({==}, ({==}, (same.mem.refl(m), (hi5, (%Equal.sym(U32, U32.add(pc, 0), pc, u32.add.zero(pc)) : Aw.At(c, m, _, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs_h, xs, qs); hat)))))))))
    case Con{+w, Nil{}} +hl1 hfl1 Tuple{+e_ins, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{+hr, f}}}}}}:
      +fbit = fields.fbit.head(U32.is_eq(asks, 16), w, Nil{}, n, lo, hi, hfl1, hr)
      +hacc2 : FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w), True{}))) =
        (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(w), True{}), Nt.Wd.is_data(w), bool.and.true(Nt.Wd.is_data(w))) : FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, _));
         fields.acc.step(asks, acc, hi, ok_d, Nt.Wd.is_data(w), hacc, fbit, hasks))
      +st = cell.step.drop(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most,
        {N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, Nat.add(i, h), w))) == True{} : Bool},
        cell.step(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hl1, hws, hr, hi5, hat, +m1 => +ws1 => lw => f(m)({==})(same_above6.refl(m))(ws1)(m1)(lw)))
      (U32.and(acc, hi), (hacc2, st))
    case Con{+w1, Con{+w2, +rest}} +hl2 hfl2 Tuple{+e_ins, Tuple{+l1, Tuple{+h1, Tuple{+l2, Tuple{+h2, Tuple{+hr1, Tuple{+hr2, Tuple{f, more}}}}}}}}:
      +b = Nat.add(i, h)
      +ws1 = Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2)
      +hb2 = Li.le([List.length(&2, Nt.Wd, rest), b, Q.times2(13n, pg)],
        [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}],
        Li.E.a{Li.E.k{2n}, Li.E.v{1n}}, Li.E.v{2n}, (hl2, Unit{}), {==})
      +fbit1 = fields.fbit.head(U32.is_eq(asks, 16), w1, Con{w2, rest}, n, l1, h1, hfl2, hr1)
      +hfl_1 = fields.fl.tail(U32.is_eq(asks, 16), w1, Con{w2, rest}, hfl2)
      +fbit2 = fields.fbit.head(U32.is_eq(asks, 16), w2, rest, n, l2, h2, hfl_1, hr2)
      +hfl_rest = fields.fl.tail(U32.is_eq(asks, 16), w2, rest, hfl_1)
      +hacc1 = fields.acc.step(asks, acc, h1, ok_d, Nt.Wd.is_data(w1), hacc, fbit1, hasks)
      +hacc12 : FieldsAcc(asks, U32.and(acc, U32.and(h1, h2)), Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2))) =
        (%u32.and.assoc(acc, h1, h2) : FieldsAcc(asks, _, Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)));
         fields.acc.step(asks, U32.and(acc, h1), h2, Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2), hacc1, fbit2, hasks))
      +hl_rest = Li.le([List.length(&2, Nt.Wd, rest), i, h, Q.times2(13n, pg)],
        [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}}],
        Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Li.E.v{3n}, (hl2, Unit{}), {==})
      fields.put.after1(n, top, two, ws1, Nt.Mem.put(rest, ws1, 2n+b), h, gs_rest, pg, cap, ok, vs, cs, bank, asks, ok_d, w1, w2, rest,
        c, m, pc, U32.and(acc, U32.and(h1, h2)), gs_h, xs, qs, most,
        cell_two.step(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hb2, hws, hr1, hr2, hi5, hat, +m1 => +ws1_lo => lw => f(m)({==})(same_above6.refl(m))(ws1_lo)(m1)(lw)),
        +j1 => +m1 => hws2 => s3_1 => sa6_1 => hi1 => hat1 =>
          fields.put.step(rest, n, top, two, ws1, h, gs_rest, pg, cap, ok, vs, cs, bank, 2n+i, asks, Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)),
            Md.Steps(j1, c, most), m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2)), gs_h, xs, qs, most,
            hgs, hvs, hsp, htop, hge2, hl_rest, hws2, hasks, hacc12, hfl_rest, hi1, hat1,
            fields.ins.move(rest, n, m, m1, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 2n+i, s3_1, sa6_1, more)))

def adr.is.of(n: Re.Nums, +h: Nat, +hlo: U32, +hhi: U32, hrh0: Re.Is(n, Nt.Wd.adr{h}, hlo, hhi)) ->
  Re.Is(n, Nt.Wd.adr{h}, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n)):
  match n hrh0:
    case Re.Nums{_, _} Tuple{hok, Tuple{_, _}}:
      (hok, ({==}, {==}))

def hp.is.adr(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m1: Mm.Buffers,
  hi1: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1)) ->
  Re.Is(n, Nt.Wd.adr{h}, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n)):
  (((_, (_, ((((+hlo, (+hhi, (hrh0, _))), _), _), _)))), _) = hi1
  adr.is.of(n, h, hlo, hhi, hrh0)

def cell.q0.step.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wx: Nt.Wd, +lx: U32, +hx: U32, +wy: Nt.Wd, +ly: U32, +hy: U32, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hge2: Li.Le(2n, h), +hlen_q: Li.Le(2n+h, Q.times2(13n, pg)),
  +htop: Li.Le(1n, top), +hvs_le: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  hrx: Re.Is(n, wx, lx, hx), +hry: Re.Is(n, wy, ly, hy),
  res1: P2T({N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, 1n+h, wy))) == True{} : Bool},
    StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(ws, 1n+h, wy), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(4294967295, hy), gs_h, xs, qs, most)),
  fi2: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> SameAbove6(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, 0, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), lx, hx),
  fi3: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 8), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), 16, x2_new, Cd.Low8(2n), Re.Number(n, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})))) ->
  StepTo(6n, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, U32.add(pc, 12), 4294967295, gs_h, xs, qs, most):
  (+hws1, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (+hi1, hat1)))))))) = res1
  +hacc_y : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), 16, 0) : U32} =
    (%Equal.sym(Bool, Bool.and(Nt.Wd.is_data(wy), True{}), Nt.Wd.is_data(wy), bool.and.true(Nt.Wd.is_data(wy))) : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, _, 16, 0) : U32};
     acc.and.step(4294967295, hy, True{}, Nt.Wd.is_data(wy), {==}, wd.flagged.bit4(wy, n, ly, hy, hfy, hry)))
  +hhas_h : {Nt.Mem.has(h, pg) == True{} : Bool} =
    (%Equal.sym(Nat, Nat.mul(pg, 8192n), Q.times2(13n, pg), Fr.mul.times2(13n, pg)) : {Nat.is_lt(h, _) == True{} : Bool};
     K.le.lt(h, Q.times2(13n, pg), Li.le([h, Q.times2(13n, pg)], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlen_q, Unit{}), {==})))
  +hne1_h = ge2.ne1(h, hge2)
  +ecomm : {Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx) == Nt.Mem.put([wx, wy], ws, h) : List<&2, Nt.Wd>} = wds.set.comm.succ(ws, h, wx, wy)
  +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{4n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc, 8), 4) == U32.add(pc, 12) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{8n}}}, Gr.G.n{Li.E.k{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.k{12n}}}, {==})
  +c1 = Md.Steps(j1, c, most)
  +hrh = hp.is.adr(n, top, two, Nt.Wds.set(ws, 1n+h, wy), h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1)
  +st2 : StepTo(2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most) =
    (%ecomm : StepTo(2n, n, top, two, Nt.State{_, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most);
     %epc8 : StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, _, U32.and(4294967295, hy), gs_h, xs, qs, most);
     ins.store(n, top, two, Nt.Wds.set(ws, 1n+h, wy), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, Nt.Wd.adr{h}, 0n, h, wx, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), lx, hx,
       c1, m1, U32.add(pc, 4), U32.and(4294967295, hy), gs_h, xs, qs, most, hgs, hvs_le, hsp, htop, {==}, hhas_h, hne1_h, hws1, hrh,
       hrx, hi1, hat1, +m2 => +ws2 => lw2 => fi2(m1)(s3_1)(sa6_1)(ws2)(m2)(lw2)))
  step.trans.of(2n, 4n, j1, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, m1, U32.add(pc, 12), 4294967295, gs_h, xs, qs, most, hj1, s3_1, sm_1,
    step.trans(2n, 2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
      Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
      Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
      cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), U32.add(pc, 12), 4294967295, gs_h, xs, qs, most, st2,
      +c2 => +m2 => s3_2 => hi2 => hat2 =>
        %epc12 : StepTo(2n, n, top, two, Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}), cs, bank, c2, m2, _, 4294967295, gs_h, xs, qs, most)
        new.step(n, top, two, Nt.Mem.put([wx, wy], ws, h), h, gs_rest, pg, cap, ok, vs, cs, bank, Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), 2n, x2_new,
          c2, m2, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most, hgs, hvs, hsp, hlen_q, Unit{}, hacc_y, hi2, hat2,
          +m3 => +ws3 => lw3 => fi3(m2)(Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1))(ws3)(m3)(lw3))))

# LAW: Cell.put for Q0 pair (cell y at 1, store x at 0, new) matches Nt.State.cell in <= 6 steps
def cell.q0.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wx: Nt.Wd, +lx: U32, +hx: U32, +wy: Nt.Wd, +e_ins1: U32, +ly: U32, +hy: U32, +yl1: U32, +yh1: U32, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(2n, h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  +hfy: {Nt.Wd.is_flagged(wy) == True{} : Bool},
  hrx: Re.Is(n, wx, lx, hx), +hry: Re.Is(n, wy, ly, hy),
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, 4294967295, gs_h, xs, qs),
  fi1: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 59, e_ins1, 1, ly, hy, yl1, yh1),
  fi2: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> SameAbove6(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 55, 0, 0, Cd.Low8(h), U32.shrn(U32.from_nat(h), 29n), lx, hx),
  fi3: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 8), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), 16, x2_new, Cd.Low8(2n), Re.Number(n, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})))) ->
  StepTo(6n, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q0{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy]), h, True{}}),
    cs, bank, c, m, U32.add(pc, 12), 4294967295, gs_h, xs, qs, most):
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(2n+h, Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(2n+h, _); hlen)
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  cell.q0.step.of(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, wx, lx, hx, wy, ly, hy, x2_new,
    c, m, pc, gs_h, xs, qs, most, hgs, hvs, hsp, hge2, hlen_q, htop, hvs_le, hfy, hrx, hry,
    cell.step(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, 1n, wy, e_ins1, ly, hy, yl1, yh1, c, m, pc, 4294967295, gs_h, xs, qs, most,
      hgs, hvs_le, hsp, htop, hge2, hlen_q, hws, hry, hi5, hat, fi1),
    fi2, fi3)

def cell.asks.cases(t: Nt.Cell) -> Bool.pick(Data, U32.is_eq(Cd.Cell.asks(t), 16), Unit, {Cd.Cell.asks(t) == 0 : U32}):
  match t:
    case Nt.Cell.ctor{_, _}: Unit{}
    case Nt.Cell.pair{_}: Unit{}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def cell.asks.acc0(t: Nt.Cell) -> FieldsAcc(Cd.Cell.asks(t), 4294967295, True{}):
  match t:
    case Nt.Cell.ctor{_, _}: {==}
    case Nt.Cell.pair{_}: {==}
    case Nt.Cell.con{}: {==}
    case Nt.Cell.fun{}: {==}
    case Nt.Cell.exp{}: {==}
    case Nt.Cell.frame{}: {==}

def Cell.not_q0(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.pair{Bk.Quan.Q0{}}:
      False{}
    case _:
      True{}

def cell.is_data.of(t: Nt.Cell, vals: List<&2, Nt.Wd>, hnot_q0: {Cell.not_q0(t) == True{} : Bool}) ->
  {Bool.and(U32.is_eq(Cd.Cell.asks(t), 16), Nt.Wd.all_data(vals)) == Nt.Cell.is_data(t, vals) : Bool}:
  match t hnot_q0:
    case Nt.Cell.ctor{_, _} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q0{}} hf:
      K.ff({Nt.Wd.all_data(vals) == Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, vals) : Bool}, hf)
    case Nt.Cell.pair{Bk.Quan.Q1{}} _: {==}
    case Nt.Cell.pair{Bk.Quan.Q2{}} _: {==}
    case Nt.Cell.con{} _: {==}
    case Nt.Cell.fun{} _: {==}
    case Nt.Cell.exp{} _: {==}
    case Nt.Cell.frame{} _: {==}

def cell.general.step.of(+t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlen_q: Li.Le(Nat.add(List.length(&2, Nt.Wd, vals), h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hnot_q0: {Cell.not_q0(t) == True{} : Bool},
  res1: Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(Cd.Cell.asks(t), acc2, Bool.and(True{}, Nt.Wd.all_data(vals))),
      StepTo(Nat.double(FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), acc2, gs_h, xs, qs, most))>,
  fnew: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    S.Ins(m2, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(List.length(&2, Nt.Wd, vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  StepTo(Nat.add(Nat.double(FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), 4), 4294967295, gs_h, xs, qs, most):
  (+acc2, (+hacc2, st1)) = res1
  +hacc_d : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, Nt.Cell.is_data(t, vals), 16, 0) : U32} =
    (%cell.is_data.of(t, vals, hnot_q0) : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, _, 16, 0) : U32}; hacc2)
  step.trans(Nat.double(FieldsSteps(vals)), 2n, n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), acc2,
    U32.add(U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), 4), 4294967295, gs_h, xs, qs, most, st1,
    +c1 => +m1 => s3_1 => hi1 => hat1 =>
      new.step(n, top, two, Nt.Mem.put(vals, ws, h), h, gs_rest, pg, cap, ok, vs, cs, bank, t, Nt.Cell.is_data(t, vals), List.length(&2, Nt.Wd, vals), x2_new,
        c1, m1, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), acc2, gs_h, xs, qs, most, hgs, hvs, hsp, hlen_q, hheld, hacc_d, hi1, hat1,
        +m2 => +ws2 => lw2 => fnew(m1)(s3_1)(ws2)(m2)(lw2)))

# LAW: Cell.put for any non-Q0 cell (Fields.put + Ma.Op.new) matches Nt.State.cell in <= 2 * (FieldsSteps(vals) + 1) steps
def cell.general.step(+t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hgt1: {Nat.is_lt(1n, h) == True{} : Bool},
  +hlen: {Nat.is_le(Nat.add(List.length(&2, Nt.Wd, vals), h), Nat.mul(pg, Nt.Page.words())) == True{} : Bool},
  +hws: {N.fits(31n, List.length(&2, Nt.Wd, ws)) == True{} : Bool},
  hheld: Re.Held(n, t),
  +hnot_q0: {Cell.not_q0(t) == True{} : Bool},
  +hfl: FieldsFlagged(Cd.Cell.asks(t), vals),
  hi5: Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m),
  hat: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, 4294967295, gs_h, xs, qs),
  fi: FieldsIns(vals, n, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 0n),
  fnew: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    S.Ins(m2, U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 49, 0, U32.from_nat(List.length(&2, Nt.Wd, vs)), Cd.Cell.asks(t), x2_new, Cd.Low8(List.length(&2, Nt.Wd, vals)), Re.Number(n, Cd.Ptr.high(t, False{}, True{})))) ->
  StepTo(Nat.add(Nat.double(FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Nat.add(List.length(&2, Nt.Wd, vals), h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Nt.Wd.ptr{t, Nt.Cell.is_data(t, vals), h, True{}}),
    cs, bank, c, m, U32.add(U32.add(pc, U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)), 4), 4294967295, gs_h, xs, qs, most):
  +hge2 = K.lt.le(1n, h, hgt1)
  +hlen_q : Li.Le(Nat.add(List.length(&2, Nt.Wd, vals), h), Q.times2(13n, pg)) = (%Fr.mul.times2(13n, pg) : Li.Le(Nat.add(List.length(&2, Nt.Wd, vals), h), _); hlen)
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hvs, Unit{}), {==})
  cell.general.step.of(t, vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, x2_new, c, m, pc, gs_h, xs, qs, most,
    hgs, hvs, hsp, hlen_q, hheld, hnot_q0,
    fields.put.step(vals, n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, 0n, Cd.Cell.asks(t), True{},
      c, m, pc, 4294967295, gs_h, xs, qs, most, hgs, hvs_le, hsp, htop, hge2, hlen_q, hws, cell.asks.cases(t), cell.asks.acc0(t), hfl, hi5, hat, fi),
    fnew)
