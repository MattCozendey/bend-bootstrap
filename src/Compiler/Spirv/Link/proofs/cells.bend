import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Book/impl.bend as Bk
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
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
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./host_step.bend as Hs
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/f32.bend as Zf32
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/logic.bend as Lo1
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/half.bend as Zhalf
import ../../../../Shared/proofs/bools.bend as Bo
import ./grow.bend as Sgrow
import ./prog_ok.bend as Sprog_o
import ../../Machine/proofs/run.bend as Run
import ../../Machine/impl.bend as Imp
import ../../Shader/impl.bend as Imp2
import ../../../../Shared/proofs/u32.bend as U322
import ./terms.bend as Te
import ../../Machine/proofs/terms.bend as Te2

# L8 soundness for memory, register, array, byte-put, and cell-allocation instructions
# ====================================================================================
#
# Proves machine turn/model-step lemmas for Nt.Ins.set, Nt.Ins.store, Nt.Ins.put,
# Nt.Ins.flat_get, Nt.Ins.flat_set, and Cell.put (cell, cell_two, Q0 pair, new).
# All lemmas preserve Sp.Inv, Ov.Reads(m, 0, 5, 0), and Bl.Same3.

# Invariant with control word 5 == 0 and generic step engine
# ----------------------------------------------------------

def Turns.of3(two: U32, +pc: U32, +cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, acc: U32, m1: Mm.Buffers, m3: Mm.Buffers) -> Type:
  S.Turns(two, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), acc, m1, False{}, U32.add(pc, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), 4294967295, m3)

def at.Steps(-k: Nat, -c: Md.Cfg, -most: U32, m2: Mm.Buffers, pc: U32, +cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, two: U32, acc: U32, -gs_h: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes()) -> Data:
  Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs_h, xs, qs)

def Turns.of2(two: U32, +pc: U32, +cs: List<&2, Fr.Saved>, +top: Nat, +bank: Bool, +acc: U32, m1: Mm.Buffers, m23: Mm.Buffers) -> Type:
  S.Turns(two, pc, U32.from_nat(Fr.fp.of2(cs, top, bank)), Fr.from_nat.of2(cs, top, bank), Fr.from_nat.of3(cs), acc, m1, False{}, U32.add(pc, 4), U32.from_nat(Fr.fp.of2(cs, top, bank)), Fr.from_nat.of2(cs, top, bank), Fr.from_nat.of3(cs), acc, m23)

def le.adr(-h: Nat, -gs_rest: List<&2, Nt.Wd>) -> Data:
  Li.Le(List.length(&2, Nt.Wd, Con{Nt.Wd.adr{h}, gs_rest}), 8n)

def add.of2(r: Word(27n)) -> Word(27n):
  Word.add(27n, r, Word.zero(27n))

def length.of2(fws: List<&2, Nt.Wd>, a: Nat, w: Nt.Wd) -> Nat:
  List.length(&2, Nt.Wd, Nt.Flat.sets(fws, a, w))

def pick.At2(c3: Bool, +b: Nat) -> U32:
  Bool.pick(U32, c3, St.At(b), U32.add(St.At(b), 1))

def And.at() -> Imp2.Exp:
  Imp.And(Imp2.Exp.at{1, Imp.V(Imp.U())}, Imp.Xor(Imp.Shift(Imp2.Bin.shl{}, Imp.K(255), Imp.V(Imp.W())), Imp.K(4294967295)))

def pick.At(c2: Bool, +b: Nat) -> U32:
  Bool.pick(U32, c2, U32.add(St.At(b), 1), St.At(b))

def mul.of2(p: Nat, r: Word(p), stride: Nat) -> Nat:
  Nat.mul(Word.to_nat(p, r), Nat.double(stride))

def if.of2(+bs: List<&2, Word(8n)>, p: Nat, byte: Word(8n)) -> Maybe<&2, Nt.Wd>:
  Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n+p), bs, byte)

def P2T(-A: Data, -B: Type) -> Type:
  Sigma<&2, &1, A, _ => B>

def lt.zero.false(p: Nat, h: K.Yes(Nat.is_lt(p, 0n))) -> K.Yes(False{}):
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

def inv.arrays(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) -> St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m):
  (_, (_, ((_, (_, (_, harr))), _))) = hi
  harr

def same.buf.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +t: U32,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: K.No(U32.is_eq(t, b))) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  -t1 = Mm.Buffers.at(m, t)
  By.maybe(Mm.Buffer, Mm.Buffers.at(m, b), a => @w2: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> {Mm.Buffers.at(m2, t) == t1 : Maybe<&2, Mm.Buffer>}, w2 => K.none.some(Mm.Buffers, {Mm.Buffers.at(m2, t) == t1 : Maybe<&2, Mm.Buffer>}, m2, w2), +d => w2 => {\{Tuple: _ => em => (%em : {Mm.Buffers.at(_, t) == t1 : Maybe<&2, Mm.Buffer>}; W.with.other(m, b, Te2.with_word.bits(d, j, v), t, hne)); \{}} : @hm2: K.P2(K.Yes(Me.Has(d, j)), {W.Written(m, b, j, v, d) == m2 : Mm.Buffers}) -> {Mm.Buffers.at(m2, t) == t1 : Maybe<&2, Mm.Buffer>}}(W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w2)))(w)

def same.buf.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +t: U32,
  p: W.Put(m, b, j, l0, h0, m2), +hne: K.No(U32.is_eq(t, b))) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  {\{Tuple: +c => \{Tuple: w1 => w2 => (%same.buf.write(m, b, j, l0, c, t, w1, hne) : {Mm.Buffers.at(m2, t) == _ : Maybe<&2, Mm.Buffer>}; same.buf.write(c, b, U32.add(j, 1), h0, m2, t, w2, hne)); \{}}; \{}} : @hf2: Sigma<&2, &2, Mm.Buffers, c2 => K.P2({Me.Write(m, b, j, l0) == Some{c2} : Maybe<&2, Mm.Buffers>}, {Me.Write(c2, b, U32.add(j, 1), h0) == Some{m2} : Maybe<&2, Mm.Buffers>})> -> {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}}(W.first(m, b, j, l0, h0, m2, p))

def same.buf.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +t: U32, +hne: K.No(U32.is_eq(t, 0)), l: Lo.Lows(vs, m, m2)) ->
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}:
  match vs l:
    case Nil{} e:
      %e : {Mm.Buffers.at(_, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      %same.buf.write(m, 0, i, x, m1, t, w, hne) : {Mm.Buffers.at(m2, t) == _ : Maybe<&2, Mm.Buffer>}
      same.buf.low(rest, m1, m2, t, hne, more)

# Buffer 2 unchanged and buffer 1 & 2 sizes preserved (for FlatZero and hq_most)
def SameMem(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>},
    K.P2({W.Size(m2, 1) == W.Size(m, 1) : Maybe<&2, U32>},
         {W.Size(m2, 2) == W.Size(m, 2) : Maybe<&2, U32>}))

def same.mem.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameMem(m, m1), h2: SameMem(m1, m2)) -> SameMem(m, m2):
  (a1, (s1_1, s2_1)) = h1
  (a2, (s1_2, s2_2)) = h2
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), a2, a1),
   (Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), W.Size(m, 1), s1_2, s1_1),
    (%s2_1 : {W.Size(m2, 2) == _ : Maybe<&2, U32>}; s2_2)))

def same.mem.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne2: K.No(U32.is_eq(2, b))) -> SameMem(m, m2):
  (same.buf.write(m, b, j, v, m2, 2, w, hne2),
   (W.size(m, b, j, v, m2, 1, w), W.size(m, b, j, v, m2, 2, w)))

def same.mem.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b, j, l0, h0, m2), +hne2: K.No(U32.is_eq(2, b))) -> SameMem(m, m2):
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
    (%s2_1 : {W.Size(m2, 2) == _ : Maybe<&2, U32>}; s2_2)))

def same.flat.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b, j, l0, h0, m2), +hne1: K.No(U32.is_eq(1, b))) -> SameFlat(m, m2):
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
            Aw.At(Md.Steps(k, c, most), m3, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc2, gs, xs, qs)))))>>

def r5.put.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b0, j0, l0, h0, m2), +hb0: K.No(U32.is_eq(0, b0)), r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  %r5 : {Me.Read(m2, 0, 5) == _ : Maybe<&2, U32>}
  W.puts.other(m, b0, j0, l0, h0, m2, 0, 5, p, St.apart.buf(b0, j0, 0, 5, hb0), St.apart.buf(b0, U32.add(j0, 1), 0, 5, hb0))

def r5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)), +hge: Li.Le(6n, k), r5: Ov.Reads(m, 0, 5, 0)) -> Ov.Reads(m2, 0, 5, 0):
  +ne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.F{Li.C{6n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (hge, {==}))))
  %r5 : {Me.Read(m2, 0, 5) == _ : Maybe<&2, U32>}
  W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, ne2))

def re.lo.k(n: Re.Nums, +x: U32, +h: Cd.Word32) -> {Re.Lo(n, Cd.Ref.const{Cd.Word32.k{x}, h}) == x : U32}:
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
  +hj = Li.le([j1, k1, j2, k2], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (hj1, (hj2, {==})))
  (Nat.add(j1, j2), (m2,
    (hj,
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same.mem.trans(m, m1, m2, sm_1, sm_2),
       (hi2,
        %Equal.sym(Md.Cfg, Md.Steps.of2(j1, j2, c, most), Md.Steps.of3(j2, j1, c, most), Hs.steps.add(j1, j2, c, most)) :
          Aw.At(_, m2, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc2, gs, xs, qs);
        hat2))))))

def step.trans(+k1: Nat, +k2: Nat, +n: Re.Nums, +top: Nat, +two: U32, +s1: Nt.State, +vs1: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc1: U32, +acc1: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  st1: StepTo(k1, n, top, two, s1, vs1, cs, bank, c, m, pc1, acc1, gs, xs, qs, most),
  go: @+c1: Md.Cfg -> @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> Inv5(n, top, two, s1, vs1, cs, bank, m1) ->
    Fr.at.Fp(c1, m1, pc1, cs, top, bank, two, acc1, gs, xs, qs) ->
    StepTo(k2, n, top, two, s2, vs2, cs, bank, c1, m1, pc2, acc2, gs, xs, qs, most)) ->
  StepTo(Nat.add(k1, k2), n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (hi1, hat1)))))) = st1
  step.trans.of(k1, k2, j1, n, top, two, s2, vs2, cs, bank, c, m, m1, pc2, acc2, gs, xs, qs, most, hj1, s3_1, sm_1,
    go(Md.Steps(j1, c, most))(m1)(s3_1)(hi1)(hat1))

def wake.turn(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Fr.Turns.of2(two, pc, cs, top, bank, acc, m1, pc2, acc2, m2))))>) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+hi, r5) = hi5
  -t1 = StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  {\{Tuple: +k => \{Tuple: +m12 => \{Tuple: +ws12 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm1 => \{Tuple: r5_1 => hup => (+s3_1 = Bl.same3.low(ws12, m, m12, lw); +sm_1 = same.mem.low(ws12, m, m12, lw); +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws12, m, m12, lw, hgs, hvs, hsp, calm1, hi); {\{Tuple: +m22 => \{Tuple: s3_2 => \{Tuple: sm_2 => \{Tuple: hi2 => turn => (+sp2 = List.length(&2, Fr.Saved, cs); +t2 = Fr.of4.of2(sp2, top, bank); +fp = Fr.Fp(sp2, top, bank); +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), t2, U32.from_nat(sp2), acc, m12, pc2, U32.from_nat(fp), t2, U32.from_nat(sp2), acc2, m22, b, ts, gs, xs, qs, most, hup, turn); (1n+k, (m22, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same.mem.trans(m, m12, m22, sm_1, sm_2), (hi2, %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m22, pc2, U32.from_nat(fp), t2, U32.from_nat(sp2), two, acc2, gs, xs, qs); at2))))))); \{}}; \{}}; \{}}; \{}} : @res2: Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m12, m23), P2T(SameMem(m12, m23), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m23), Fr.Turns.of2(two, pc, cs, top, bank, acc, m12, pc2, acc2, m23))))> -> t1}(body(m12)(ws12)(lw)((hi1, r5_1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t1}(Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat))

# LAW: Ma.Op.set (Reg.put(8 + i, x, ...)) updates register i in Nt.State in <= 2 model steps
def ins.set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hi8: Li.Le(1n+i, 8n), +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  rw: Re.Is(n, w, xl, xh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 58, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State.set(Nt.State{ws, gs, pg, cap, ok}, i, w), vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  +t1: Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +t2 = Nt.State.set(t1, i, w)
  wake.turn(n, top, two, t1, vs, t2, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, +m1 => ws1 => lw => hi1 =>
      {\{Tuple: +hi12 => r5_1 => (+hr1 = inv.room(n, top, two, t1, vs, cs, bank, m1, hi12); +k = Nat.add(8n, i); +hk_end = Li.le([i, Nat.mul(16n, Nat.double(top))], [Li.f.P13()], Li.P{Li.C{1n}, Li.P{Li.C{8n}, Li.V{0n}}}, Li.P{Li.C{64n}, Li.V{1n}}, (hi8, {==})); +hk = Fr.room.fits(m1, top, k, hr1, hk_end); {\{Tuple: +m22 => +hp => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.of6.of2(sp, top, bank); +alt = Fr.of4.of2(sp, top, bank); +k2 = Nat.add(8n, i); +hge6 = Li.le([i], [], Li.C{6n}, Li.P{Li.C{8n}, Li.V{0n}}, {==}); +hp2 : {T.Puts(m1, 0, O.Left(U32.add(8, U32.from_nat(i)), 1n), xl, xh) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, O.Left(U32.add(8, U32.from_nat(i)), 1n), St.At(k2), (%Equal.sym(U32, U32.from_nat(i), Gr.U(i), N.u32.from(i)) : {O.Left(U32.add(8, _), 1n) == O.Left(U32.from_nat(Nat.add(8n, i)), 1n) : U32}; %Equal.sym(U32, U32.from_nat(Nat.add(8n, i)), Gr.U(Nat.add(8n, i)), N.u32.from(Nat.add(8n, i))) : {O.Left(U32.add(8, Gr.U(i)), 1n) == O.Left(_, 1n) : U32}; (%Gr.eq([i], [], Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.V{0n}}}, Gr.G.n{Li.P{Li.C{8n}, Li.V{0n}}}, {==}) : {O.Left(U32.add(8, Gr.U(i)), 1n) == O.Left(_, 1n) : U32}; {==}))) : {T.Puts(m1, 0, _, xl, xh) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); (m22, (Bl.same3.put(m1, 0, St.At(k2), xl, xh, m22, hp, {==}), (same.mem.put(m1, 0, St.At(k2), xl, xh, m22, hp, {==}), ((Wr.inv.put.reg(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m22, i, w, xl, xh, hp, hi8, hgs, hvs, hsp, rw, hi12), r5.put.ctl(m1, k2, xl, xh, m22, hp, hk, hge6, r5_1)), D.none(58, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.add(8, U32.from_nat(i)), xl, xh, fp, m22, fins(m1)(ws1)(lw), Ch.set(two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.add(8, U32.from_nat(i)), xl, xh, yl, yh, m1, m22, hp2), ({==}, {==}))))))); \{}} : @can2: W.Can.two(m1, 0, St.At(Nat.add(8n, i)), xl, xh) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m1, m23), P2T(SameMem(m1, m23), P2T(Inv5(n, top, two, t2, vs, cs, bank, m23), Turns.of2(two, pc, cs, top, bank, acc, m1, m23))))>}(Fr.room.can(m1, top, k, xl, xh, hr1, hk_end))); \{}} : @hi52: Inv5(n, top, two, t1, vs, cs, bank, m1) -> Sigma<&2, &1, Mm.Buffers, m2 => P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, t2, vs, cs, bank, m2), Turns.of2(two, pc, cs, top, bank, acc, m1, m2))))>}(hi1))

def mem.get.set.ne1(+ws: List<&2, Nt.Wd>, b: Nat, +w: Nt.Wd, hne: K.No(Nat.is_eq(b, 1n))) ->
  {Nt.Mem.get(Nt.Wds.set(ws, b, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}:
  match b hne:
    case 0n _:
      {\{Nil: {==}; \{Con: _ => \{Nil: {==}; \{Con: _ => _ => {==}; \{}}}; \{}}} : @ws2: List<&2, Nt.Wd> -> {Nt.Mem.get(Nt.Wds.set(ws2, 0n, w), Nt.Flat.at()) == Nt.Mem.get(ws2, Nt.Flat.at()) : Nt.Wd}}(ws)
    case 1n+0n hf:
      K.ft({Nt.Mem.get(Nt.Wds.set(ws, 1n, w), Nt.Flat.at()) == Nt.Mem.get(ws, Nt.Flat.at()) : Nt.Wd}, hf)
    case 1n+(1n+a) _:
      Wr.mem.get.set.gt1(ws, a, w)

def mem.has.le(+b: Nat, +pg: Nat, h: K.Yes(Nt.Mem.has(b, pg))) -> Li.Le(1n+b, Q.times2(13n, pg)):
  %Dou.mul.times2(13n, pg) : Li.Le(1n+b, _)
  K.lt.le(b, Nat.mul(pg, Nt.Page.words()), h)

def inv.put.mem.any(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +b: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +p: W.Put(m, 1, St.At(b), lo, hi, m2),
  +hb: Li.Le(1n+b, Q.times2(13n, pg)),
  +hne1: K.No(Nat.is_eq(b, 1n)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  hr: Re.Is(n, w, lo, hi),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  -t1 = Nt.Mem.get(Nt.Wds.set(ws, b, w), Nt.Flat.at())
  +fq : K.Yes(N.fits(16n, q)) = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _);
       Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hsz2 : {W.Size(m2, 1) == Some{Te.mul.of2(q)} : Maybe<&2, U32>} =
    %hsz : {W.Size(m2, 1) == _ : Maybe<&2, U32>}
    W.puts.size(m, 1, St.At(b), lo, hi, m2, 1, p)
  +p0 : W.Put(m, 1, St.At(Nat.add(b, 0n)), lo, hi, m2) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : W.Put(m, 1, St.At(_), lo, hi, m2); p)
  +hle_q0 : Li.Le(1n+Nat.add(b, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hws0 : K.Yes(N.fits(31n, Te.add.of5(ws))) =
    (%Equal.sym(Nat, Te.add.of5(ws), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : K.Yes(N.fits(31n, _)); hws)
  +harr2 : St.Arrays(t1, n, m2) =
    (%Equal.sym(Nt.Wd, t1, Nt.Mem.get(ws, Nt.Flat.at()), mem.get.set.ne1(ws, b, w, hne1)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       fws => fa => St.words.put.buf(fws, m, 1, St.At(b), lo, hi, m2, n, 2, 0n, p, {==}, fa),
       fpg => fc => Wr.counts.put.buf(m, 1, St.At(b), lo, hi, m2, 2, 18n, fpg, p, {==}, fc)))
  (Wr.calm.put.buf(m, 1, St.At(b), lo, hi, m2, two, p, {==}, {==}, hcalm),
   (Fr.room.put(m, 1, St.At(b), lo, hi, m2, top, p, hroom),
    ((St.words.put.buf(gs, m, 1, St.At(b), lo, hi, m2, n, 0, 8n, p, {==}, hgs),
      (Rf.words.put.set(ws, b, m, 1, q, lo, hi, m2, n, w, 0n, p0, hsz2, fq, hle_q0, hws0, hr, hmem),
       (Wr.counts.put.buf(m, 1, St.At(b), lo, hi, m2, 1, 16n, pg, p, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (St.words.put.buf(vs, m, 1, St.At(b), lo, hi, m2, n, 0, Fr.fp.of2(cs, top, bank), p, {==}, hvs),
      Wr.calls.put.buf(cs, n, top, m, 1, St.At(b), lo, hi, m2, p, {==}, hcalls)))))

def le.q.fits8(+a0: Nat, +q: Nat, +fq: K.Yes(N.fits(16n, q)), hle: Li.Le(1n+a0, Q.times2(13n, q))) ->
  Q.Yes.fits(a0):
  +f29q = Dou.fits.times2(13n, 16n, q, fq)
  +f29a = N.fits.le(29n, a0, Q.times2(13n, q), Li.le([a0, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle, {==})), f29q)
  Dou.fits.times2(3n, 29n, a0, f29a)

def store.body(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +eb: {b == Nat.add(i, a0) : Nat}, +exl: {xl == Cd.Low8(a0) : U32},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  rw: Re.Is(n, w, yl, yh), hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1),
  ins: S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m2),
      Turns.of2(two, pc, cs, top, bank, acc, m1, m2))))>:
  (+hi1, r5_1) = hi5
  -t3 = U32.add(O.Right(Cd.Low8(a0), 2n), O.Left(U32.from_nat(i), 1n))
  +t2 = O.add.Left2(xl, i)
  {\{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: hsz => _ => (+fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hle_q : Li.Le(1n+b, Q.times2(13n, q)) = K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb, (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _); Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq))); +ha0_q : Li.Le(1n+a0, Q.times2(13n, q)) = Li.le([a0, i, Q.times2(13n, q)], [Li.F{Li.p.C6(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, ((%eb : Li.Le(1n+_, Q.times2(13n, q)); hle_q), {==})); +hf8 = le.q.fits8(a0, q, fq, ha0_q); +eaddr : {t2 == St.At(b) : U32} = (%Equal.sym(U32, xl, Cd.Low8(a0), exl) : {U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)) == St.At(b) : U32}; %Equal.sym(Nat, b, Nat.add(i, a0), eb) : {t3 == St.At(_) : U32}; %K.add.comm(a0, i) : {t3 == St.At(_) : U32}; Rf.cell.addr(a0, i, hf8)); {\{Tuple: +m22 => +hp => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.of6.of2(sp, top, bank); +alt = Fr.of4.of2(sp, top, bank); +hp2 : {T.Puts(m1, 1, t2, yl, yh) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t2, St.At(b), eaddr) : {T.Puts(m1, 1, _, yl, yh) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); (m22, (Bl.same3.put(m1, 1, St.At(b), yl, yh, m22, hp, {==}), (same.mem.put(m1, 1, St.At(b), yl, yh, m22, hp, {==}), ((inv.put.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m22, b, w, yl, yh, hp, hb, hne1, hws, rw, hi1), r5.put.buf(m1, 1, St.At(b), yl, yh, m22, hp, {==}, r5_1)), D.none(55, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), xl, xh, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, U32.from_nat(i), xl, xh, fp, m22, ins, +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te2.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 55, e_ins, pa, pb, U32.from_nat(i), xl, xh, yl, yh, xl, xh, 0, fp, ok, t2, w, fs, fe, fm], m22}; (t2, (w, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.U(), Imp.Add(Imp.Shr(Imp.V(Imp.XL()), 2), Imp.Shl(Imp.V(Imp.PD()), 1)), Imp.Put(1, Imp.V(Imp.U()), Imp.V(Imp.YL()), Imp.Put(1, Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.YHi()), Imp.End())), 55, 55, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 55, e_ins, pa, pb, U32.from_nat(i), xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm], m1, t2, {==}, T.puts(e0 => {e0 == Some{t1} : Run.End()}, 1, Imp.V(Imp.U()), Imp.V(Imp.YL()), Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.YHi()), Imp.End(), 55, 55, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 55, e_ins, pa, pb, U32.from_nat(i), xl, xh, yl, yh, xl, xh, 0, fp, ok, t2, w, fs, fe, fm], m1, t2, yl, yh, m22, {==}, {==}, c => {==}, c => {==}, hp2, {==}))))), ({==}, {==}))))))); \{}} : @can2: W.Can.two(m1, 1, St.At(b), yl, yh) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m1, m23), P2T(SameMem(m1, m23), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m23), Turns.of2(two, pc, cs, top, bank, acc, m1, m23))))>}(Rf.buf.can(m1, 1, q, b, yl, yh, hsz, fq, hle_q))); \{}}; \{}}; \{}}; \{}} : @hcnt2: St.Counts(m1, 1, 16n, pg) -> Sigma<&2, &1, Mm.Buffers, m25 => P2T(Bl.Same3(m1, m25), P2T(SameMem(m1, m25), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, m25), Turns.of2(two, pc, cs, top, bank, acc, m1, m25))))>}(inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi1))

# LAW: Ma.Op.store writes word w to cell/address slot b = i + a0 in buffer 1 in <= 2 model steps
def ins.store(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a_wd: Nt.Wd, +i: Nat, +b: Nat, +w: Nt.Wd, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  +hplus: {Nt.Wd.plus(Some{a_wd}, i) == Some{b} : Maybe<&2, Nat>},
  +hhas: K.Yes(Nt.Mem.has(b, pg)),
  +hne1: K.No(Nat.is_eq(b, 1n)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  ra: Re.Is(n, a_wd, xl, xh), rw: Re.Is(n, w, yl, yh),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 55, e_ins, U32.from_nat(i), xl, xh, yl, yh)) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  {\{Tuple: a03 => \{Tuple: eb => exl => (+hb = mem.has.le(b, pg, hhas); wake.turn(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most, hgs, hvs, hsp, htop, hi5, hat, +m12 => ws12 => lw => hi1 => store.body(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, a03, i, b, w, e_ins, xl, xh, yl, yh, m12, pc, acc, eb, exl, hb, hne1, hws, rw, hi1, fins(m12)(ws12)(lw)))); \{}}; \{}} : @hlo2: Sigma<&2, &2, Nat, a04 => K.P2({b == Nat.add(i, a04) : Nat}, {xl == Cd.Low8(a04) : U32})> -> StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most)}({\{Nt.Wd.adr: +a0 => hp => \{Tuple: _ => \{Tuple: elo => _ => (a0, (Equal.sym(Nat, Nat.add(i, a0), b, K.some.inj(Nat, Nat.add(i, a0), b, hp)), (%re.lo.k(n, Cd.Low8(a0), Cd.Word32.k{Te.shrn.of2(a0)}) : {xl == _ : U32}; elo))); \{}}; \{}}; \{Nt.Wd.ptr: t => d => +a0 => u => hp => \{Tuple: _ => \{Tuple: elo => _ => (a0, (Equal.sym(Nat, Nat.add(i, a0), b, K.some.inj(Nat, Nat.add(i, a0), b, hp)), (%re.lo.k(n, Cd.Low8(a0), Cd.Ptr.high(t, d, u)) : {xl == _ : U32}; elo))); \{}}; \{}}; \{Nt.Wd.ctor: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.odd: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.lab: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.rfl: hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.opq: hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.nil: hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.nat: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.word: _ => _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.u32: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.fun: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.exp: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.none: hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.hdr: _ => _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.fwd: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.num: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.arr: _ => _ => _ => _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.flat: _ => _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.slot: _ => _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{Nt.Wd.raw: _ => hp => _ => K.none.some(Nat, Sigma<&2, &2, Nat, a0 => K.P2({b == Nat.add(i, a0) : Nat}, {xl == Cd.Low8(a0) : U32})>, b, hp); \{}}}}}}}}}}}}}}}}}}}}}} : @a_wd2: Nt.Wd -> @hplus2: {Nt.Wd.plus(Some{a_wd2}, i) == Some{b} : Maybe<&2, Nat>} -> @ra2: Re.Is(n, a_wd2, xl, xh) -> Sigma<&2, &2, Nat, a02 => K.P2({b == Nat.add(i, a02) : Nat}, {xl == Cd.Low8(a02) : U32})>}(a_wd, hplus, ra))

# LAW: Ma.Op.add into scratch local d >= len(vs) stores (xl + yl, xh) while keeping Inv5 unchanged
def put.add(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +e_ins: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd_top: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 7, e_ins, U32.from_nat(d), xl, xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameMem(m, m2),
      K.P2({Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>},
        K.P2(Inv5(n, top, two, s, vs, cs, bank, m2),
          K.P2(W.Holds(m2, 0, St.At(Nat.add(d, Fr.fp.of2(cs, top, bank))), U32.add(xl, yl), xh),
            at.Steps(k, c, most, m2, pc, cs, top, bank, two, acc, gs_h, xs, qs)))))))>>:
  (+hi, r5) = hi5
  -t2 = St.At(Nat.add(d, Fr.fp.of2(cs, top, bank)))
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd_top, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  {\{Tuple: w2252 => \{Tuple: +hr0 => w2253 => \{Tuple: +k4 => \{Tuple: +m12 => \{Tuple: +ws12 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm1 => \{Tuple: r5_1 => hup => (+sp4 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp4, top, bank); +s3_1 = Bl.same3.low(ws12, m, m12, lw); +sm_1 = same.mem.low(ws12, m, m12, lw); +s1_1 = same.buf.low(ws12, m, m12, 1, {==}, lw); +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd_top, {==}))); +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws12, m, m12, lw, hgs, hvs, hsp, calm1, (w2252, (hr0, w2253))); +hr1 = Fr.room.low(ws12, m, m12, top, lw, hr0); +slot = Nat.add(d, fp); +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp4, top, bank, d, hsp, hd_top)) : Li.Le(1n+slot, Fr.Frame.end(top))}; +hfit = Fr.room.fits(m12, top, slot, hr1, hlt_end); {\{Tuple: +m22 => +hp => (+sp3 = List.length(&2, Fr.Saved, cs); +t1 = Fr.of4.of2(sp3, top, bank); +fp3 = Fr.Fp(sp3, top, bank); +slot2 = Nat.add(d, fp3); +hp2 : {T.Puts(m12, 0, S.Place.of2(fp3, d), U32.add(xl, yl), xh) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, S.Place.of2(fp3, d), St.At(slot2), Sp.place.comm(fp3, d)) : {T.Puts(m12, 0, _, U32.add(xl, yl), xh) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); turn = D.one(7, two, pc, U32.from_nat(fp3), t1, U32.from_nat(sp3), acc, e_ins, U32.from_nat(d), xl, xh, yl, yh, m12, False{}, U32.add(pc, 4), U32.from_nat(fp3), t1, U32.from_nat(sp3), acc, U32.from_nat(d), U32.add(xl, yl), xh, U32.from_nat(fp3), m12, m22, fins(m12)(ws12)(lw), V.add(xl, xh, yl, yh, m12)(two)(pc)(U32.from_nat(fp3))(t1)(U32.from_nat(sp3))(acc)(e_ins)(U32.from_nat(d)), ({==}, {==}), hp2); +at2 = Aw.going(Md.Steps(k4, c, most), left, two, pc, U32.from_nat(fp3), t1, U32.from_nat(sp3), acc, m12, U32.add(pc, 4), U32.from_nat(fp3), t1, U32.from_nat(sp3), acc, m22, b, ts, gs_h, xs, qs, most, hup, turn); (1n+k4, (m22, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), Bl.same3.put(m12, 0, St.At(slot2), U32.add(xl, yl), xh, m22, hp, {==}), s3_1), (same.mem.trans(m, m12, m22, sm_1, same.mem.put(m12, 0, St.At(slot2), U32.add(xl, yl), xh, m22, hp, {==})), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 1), Mm.Buffers.at(m12, 1), Mm.Buffers.at(m, 1), same.buf.put(m12, 0, St.At(slot2), U32.add(xl, yl), xh, m22, 1, hp, {==}), s1_1), ({\{Tuple: \{Tuple: calm => \{Tuple: +hr => \{Tuple: his => \{Tuple: hloc => hcalls => r52 => (+sp2 = List.length(&2, Fr.Saved, cs); +fp2 = Fr.Fp(sp2, top, bank); +k3 = Nat.add(d, fp2); +hlt_end2 = {(%K.add.comm(fp2, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp2, top, bank, d, hsp, hd_top)) : Li.Le(1n+k3, Fr.Frame.end(top))}; +hk2 = Fr.room.fits(m12, top, k3, hr, hlt_end2); +hge64 = Li.le([d, fp2], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{64n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp2, top, bank), {==})); +hge6 = Li.le([k3], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.V{0n}, (hge64, {==})); +hge20 = Li.le([k3], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{20n}, Li.V{0n}, (hge64, {==})); +hgs_k = Li.le([St.length.of2(s), k3], [Li.F{Li.V{0n}, Li.C{8n}}, Li.F{Li.C{64n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{8n}}, Li.V{1n}, (hgs, (hge64, {==}))); +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), d, fp2], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{2n}}, (hvs_d, {==})); +hge_base = Li.le([Fr.Base(sp2, top), fp2, d], [Li.F{Li.V{0n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.V{2n}, Li.V{1n}}, (Fr.fp.ge.base(sp2, top, bank), {==})); +hsp16 = Li.le([sp2], [Li.f.V()], Li.V{0n}, Li.C{16n}, (hsp, {==})); ((St.calm.put.ctl(m12, k3, U32.add(xl, yl), xh, m22, two, hp, hk2, hge6, calm), (Fr.room.put(m12, 0, St.At(k3), U32.add(xl, yl), xh, m22, top, hp, hr), (St.is.put.ctl(m12, k3, U32.add(xl, yl), xh, m22, n, s, hp, hk2, hge20, hgs_k, his), (St.words.put.above(vs, m12, 0, k3, U32.add(xl, yl), xh, m22, n, fp2, hp, hk2, hvs_k, hloc), Fr.calls.put.above(cs, n, top, m12, k3, U32.add(xl, yl), xh, m22, hp, hk2, hsp16, hge_base, hcalls))))), r5.put.ctl(m12, k3, U32.add(xl, yl), xh, m22, hp, hk2, hge6, r52))); \{}}; \{}}; \{}}; \{}}; \{}} : @hi52: Inv5(n, top, two, s, vs, cs, bank, m12) -> Inv5(n, top, two, s, vs, cs, bank, m22)}((hi1, r5_1)), (W.puts.there(m12, 0, St.At(slot2), U32.add(xl, yl), xh, m22, St.at.ne.next(slot2, hfit), hp), %Equal.sym(Md.Cfg, Md.Steps(1n+k4, c, most), Md.Step.Steps(k4, c, most), Sp.steps.succ(k4, c, most)) : Aw.At(_, m22, U32.add(pc, 4), U32.from_nat(fp3), t1, U32.from_nat(sp3), two, acc, gs_h, xs, qs); at2))))))))); \{}} : @can2: W.Can.two(m12, 0, t2, U32.add(xl, yl), xh) -> Sigma<&2, &2, Nat, k2 => Sigma<&2, &2, Mm.Buffers, m23 => K.P2(L.Le(k2, 2n), K.P2(Bl.Same3(m, m23), K.P2(SameMem(m, m23), K.P2({Mm.Buffers.at(m23, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, K.P2(Inv5(n, top, two, s, vs, cs, bank, m23), K.P2(W.Holds(m23, 0, t2, U32.add(xl, yl), xh), at.Steps(k2, c, most, m23, pc, cs, top, bank, two, acc, gs_h, xs, qs)))))))>>}(Fr.room.can(m12, top, slot, U32.add(xl, yl), xh, hr1, hlt_end))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m) -> @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs_h, xs, qs, most) -> Sigma<&2, &2, Nat, k5 => Sigma<&2, &2, Mm.Buffers, m25 => K.P2(L.Le(k5, 2n), K.P2(Bl.Same3(m, m25), K.P2(SameMem(m, m25), K.P2({Mm.Buffers.at(m25, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}, K.P2(Inv5(n, top, two, s, vs, cs, bank, m25), K.P2(W.Holds(m25, 0, t2, U32.add(xl, yl), xh), at.Steps(k5, c, most, m25, pc, cs, top, bank, two, acc, gs_h, xs, qs)))))))>>}(hi, Hs.wake5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat))

# 3b. Byte-in-word patching algebra for Ma.Op.put

def Cat4B(b0: Word(8n), b1: Word(8n), b2: Word(8n), b3: Word(8n)) -> Word(32n):
  Wd.cat(16n, 16n, Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, b2, b3))

def Cat4B.of5(b: Word(8n)) -> Word(32n):
  Cat4B(Word.zero(8n), Word.zero(8n), Word.zero(8n), b)


def Cat4B.of4(b: Word(8n)) -> Word(32n):
  Cat4B(Word.zero(8n), Word.zero(8n), b, Word.zero(8n))


def Cat4B.of3(b: Word(8n)) -> Word(32n):
  Cat4B(Word.zero(8n), b, Word.zero(8n), Word.zero(8n))


def Cat4B.of2(b: Word(8n)) -> Word(32n):
  Cat4B(b, Word.zero(8n), Word.zero(8n), Word.zero(8n))


def B0(w: Word(32n)) -> Word(8n):
  Te.low.low(w)

def B1(w: Word(32n)) -> Word(8n):
  Te.high.low(w)

def B2(w: Word(32n)) -> Word(8n):
  Te.low.high(w)

def B3(w: Word(32n)) -> Word(8n):
  Te.high.high(w)

def Cat4B.B0(+w: Word(32n)) -> Word(32n):
  Cat4B(B0(w), B1(w), B2(w), B3(w))


def cat4b.eta(+w: Word(32n)) -> {Cat4B.B0(w) == w : Word(32n)}:
  +t1 = Sd.Word.low(16n, 16n, w)
  %Equal.sym(Word(16n), Wd.cat(8n, 8n, B0(w), B1(w)), t1, Wd.cat.eta(8n, 8n, t1)) :
    {Wd.cat(16n, 16n, _, Wd.cat(8n, 8n, B2(w), B3(w))) == w : Word(32n)}
  %Equal.sym(Word(16n), Wd.cat(8n, 8n, B2(w), B3(w)), Sd.Word.high(16n, 16n, w), Wd.cat.eta(8n, 8n, Sd.Word.high(16n, 16n, w))) :
    {Wd.cat(16n, 16n, t1, _) == w : Word(32n)}
  Wd.cat.eta(16n, 16n, w)

def four.cat4b(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +r: Re.Bs()) ->
  {Re.Four(U32{Cat4B(b0, b1, b2, b3)}, r) == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}:
  -t3 = Sd.Word.high(16n, 16n, Cat4B(b0, b1, b2, b3))
  +t2 = Wd.cat(8n, 8n, b0, b1)
  -t5 = Sd.Word.high(8n, 8n, t2)
  -t1 = Wd.cat(8n, 8n, b2, b3)
  -t6 = Sd.Word.low(8n, 8n, t1)
  -t4 = Sd.Word.high(8n, 8n, t1)
  %Equal.sym(Word(16n), Sd.Word.low(16n, 16n, Cat4B(b0, b1, b2, b3)), t2, Wd.low.cat(16n, 16n, t2, t1)) :
    {Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), Con{Sd.Word.low(8n, 8n, t3), Con{Sd.Word.high(8n, 8n, t3), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(16n), t3, t1, Wd.high.cat(16n, 16n, t2, t1)) :
    {Con{Sd.Word.low(8n, 8n, t2), Con{t5, Con{Sd.Word.low(8n, 8n, _), Con{Sd.Word.high(8n, 8n, _), r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), Sd.Word.low(8n, 8n, t2), b0, Wd.low.cat(8n, 8n, b0, b1)) :
    {Con{_, Con{t5, Con{t6, Con{t4, r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), t5, b1, Wd.high.cat(8n, 8n, b0, b1)) :
    {Con{b0, Con{_, Con{t6, Con{t4, r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), t6, b2, Wd.low.cat(8n, 8n, b2, b3)) :
    {Con{b0, Con{b1, Con{_, Con{t4, r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  %Equal.sym(Word(8n), t4, b3, Wd.high.cat(8n, 8n, b2, b3)) :
    {Con{b0, Con{b1, Con{b2, Con{_, r}}}} == Con{b0, Con{b1, Con{b2, Con{b3, r}}}} : Re.Bs()}
  {==}

def and.cat4b(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Word.and(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)) == Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3)) : Word(32n)}:
  -t4 = Wd.cat(8n, 8n, Word.and(8n, a0, b0), Word.and(8n, a1, b1))
  -t3 = Word.and(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1))
  -t2 = Word.and(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))
  -t1 = Cat4B(Word.and(8n, a0, b0), Word.and(8n, a1, b1), Word.and(8n, a2, b2), Word.and(8n, a3, b3))
  Equal.trans(Word(32n), Word.and(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)),
    Wd.cat(16n, 16n, t3, t2),
    t1,
    Wd.and.cat(16n, 16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)),
    (%Equal.sym(Word(16n), t3, t4, Wd.and.cat(8n, 8n, a0, b0, a1, b1)) :
      {Wd.cat(16n, 16n, _, t2) == t1 : Word(32n)};
     %Equal.sym(Word(16n), t2, Wd.cat(8n, 8n, Word.and(8n, a2, b2), Word.and(8n, a3, b3)), Wd.and.cat(8n, 8n, a2, b2, a3, b3)) :
      {Wd.cat(16n, 16n, t4, _) == t1 : Word(32n)};
     {==}))

def or.cat4b(+a0: Word(8n), +a1: Word(8n), +a2: Word(8n), +a3: Word(8n), +b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n)) ->
  {Word.or(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)) == Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3)) : Word(32n)}:
  -t4 = Wd.cat(8n, 8n, Word.or(8n, a0, b0), Word.or(8n, a1, b1))
  -t3 = Word.or(16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1))
  -t2 = Word.or(16n, Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3))
  -t1 = Cat4B(Word.or(8n, a0, b0), Word.or(8n, a1, b1), Word.or(8n, a2, b2), Word.or(8n, a3, b3))
  Equal.trans(Word(32n), Word.or(32n, Cat4B(a0, a1, a2, a3), Cat4B(b0, b1, b2, b3)),
    Wd.cat(16n, 16n, t3, t2),
    t1,
    Wd.or.cat(16n, 16n, Wd.cat(8n, 8n, a0, a1), Wd.cat(8n, 8n, b0, b1), Wd.cat(8n, 8n, a2, a3), Wd.cat(8n, 8n, b2, b3)),
    (%Equal.sym(Word(16n), t3, t4, Wd.or.cat(8n, 8n, a0, b0, a1, b1)) :
      {Wd.cat(16n, 16n, _, t2) == t1 : Word(32n)};
     %Equal.sym(Word(16n), t2, Wd.cat(8n, 8n, Word.or(8n, a2, b2), Word.or(8n, a3, b3)), Wd.or.cat(8n, 8n, a2, b2, a3, b3)) :
      {Wd.cat(16n, 16n, t4, _) == t1 : Word(32n)};
     {==}))

def resize8.cat4b(b: Word(8n)) -> {Sd.Word.resize(8n, 32n, b) == Cat4B.of2(b) : Word(32n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl8.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 8n) == U32{Cat4B.of3(b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl16.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 16n) == U32{Cat4B.of4(b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shl24.cat4b(b: Word(8n)) -> {O.Left(U32{Sd.Word.resize(8n, 32n, b)}, 24n) == U32{Cat4B.of5(b)} : U32}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def PutByte(l: U32, y1: U32, +sh: Nat) -> U32:
  U32.or(U32.and(l, U32.xor(O.Left(255, sh), 4294967295)), O.Left(y1, sh))

def put.b0(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 0n) == U32{Cat4B(byte, b1, b2, b3)} : U32}:
  -t6 = Word.and(8n, b1, Wd.ones(8n))
  -t5 = Cat4B.of2(byte)
  -t4 = Word.and(8n, b2, Wd.ones(8n))
  -t3 = Word.and(32n, Cat4B(b0, b1, b2, b3), Cat4B(Word.zero(8n), Wd.ones(8n), Wd.ones(8n), Wd.ones(8n)))
  -t2 = Word.and(8n, b3, Wd.ones(8n))
  -t1 = Cat4B(byte, b1, b2, b3)
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, byte), t5, resize8.cat4b(byte)) :
    {U32{Word.or(32n, t3, _)} == U32{t1} : U32}
  %Equal.sym(Word(32n), t3,
    Cat4B(Word.and(8n, b0, Word.zero(8n)), t6, t4, t2),
    and.cat4b(b0, b1, b2, b3, Word.zero(8n), Wd.ones(8n), Wd.ones(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Word.zero(8n)), Word.zero(8n), Wd.and.zero(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, t6, t4, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t6, b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), _, t4, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t4, b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), b1, _, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t2, b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(Word.zero(8n), b1, b2, _), t5)} == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(Word.zero(8n), b1, b2, b3), t5),
    Cat4B(Word.or(8n, Word.zero(8n), byte), Te.or.of3(b1), Te.or.of3(b2), Te.or.of3(b3)),
    or.cat4b(Word.zero(8n), b1, b2, b3, byte, Word.zero(8n), Word.zero(8n), Word.zero(8n))) :
    {U32{_} == U32{t1} : U32}
  %Equal.sym(Word(8n), Word.or(8n, Word.zero(8n), byte), byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(_, Te.or.of3(b1), Te.or.of3(b2), Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b1), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(byte, _, Te.or.of3(b2), Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b2), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(byte, b1, _, Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b3), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(byte, b1, b2, _)} == U32{t1} : U32}
  {==}

def put.b1(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n) == U32{Cat4B(b0, byte, b2, b3)} : U32}:
  -t7 = Cat4B(Wd.ones(8n), Word.zero(8n), Wd.ones(8n), Wd.ones(8n))
  -t6 = Word.and(8n, b1, Word.zero(8n))
  -t5 = Word.or(8n, Word.zero(8n), byte)
  -t4 = Cat4B.of3(byte)
  -t3 = Word.and(8n, b2, Wd.ones(8n))
  -t2 = Word.and(8n, b3, Wd.ones(8n))
  -t1 = Cat4B(b0, byte, b2, b3)
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{t4}, shl8.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{t7}), _) == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), t7),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), t6, t3, t2),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Word.zero(8n), Wd.ones(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, t4)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, t6, t3, t2), t4)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t6, Word.zero(8n), Wd.and.zero(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, t3, t2), t4)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t3, b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, Word.zero(8n), _, t2), t4)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t2, b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, Word.zero(8n), b2, _), t4)} == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, Word.zero(8n), b2, b3), t4),
    Cat4B(Te.or.of3(b0), t5, Te.or.of3(b2), Te.or.of3(b3)),
    or.cat4b(b0, Word.zero(8n), b2, b3, Word.zero(8n), byte, Word.zero(8n), Word.zero(8n))) :
    {U32{_} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b0), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, t5, Te.or.of3(b2), Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), t5, byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, _, Te.or.of3(b2), Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b2), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(b0, byte, _, Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b3), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(b0, byte, b2, _)} == U32{t1} : U32}
  {==}

def put.b2(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 16n) == U32{Cat4B(b0, b1, byte, b3)} : U32}:
  -t7 = Word.and(8n, b1, Wd.ones(8n))
  -t6 = Cat4B(Wd.ones(8n), Wd.ones(8n), Word.zero(8n), Wd.ones(8n))
  -t5 = Cat4B.of4(byte)
  -t4 = Word.and(8n, b2, Word.zero(8n))
  -t3 = Word.or(8n, Word.zero(8n), byte)
  -t2 = Word.and(8n, b3, Wd.ones(8n))
  -t1 = Cat4B(b0, b1, byte, b3)
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 16n), U32{t5}, shl16.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{t6}), _) == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), t6),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), t7, t4, t2),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Wd.ones(8n), Word.zero(8n), Wd.ones(8n))) :
    {U32{Word.or(32n, _, t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, t7, t4, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t7, b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, t4, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t4, Word.zero(8n), Wd.and.zero(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, b1, _, t2), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t2, b3, Wd.and.ones(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, b1, Word.zero(8n), _), t5)} == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, b1, Word.zero(8n), b3), t5),
    Cat4B(Te.or.of3(b0), Te.or.of3(b1), t3, Te.or.of3(b3)),
    or.cat4b(b0, b1, Word.zero(8n), b3, Word.zero(8n), Word.zero(8n), byte, Word.zero(8n))) :
    {U32{_} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b0), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, Te.or.of3(b1), t3, Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b1), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(b0, _, t3, Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), t3, byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, b1, _, Te.or.of3(b3))} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b3), b3, Wd.or.zero(8n, b3)) :
    {U32{Cat4B(b0, b1, byte, _)} == U32{t1} : U32}
  {==}

def put.b3(+b0: Word(8n), +b1: Word(8n), +b2: Word(8n), +b3: Word(8n), +byte: Word(8n)) ->
  {PutByte(U32{Cat4B(b0, b1, b2, b3)}, U32{Sd.Word.resize(8n, 32n, byte)}, 24n) == U32{Cat4B(b0, b1, b2, byte)} : U32}:
  -t7 = Word.and(8n, b1, Wd.ones(8n))
  -t6 = Cat4B(Wd.ones(8n), Wd.ones(8n), Wd.ones(8n), Word.zero(8n))
  -t5 = Cat4B.of5(byte)
  -t4 = Word.and(8n, b2, Wd.ones(8n))
  -t3 = Word.and(8n, b3, Word.zero(8n))
  -t2 = Word.or(8n, Word.zero(8n), byte)
  -t1 = Cat4B(b0, b1, b2, byte)
  %Equal.sym(U32, O.Left(U32{Sd.Word.resize(8n, 32n, byte)}, 24n), U32{t5}, shl24.cat4b(byte)) :
    {U32.or(U32.and(U32{Cat4B(b0, b1, b2, b3)}, U32{t6}), _) == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.and(32n, Cat4B(b0, b1, b2, b3), t6),
    Cat4B(Word.and(8n, b0, Wd.ones(8n)), t7, t4, t3),
    and.cat4b(b0, b1, b2, b3, Wd.ones(8n), Wd.ones(8n), Wd.ones(8n), Word.zero(8n))) :
    {U32{Word.or(32n, _, t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Word.and(8n, b0, Wd.ones(8n)), b0, Wd.and.ones(8n, b0)) :
    {U32{Word.or(32n, Cat4B(_, t7, t4, t3), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t7, b1, Wd.and.ones(8n, b1)) :
    {U32{Word.or(32n, Cat4B(b0, _, t4, t3), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t4, b2, Wd.and.ones(8n, b2)) :
    {U32{Word.or(32n, Cat4B(b0, b1, _, t3), t5)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t3, Word.zero(8n), Wd.and.zero(8n, b3)) :
    {U32{Word.or(32n, Cat4B(b0, b1, b2, _), t5)} == U32{t1} : U32}
  %Equal.sym(Word(32n), Word.or(32n, Cat4B(b0, b1, b2, Word.zero(8n)), t5),
    Cat4B(Te.or.of3(b0), Te.or.of3(b1), Te.or.of3(b2), t2),
    or.cat4b(b0, b1, b2, Word.zero(8n), Word.zero(8n), Word.zero(8n), Word.zero(8n), byte)) :
    {U32{_} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b0), b0, Wd.or.zero(8n, b0)) :
    {U32{Cat4B(_, Te.or.of3(b1), Te.or.of3(b2), t2)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b1), b1, Wd.or.zero(8n, b1)) :
    {U32{Cat4B(b0, _, Te.or.of3(b2), t2)} == U32{t1} : U32}
  %Equal.sym(Word(8n), Te.or.of3(b2), b2, Wd.or.zero(8n, b2)) :
    {U32{Cat4B(b0, b1, _, t2)} == U32{t1} : U32}
  %Equal.sym(Word(8n), t2, byte, Wd.zero.or(8n, byte)) :
    {U32{Cat4B(b0, b1, b2, _)} == U32{t1} : U32}
  {==}

# Place.of(x, a) arithmetic: 8*a + x == 8*b + j with j < 8
def place.of.arith(x: Nat, +a: Nat) ->
  Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, j =>
    K.P2({Nt.Place.of(x, a) == Nt.Place{b, j} : Nt.Place},
      K.P2(K.Yes(Nat.is_lt(j, 8n)), {Nat.add(Q.times2(3n, a), x) == Nat.add(Q.times2(3n, b), j) : Nat}))>>:
  match x:
    case 8n++p:
      -t2 = Nat.add(Nat.double(Nat.double(Nat.double(1n+a))), p)
      -t1 = Nat.add(Q.times2(3n, a), 8n+p)
      {\{Tuple: +b2 => \{Tuple: +j2 => \{Tuple: ep => \{Tuple: hlt => eq => (+e8 : {Nat.add(Q.times2(3n, 1n+a), p) == t1 : Nat} = (%Q.times2.out(2n, 1n+a) : {Nat.add(_, p) == t1 : Nat}; %Q.times2.out(1n, 1n+a) : {Nat.add(Nat.double(_), p) == t1 : Nat}; %Q.times2.out(0n, 1n+a) : {Nat.add(Nat.double(Nat.double(_)), p) == t1 : Nat}; %Q.times2.out(2n, a) : {t2 == Nat.add(_, 8n+p) : Nat}; %Q.times2.out(1n, a) : {t2 == Nat.add(Nat.double(_), 8n+p) : Nat}; %Q.times2.out(0n, a) : {t2 == Nat.add(Nat.double(Nat.double(_)), 8n+p) : Nat}; Li.eq([Te.double.of2(a), p], [], Li.P{Li.C{8n}, Li.P{Li.V{0n}, Li.V{1n}}}, Li.P{Li.V{0n}, Li.P{Li.C{8n}, Li.V{1n}}}, {==})); (b2, (j2, (ep, (hlt, (%e8 : {_ == Nat.add(Q.times2(3n, b2), j2) : Nat}; eq)))))); \{}}; \{}}; \{}}; \{}} : @res2: Sigma<&2, &2, Nat, b3 => Sigma<&2, &2, Nat, j3 => K.P2({Nt.Place.of(p, 1n+a) == Nt.Place{b3, j3} : Nt.Place}, K.P2(K.Yes(Nat.is_lt(j3, 8n)), {Nat.add(Q.times2(3n, 1n+a), p) == Nat.add(Q.times2(3n, b3), j3) : Nat}))>> -> Sigma<&2, &2, Nat, b3 => Sigma<&2, &2, Nat, j3 => K.P2({Nt.Place.of(8n+p, a) == Nt.Place{b3, j3} : Nt.Place}, K.P2(K.Yes(Nat.is_lt(j3, 8n)), {t1 == Nat.add(Q.times2(3n, b3), j3) : Nat}))>>}(place.of.arith(p, 1n+a))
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

def times2_3.bits(+b: Nat) -> {N.from(32n, Q.times2(3n, b)) == WCon{False{}, WCon{False{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}:
  -t1 = N.from(29n, b)
  %Q.times2.out(2n, b) : {N.from(32n, _) == WCon{False{}, WCon{False{}, WCon{False{}, t1}}} : Word(32n)}
  %Q.times2.out(1n, b) : {N.from(32n, Nat.double(_)) == WCon{False{}, WCon{False{}, WCon{False{}, t1}}} : Word(32n)}
  %Q.times2.out(0n, b) : {N.from(32n, Nat.double(Nat.double(_))) == WCon{False{}, WCon{False{}, WCon{False{}, t1}}} : Word(32n)}
  %Wd.con.eq(31n, False{}, N.from(31n, Nat.double(Nat.double(b))), WCon{False{}, WCon{False{}, t1}},
      (%Wd.con.eq(30n, False{}, N.from(30n, Nat.double(b)), WCon{False{}, t1}, Q.from.double(b, 29n)) : {N.from(31n, Nat.double(Nat.double(b))) == _ : Word(31n)}; Q.from.double(Nat.double(b), 30n))) : {N.from(32n, Te.double.of2(b)) == _ : Word(32n)}
  Q.from.double(Nat.double(Nat.double(b)), 31n)

def shl3.low5(+c0: Bool, +c1: Bool, +c2: Bool, t: Word(29n)) ->
  {U32.and(O.Left(U32{WCon{c0, WCon{c1, WCon{c2, t}}}}, 3n), 31) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, Word.zero(27n)}}}}}} : U32}:
  match t:
    case WCon{+t0, WCon{+t1, WCon{+t2, WCon{+t3, WCon{+t4, WCon{+t5, WCon{+t6, WCon{+t7, WCon{+t8, WCon{+t9, WCon{+t10, WCon{+t11, WCon{+t12, WCon{+t13, WCon{+t14, WCon{+t15, WCon{+t16, WCon{+t17, WCon{+t18, WCon{+t19, WCon{+t20, WCon{+t21, WCon{+t22, WCon{+t23, WCon{+t24, WCon{+t25, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      -t26 = Word.zero(27n)
      +w27 : Word(27n) = WCon{c2, WCon{t0, WCon{t1, WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, WCon{t7, WCon{t8, WCon{t9, WCon{t10, WCon{t11, WCon{t12, WCon{t13, WCon{t14, WCon{t15, WCon{t16, WCon{t17, WCon{t18, WCon{t19, WCon{t20, WCon{t21, WCon{t22, WCon{t23, WCon{t24, WCon{t25, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      %Equal.sym(Word(27n), Word.and(27n, w27, t26), t26, Wd.and.zero(27n, w27)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{Bool.and(c0, True{}), WCon{Bool.and(c1, True{}), _}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, t26}}}}}} : U32}
      %Equal.sym(Bool, Bool.and(c0, True{}), c0, K.and.t(c0)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{_, WCon{Bool.and(c1, True{}), t26}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, t26}}}}}} : U32}
      %Equal.sym(Bool, Bool.and(c1, True{}), c1, K.and.t(c1)) :
        {U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{_, t26}}}}}} == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{c0, WCon{c1, t26}}}}}} : U32}
      {==}

def shr2.low3(+c0: Bool, +c1: Bool, +c2: Bool, +b: Nat, +hb: K.Yes(N.fits(29n, b))) ->
  {O.Right(U32{WCon{c0, WCon{c1, WCon{c2, N.from(29n, b)}}}}, 2n) == pick.At(c2, b) : U32}:
  -t3 = N.from(32n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))
  -t2 = N.from(29n, b)
  -t1 = Gr.U(Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))
  +ew : {U32{WCon{c0, WCon{c1, WCon{c2, t2}}}} == t1 : U32} =
    %Equal.sym(Word(32n), t3, WCon{c0, WCon{c1, WCon{c2, t2}}},
        (%Wd.con.eq(31n, c0, N.from(31n, Q.bit(c1, Q.bit(c2, b))), WCon{c1, WCon{c2, t2}},
            (%Wd.con.eq(30n, c1, N.from(30n, Q.bit(c2, b)), WCon{c2, t2}, Q.from.bit(c2, b, 29n)) : {N.from(31n, Q.bit(c1, Q.bit(c2, b))) == _ : Word(31n)}; Q.from.bit(c1, Q.bit(c2, b), 30n))) : {t3 == _ : Word(32n)}; Q.from.bit(c0, Q.bit(c1, Q.bit(c2, b)), 31n))) : {U32{WCon{c0, WCon{c1, WCon{c2, t2}}}} == U32{_} : U32}
    {==}
  +hf = Q.fits.bit(c0, Q.bit(c1, Q.bit(c2, b)), 31n, Q.fits.bit(c1, Q.bit(c2, b), 30n, Q.fits.bit(c2, b, 29n, hb)))
  +eh : {Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))) == Q.bit(c2, b) : Nat} =
    %Q.bit.half(c1, Q.bit(c2, b)) : {Q.half(Q.half(Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))) == _ : Nat}
    %Q.bit.half(c0, Q.bit(c1, Q.bit(c2, b))) : {Q.half(Q.half(Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))) == Q.half(_) : Nat}
    {==}
  %Equal.sym(U32, U32{WCon{c0, WCon{c1, WCon{c2, t2}}}}, t1, ew) :
    {O.Right(_, 2n) == pick.At(c2, b) : U32}
  %Equal.sym(U32, O.Right(t1, 2n), Gr.U(Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b))))), Nu.right(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b))), hf)) :
    {_ == pick.At(c2, b) : U32}
  %Equal.sym(Nat, Q.halved(2n, Q.bit(c0, Q.bit(c1, Q.bit(c2, b)))), Q.bit(c2, b), eh) :
    {Gr.U(_) == pick.At(c2, b) : U32}
  By.bool(c2, c22 => {Gr.U(Q.bit(c22, b)) == pick.At(c22, b) : U32}, Equal.sym(U32, U32.add(St.At(b), 1), Gr.U(1n+Nat.double(b)), St.at.next.u(b)), Equal.sym(U32, St.At(b), Gr.U(Nat.double(b)), St.at.u(b)))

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
      %times2_3.bits(b) : {Word.inc(32n, N.from(32n, Q.times2(3n, b))) == Word.inc(32n, _) : Word(32n)}
      {==}
    case 2n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 2n), 2n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 2n)) : {N.from(32n, _) == WCon{False{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      %times2_3.bits(b) : {Word.inc(32n, Word.inc(32n, N.from(32n, Q.times2(3n, b)))) == Word.inc(32n, Word.inc(32n, _)) : Word(32n)}
      {==}
    case 3n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 3n), 3n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 3n)) : {N.from(32n, _) == WCon{True{}, WCon{True{}, WCon{False{}, N.from(29n, b)}}} : Word(32n)}
      %times2_3.bits(b) : {Word.inc(32n, Word.inc(32n, Word.inc(32n, N.from(32n, Q.times2(3n, b))))) == Word.inc(32n, Word.inc(32n, Word.inc(32n, _))) : Word(32n)}
      {==}
    case 4n:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, b), 4n), 4n+Q.times2(3n, b), K.add.comm(Q.times2(3n, b), 4n)) : {N.from(32n, _) == WCon{False{}, WCon{False{}, WCon{True{}, N.from(29n, b)}}} : Word(32n)}
      %times2_3.bits(b) : {Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, N.from(32n, Q.times2(3n, b)))))) == Word.inc(32n, Word.inc(32n, Word.inc(32n, Word.inc(32n, _)))) : Word(32n)}
      {==}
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
  g1: K.Yes(W.Apart(b0, j0, b, j)), g2: K.Yes(W.Apart(b0, j0, b, U32.add(j, 1))),
  h: W.Holds(m, b, j, lo, hi)) -> W.Holds(m2, b, j, lo, hi):
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, j), Me.Read(m, b, j), Some{lo}, W.other(m, b0, j0, v0, m2, b, j, w, g1), x),
   (%y : {Me.Read(m2, b, U32.add(j, 1)) == _ : Maybe<&2, U32>}; W.other(m, b0, j0, v0, m2, b, U32.add(j, 1), w, g2)))

def words.write.buf(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +b: U32, +i: Nat,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: K.No(U32.is_eq(b, b0)), h: St.Words(ws, n, m, b, i)) ->
  St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{r, hh}}}, more}:
      ((lo, (hi, (r, holds.write.other(m, b0, j0, v0, m2, b, St.At(i), lo, hi, w, St.apart.buf(b0, j0, b, St.At(i), hne), St.apart.buf(b0, j0, b, U32.add(St.At(i), 1), hne), hh)))),
       words.write.buf(rest, m, b0, j0, v0, m2, n, b, 1n+i, w, hne, more))

def counts.write.buf(+m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers, +b: U32, +i: Nat, +pg: Nat,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: K.No(U32.is_eq(0, b0)), h: St.Counts(m, b, i, pg)) ->
  St.Counts(m2, b, i, pg):
  (+q, (le, (lt, (sz, (hp, hq))))) = h
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{Te.mul.of2(q)}, W.size(m, b0, j0, v0, m2, b, w), sz),
    (holds.write.other(m, b0, j0, v0, m2, 0, St.At(i), U32.from_nat(pg), 0, w, St.apart.buf(b0, j0, 0, St.At(i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(i), 1), hb0), hp),
     holds.write.other(m, b0, j0, v0, m2, 0, St.At(1n+i), U32.from_nat(q), 0, w, St.apart.buf(b0, j0, 0, St.At(1n+i), hb0), St.apart.buf(b0, j0, 0, U32.add(St.At(1n+i), 1), hb0), hq))))))

def calls.write.buf(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +b0: U32, +j0: U32, +v0: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, b0, j0, v0) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hb0: K.No(U32.is_eq(0, b0)), h: Fr.Calls(cs, n, top, m)) ->
  Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{hh, hw}}, more}:
      +d : Nat = Fr.length.of2(rest)
      +t1 = St.At(Nat.add(32n, d))
      ((hwle,
        (holds.write.other(m, b0, j0, v0, m2, 0, t1, pc, Fr.from_nat.of6(d, top, bank), w,
          St.apart.buf(b0, j0, 0, t1, hb0), St.apart.buf(b0, j0, 0, U32.add(t1, 1), hb0), hh),
         words.write.buf(ws, m, b0, j0, v0, m2, n, 0, Fr.Fp(d, top, bank), w, hb0, hw))),
       calls.write.buf(rest, n, top, m, b0, j0, v0, m2, w, hb0, more))

def apart.write.slot(is_hi: Bool, +b: U32, +k: Nat, +i: Nat, +hk: K.Yes(N.fits(31n, k)), +hi: K.Yes(N.fits(31n, i)), +hne: K.No(Nat.is_eq(i, k))) ->
  K.P2(K.Yes(W.Apart(b, pick.At(is_hi, k), b, St.At(i))),
       K.Yes(W.Apart(b, pick.At(is_hi, k), b, U32.add(St.At(i), 1)))):
  match is_hi:
    case False{}:
      (St.apart.at.ll(b, k, i, hk, hi, hne), St.apart.at.lh(b, k, i, hk, hi))
    case True{}:
      (St.apart.at.hl(b, k, i, hk, hi), St.apart.at.hh(b, k, i, hk, hi, hne))

def word.write.at.of(+is_hi: Bool, +m: Mm.Buffers, +b: U32, +k: Nat, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +v: Nt.Wd, +i: Nat,
  +w: {Me.Write(m, b, pick.At(is_hi, k), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  h: St.Has(n, v, m, b, i),
  ap: K.P2(K.Yes(W.Apart(b, pick.At(is_hi, k), b, St.At(i))),
           K.Yes(W.Apart(b, pick.At(is_hi, k), b, U32.add(St.At(i), 1))))) ->
  St.Has(n, v, m2, b, i):
  (+lo, (+hi0, (r, hh))) = h
  (g1, g2) = ap
  (lo, (hi0, (r, holds.write.other(m, b, pick.At(is_hi, k), v0, m2, b, St.At(i), lo, hi0, w, g1, g2, hh))))

def words.write.below(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +b: U32, +is_hi: Bool, +k: Nat, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +w: {Me.Write(m, b, pick.At(is_hi, k), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hk: K.Yes(N.fits(31n, k)), +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  +hlt: Li.Le(1n+k, i), h: St.Words(ws, n, m, b, i)) -> St.Words(ws, n, m2, b, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{x, more}:
      +hi = N.fits.le(31n, i, 1n+Te.add.of2(rest, i),
        Li.le([i, List.length(&2, Nt.Wd, rest)], [], Li.V{0n}, Li.p.C6(), {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, k), Nat.is_eq(k, i), False{}, Q.neq.sym(i, k), K.lt.ne(k, i, K.le.lt(k, i, hlt)))
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (word.write.at.of(is_hi, m, b, k, v0, m2, n, v, i, w, x, apart.write.slot(is_hi, b, k, i, hk, hi, hne)),
       words.write.below(rest, m, b, is_hi, k, v0, m2, n, 1n+i, w, hk, hf2, K.le.succ(1n+k, i, hlt), more))

def words.write.set.go(ws: List<&2, Nt.Wd>, k: Nat, +m: Mm.Buffers, +b: U32, +q: Nat, +is_hi: Bool, +v0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w_new: Nt.Wd, +i: Nat,
  +wr: {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(Nat.add(k, i)), 1), St.At(Nat.add(k, i))), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +sz: {W.Size(m2, b) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +f31q: K.Yes(N.fits(31n, Q.times2(13n, q))),
  +hfk: N.Yes.fits3(k, i),
  +hki: Li.Le(1n+Nat.add(k, i), Q.times2(13n, q)),
  +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  hnew: St.Has(n, w_new, m2, b, Nat.add(k, i)),
  h: St.Words(ws, n, m, b, i)) -> St.Words(Nt.Wds.set(ws, k, w_new), n, m2, b, i):
  match ws k h:
    case Nil{} 0n _:
      (hnew, Unit{})
    case Nil{} 1n++j _:
      -t1 = Nat.add(j, 1n+i)
      +hi_lt = Li.le([i, j, Q.times2(13n, q)], [Li.f.P9()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hki, {==}))
      +ek = K.add.succ(j, i)
      (Rf.raw.nil.in(n, m2, b, i, Rf.buf.in.slot(m2, b, q, i, sz, fq, hi_lt)),
       words.write.set.go(ws, j, m, b, q, is_hi, v0, m2, n, w_new, 1n+i,
         (%Equal.sym(Nat, t1, 1n+Nat.add(j, i), ek) : {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr),
         sz, fq, f31q,
         (%Equal.sym(Nat, t1, 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, t1, 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q),
         (%Equal.sym(Nat, t1, 1n+Nat.add(j, i), ek) : St.Has(n, w_new, m2, b, _); hnew), Unit{}))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (hnew, words.write.below(rest, m, b, is_hi, i, v0, m2, n, 1n+i, wr, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      -t2 = Nat.add(j, 1n+i)
      +hi = N.fits.le(31n, i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.V{0n}, Li.p.C6(), {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.P{Li.C{1n}, Li.V{0n}}, Li.p.C6(), {==})))
      +ek = K.add.succ(j, i)
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (word.write.at.of(is_hi, m, b, 1n+Nat.add(j, i), v0, m2, n, v, i, wr, x, apart.write.slot(is_hi, b, 1n+Nat.add(j, i), i, hfk, hi, hne)),
       words.write.set.go(rest, j, m, b, q, is_hi, v0, m2, n, w_new, 1n+i,
         (%Equal.sym(Nat, t2, 1n+Nat.add(j, i), ek) : {Me.Write(m, b, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr),
         sz, fq, f31q,
         (%Equal.sym(Nat, t2, 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, t2, 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hki),
         hf2,
         (%Equal.sym(Nat, t2, 1n+Nat.add(j, i), ek) : St.Has(n, w_new, m2, b, _); hnew), more))

def inv.write.mem.any(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +b: Nat, +is_hi: Bool, +v0: U32, +w_new: Nt.Wd,
  +wr: {Me.Write(m, 1, pick.At(is_hi, b), v0) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hb: Li.Le(1n+b, Q.times2(13n, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  hnew: St.Has(n, w_new, m2, 1, b),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, m2):
  (hcalm, (hroom, ((hgs, (hmem, ((+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq))))), harr))), (hvs, hcalls)))) = hinv
  -t2 = Nt.Mem.get(Nt.Wds.set(ws, b, w_new), Nt.Flat.at())
  -t1 = Nat.add(b, 0n)
  +j0 = pick.At(is_hi, b)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +f31q = {Dou.more.times2(q, fq) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _);
       Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq)))
  +hfk = N.fits.le(31n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle_q, {==})), f31q)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m, 1), Some{Te.mul.of2(q)}, W.size(m, 1, j0, v0, m2, 1, wr), hsz)
  +wr0 : {Me.Write(m, 1, Bool.pick(U32, is_hi, U32.add(St.At(t1), 1), St.At(t1)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(Nat, t1, b, K.add.zero(b)) : {Me.Write(m, 1, Bool.pick(U32, is_hi, U32.add(St.At(_), 1), St.At(_)), v0) == Some{m2} : Maybe<&2, Mm.Buffers>}; wr)
  +hfk0 : K.Yes(N.fits(31n, t1)) = (%Equal.sym(Nat, t1, b, K.add.zero(b)) : K.Yes(N.fits(31n, _)); hfk)
  +hle_q0 : Li.Le(1n+t1, Q.times2(13n, q)) = (%Equal.sym(Nat, t1, b, K.add.zero(b)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hws0 : K.Yes(N.fits(31n, Te.add.of5(ws))) =
    (%Equal.sym(Nat, Te.add.of5(ws), List.length(&2, Nt.Wd, ws), K.add.zero(List.length(&2, Nt.Wd, ws))) : K.Yes(N.fits(31n, _)); hws)
  +hnew0 : St.Has(n, w_new, m2, 1, t1) = (%Equal.sym(Nat, t1, b, K.add.zero(b)) : St.Has(n, w_new, m2, 1, _); hnew)
  +harr2 : St.Arrays(t2, n, m2) =
    (%Equal.sym(Nt.Wd, t2, Nt.Mem.get(ws, Nt.Flat.at()), mem.get.set.ne1(ws, b, w_new, hne1)) : St.Arrays(_, n, m2);
     St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
       fws => fa => words.write.buf(fws, m, 1, j0, v0, m2, n, 2, 0n, wr, {==}, fa),
       fpg => fc => counts.write.buf(m, 1, j0, v0, m2, 2, 18n, fpg, wr, {==}, fc)))
  ({\{Tuple: bg => \{Tuple: r0 => \{Tuple: r1 => r4 => (Lo.big.move(m, m2, bg, W.size(m, 1, j0, v0, m2, 0, wr)), (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, W.other(m, 1, j0, v0, m2, 0, 0, wr, St.apart.buf(1, j0, 0, 0, {==})), r0), (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, W.other(m, 1, j0, v0, m2, 0, 1, wr, St.apart.buf(1, j0, 0, 1, {==})), r1), (%r4 : {Me.Read(m2, 3, 4) == _ : Maybe<&2, U32>}; W.other(m, 1, j0, v0, m2, 3, 4, wr, St.apart.buf(1, j0, 3, 4, {==})))))); \{}}; \{}}; \{}} : @h2: Aw.Calm(m, two) -> Aw.Calm(m2, two)}(hcalm),
   (Fr.room.move(m, m2, top, W.size(m, 1, j0, v0, m2, 0, wr), hroom),
    ((words.write.buf(gs, m, 1, j0, v0, m2, n, 0, 8n, wr, {==}, hgs),
      (words.write.set.go(ws, b, m, 1, q, is_hi, v0, m2, n, w_new, 0n, wr0, hsz2, fq, f31q, hfk0, hle_q0, hws0, hnew0, hmem),
       (counts.write.buf(m, 1, j0, v0, m2, 1, 16n, pg, wr, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq)))))),
        harr2))),
     (words.write.buf(vs, m, 1, j0, v0, m2, n, 0, Fr.fp.of2(cs, top, bank), wr, {==}, hvs),
      calls.write.buf(cs, n, top, m, 1, j0, v0, m2, wr, {==}, hcalls)))))

# Raw.put preservation for j in 0..7
def four.two.cat4b(+lw: Word(32n), +hw: Word(32n)) ->
  {Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})) ==
   Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}} : Re.Bs()}:
  -t2 = Re.Four(U32{hw}, Nil{})
  +a0 = B0(lw)
  +a1 = B1(lw)
  +a2 = B2(lw)
  +a3 = B3(lw)
  -t3 = Cat4B(a0, a1, a2, a3)
  +c0 = B0(hw)
  +c1 = B1(hw)
  +c2 = B2(hw)
  +c3 = B3(hw)
  +t1 = Re.Four(U32{Cat4B(c0, c1, c2, c3)}, Nil{})
  +elw = cat4b.eta(lw)
  +ehw = cat4b.eta(hw)
  %four.cat4b(c0, c1, c2, c3, Nil{}) : {Re.Four(U32{lw}, t2) == Con{a0, Con{a1, Con{a2, Con{a3, _}}}} : Re.Bs()}
  %four.cat4b(a0, a1, a2, a3, t1) : {Re.Four(U32{lw}, t2) == _ : Re.Bs()}
  (%elw : {Re.Four(U32{_}, t2) == Re.Four(U32{t3}, t1) : Re.Bs()};
     %ehw : {Re.Four(U32{t3}, Re.Four(U32{_}, Nil{})) == Re.Four(U32{t3}, t1) : Re.Bs()}; {==})

def starts.cons.l(+x: Word(8n), +xs: Re.Bs(), +y: Word(8n), +ys: Re.Bs(), h: Re.Starts(Con{x, xs}, Con{y, ys})) -> {x == y : Word(8n)}:
  (e, _) = h
  e

def starts.cons.r(+x: Word(8n), +xs: Re.Bs(), +y: Word(8n), +ys: Re.Bs(), h: Re.Starts(Con{x, xs}, Con{y, ys})) -> Re.Starts(xs, ys):
  (_, r) = h
  r

def raw.put.only_raw(+p: Nat, old: Nt.Wd, +byte: Word(8n), +w_new: Nt.Wd, +lo: U32, +hi: U32, +n: Re.Nums,
  hp: {Nt.Raw.put(1n+p, old, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, hr: Re.Is(n, old, lo, hi)) ->
  Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>:
  match old hp hr:
    case Nt.Wd.raw{+bs} h1 hr1:
      (bs, (h1, hr1))
    case Nt.Wd.ctor{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.odd{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.lab{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.rfl{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.opq{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.nil{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.nat{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.word{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.u32{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.fun{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.exp{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.ptr{_, _, _, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.none{} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.hdr{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.fwd{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.adr{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.num{_} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.arr{_, _, _, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.flat{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)
    case Nt.Wd.slot{_, _} h1 _:
      K.none.some(Nt.Wd, Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>, w_new, h1)

def raw.put.b1(bs: Re.Bs(), +byte: Word(8n), +w_new: Nt.Wd, +lw: Word(32n), +hw: Word(32n), +n: Re.Nums,
  hp: {Nt.Raw.put.if(Nat.is_eq(List.length(&2, Word(8n), bs), 1n), bs, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hs: Re.Starts(bs, Re.Four(U32{lw}, Re.Four(U32{hw}, Nil{})))) ->
  Re.Is(n, w_new, PutByte(U32{lw}, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), U32{hw}):
  match bs hp hs:
    case Con{+x0, Nil{}} hp2 hs0:
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{hw}, Nil{})
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0], _); hs0)
      +sx0 = starts.cons.l(x0, Nil{}, B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{t2}, 8n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, byte], Re.Four(PutByte(U32{_}, U32{t2}, 8n), t1))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(lw)}, U32{t2}, 8n), U32{Cat4B(B0(lw), byte, B2(lw), B3(lw))}, put.b1(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, byte], Re.Four(_, t1))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), byte, B2(lw), B3(lw))}, t1), Con{B0(lw), Con{byte, Con{B2(lw), Con{B3(lw), t1}}}}, four.cat4b(B0(lw), byte, B2(lw), B3(lw), t1)) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{hw}, Nil{})
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1], _); hs0)
      +sx0 = starts.cons.l(x0, [x1], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, Nil{}, B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{t2}, 16n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, x1, byte], Re.Four(PutByte(U32{_}, U32{t2}, 16n), t1))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(lw)}, U32{t2}, 16n), U32{Cat4B(B0(lw), B1(lw), byte, B3(lw))}, put.b2(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, x1, byte], Re.Four(_, t1))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), byte, B3(lw))}, t1), Con{B0(lw), Con{B1(lw), Con{byte, Con{B3(lw), t1}}}}, four.cat4b(B0(lw), B1(lw), byte, B3(lw), t1)) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{hw}, Nil{})
      +e1 = K.some.inj(Nt.Wd, Nt.Wd.raw{[x0, x1, x2, byte]}, w_new, hp2)
      +hs1 : Re.Starts([x0, x1, x2], Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}}) =
        (%four.two.cat4b(lw, hw) : Re.Starts([x0, x1, x2], _); hs0)
      +sx0 = starts.cons.l(x0, [x1, x2], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +hs2 = starts.cons.r(x0, [x1, x2], B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}}, hs1)
      +sx1 = starts.cons.l(x1, [x2], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +hs3 = starts.cons.r(x1, [x2], B1(lw), Con{B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}}, hs2)
      +sx2 = starts.cons.l(x2, Nil{}, B2(lw), Con{B3(lw), Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}}, hs3)
      %e1 : Re.Is(n, _, PutByte(U32{lw}, U32{t2}, 24n), U32{hw})
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, byte], Re.Four(PutByte(U32{_}, U32{t2}, 24n), t1))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(lw)}, U32{t2}, 24n), U32{Cat4B(B0(lw), B1(lw), B2(lw), byte)}, put.b3(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([x0, x1, x2, byte], Re.Four(_, t1))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(B0(lw), B1(lw), B2(lw), byte)}, t1), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{byte, t1}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), byte, t1)) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, Nil{})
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
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{t2}, 0n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{t2}, 0n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(PutByte(U32{_}, U32{t2}, 0n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(hw)}, U32{t2}, 0n), U32{Cat4B(byte, B1(hw), B2(hw), B3(hw))}, put.b0(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B.B0(lw)}, t1), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), t1}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), t1)) :
        Re.Starts([x0, x1, x2, x3, byte], _)
      %Equal.sym(Re.Bs(), t1, Con{byte, Con{B1(hw), Con{B2(hw), Con{B3(hw), Nil{}}}}}, four.cat4b(byte, B1(hw), B2(hw), B3(hw), Nil{})) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, Nil{})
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
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{t2}, 8n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{t2}, 8n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(PutByte(U32{_}, U32{t2}, 8n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(hw)}, U32{t2}, 8n), U32{Cat4B(B0(hw), byte, B2(hw), B3(hw))}, put.b1(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B.B0(lw)}, t1), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), t1}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), t1)) :
        Re.Starts([x0, x1, x2, x3, x4, byte], _)
      %Equal.sym(Re.Bs(), t1, Con{B0(hw), Con{byte, Con{B2(hw), Con{B3(hw), Nil{}}}}}, four.cat4b(B0(hw), byte, B2(hw), B3(hw), Nil{})) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, Nil{})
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
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{t2}, 16n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{t2}, 16n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(PutByte(U32{_}, U32{t2}, 16n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(hw)}, U32{t2}, 16n), U32{Cat4B(B0(hw), B1(hw), byte, B3(hw))}, put.b2(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B.B0(lw)}, t1), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), t1}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), t1)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, byte], _)
      %Equal.sym(Re.Bs(), t1, Con{B0(hw), Con{B1(hw), Con{byte, Con{B3(hw), Nil{}}}}}, four.cat4b(B0(hw), B1(hw), byte, B3(hw), Nil{})) :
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
      -t2 = Sd.Word.resize(8n, 32n, byte)
      +t1 = Re.Four(U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, Nil{})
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
      %e1 : Re.Is(n, _, U32{lw}, PutByte(U32{hw}, U32{t2}, 24n))
      %cat4b.eta(lw) : Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{_}, Re.Four(PutByte(U32{hw}, U32{t2}, 24n), Nil{})))
      %cat4b.eta(hw) : Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(PutByte(U32{_}, U32{t2}, 24n), Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(hw)}, U32{t2}, 24n), U32{Cat4B(B0(hw), B1(hw), B2(hw), byte)}, put.b3(B0(hw), B1(hw), B2(hw), B3(hw), byte)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], Re.Four(U32{Cat4B.B0(lw)}, Re.Four(_, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B.B0(lw)}, t1), Con{B0(lw), Con{B1(lw), Con{B2(lw), Con{B3(lw), t1}}}}, four.cat4b(B0(lw), B1(lw), B2(lw), B3(lw), t1)) :
        Re.Starts([x0, x1, x2, x3, x4, x5, x6, byte], _)
      %Equal.sym(Re.Bs(), t1, Con{B0(hw), Con{B1(hw), Con{B2(hw), Con{byte, Nil{}}}}}, four.cat4b(B0(hw), B1(hw), B2(hw), byte, Nil{})) :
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
  res: Sigma<&2, &2, Re.Bs(), bs => K.P2({if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>}, Re.Starts.Four(bs, lo, hi))>,
  f: @bs: Re.Bs() -> {if.of2(bs, p, byte) == Some{w_new} : Maybe<&2, Nt.Wd>} -> Re.Starts.Four(bs, lo, hi) -> R) -> R:
  (bs, (hp, hs)) = res
  f(bs)(hp)(hs)

def raw.put.eq(j: Nat, +old: Nt.Wd, +byte: Word(8n), +w_new: Nt.Wd, lo: U32, hi: U32, +n: Re.Nums,
  hput: {Nt.Raw.put(j, old, byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  +hj: K.Yes(Nat.is_lt(j, 8n)),
  hr: Re.Is(n, old, lo, hi)) ->
  Re.Is(n, w_new,
    Bool.pick(U32, Nat.is_lt(j, 4n), PutByte(lo, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(j, 8n)), lo),
    Bool.pick(U32, Nat.is_lt(j, 4n), hi, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(Nat.sub(j, 4n), 8n)))):
  match j lo hi hput hj hr:
    case 0n U32{+lw} U32{+hw} hp0 _ _:
      -t1 = Sd.Word.resize(8n, 32n, byte)
      %K.some.inj(Nt.Wd, Nt.Wd.raw{[byte]}, w_new, hp0) : Re.Is(n, _, PutByte(lo, U32{t1}, 0n), hi)
      %cat4b.eta(lw) : Re.Starts([byte], Re.Four(PutByte(U32{_}, U32{t1}, 0n), Re.Four(hi, Nil{})))
      %Equal.sym(U32, PutByte(U32{Cat4B.B0(lw)}, U32{t1}, 0n), U32{Cat4B(byte, B1(lw), B2(lw), B3(lw))}, put.b0(B0(lw), B1(lw), B2(lw), B3(lw), byte)) :
        Re.Starts([byte], Re.Four(_, Re.Four(hi, Nil{})))
      %Equal.sym(Re.Bs(), Re.Four(U32{Cat4B(byte, B1(lw), B2(lw), B3(lw))}, Re.Four(hi, Nil{})), Con{byte, Con{B1(lw), Con{B2(lw), Con{B3(lw), Re.Four(hi, Nil{})}}}}, four.cat4b(byte, B1(lw), B2(lw), B3(lw), Re.Four(hi, Nil{}))) :
        Re.Starts([byte], _)
      ({==}, Unit{})
    case 1n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(lo, U32{Sd.Word.resize(8n, 32n, byte)}, 8n), hi), 0n, byte, w_new, lo, hi,
        raw.put.only_raw(0n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b1(bs, byte, w_new, lw, hw, n, h, s))
    case 2n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(lo, U32{Sd.Word.resize(8n, 32n, byte)}, 16n), hi), 1n, byte, w_new, lo, hi,
        raw.put.only_raw(1n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b2(bs, byte, w_new, lw, hw, n, h, s))
    case 3n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, PutByte(lo, U32{Sd.Word.resize(8n, 32n, byte)}, 24n), hi), 2n, byte, w_new, lo, hi,
        raw.put.only_raw(2n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b3(bs, byte, w_new, lw, hw, n, h, s))
    case 4n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, lo, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, 0n)), 3n, byte, w_new, lo, hi,
        raw.put.only_raw(3n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b4(bs, byte, w_new, lw, hw, n, h, s))
    case 5n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, lo, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, 8n)), 4n, byte, w_new, lo, hi,
        raw.put.only_raw(4n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b5(bs, byte, w_new, lw, hw, n, h, s))
    case 6n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, lo, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, 16n)), 5n, byte, w_new, lo, hi,
        raw.put.only_raw(5n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b6(bs, byte, w_new, lw, hw, n, h, s))
    case 7n U32{+lw} U32{+hw} hp1 _ hr1:
      raw.put.call(Re.Is(n, w_new, lo, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, 24n)), 6n, byte, w_new, lo, hi,
        raw.put.only_raw(6n, old, byte, w_new, lo, hi, n, hp1, hr1), bs => h => s => raw.put.b7(bs, byte, w_new, lw, hw, n, h, s))
    case 8n++p U32{_} U32{_} _ hf _:
      K.ff(Re.Is(n, w_new, lo, PutByte(hi, U32{Sd.Word.resize(8n, 32n, byte)}, Nat.mul(Nat.sub(8n+p, 4n), 8n))), lt.zero.false(p, hf))

def put.addr.decode(+b: Nat, j: Nat, +hb: K.Yes(N.fits(29n, b)), hj: K.Yes(Nat.is_lt(j, 8n))) ->
  K.P2({O.Right(Gr.u.times2(b, j), 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32},
       {Mw.Bits(O.Left(Gr.u.times2(b, j), 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat}):
  match j hj:
    case 0n _:
      +t2 = N.from(29n, b)
      -t1 = Nat.add(Q.times2(3n, b), 0n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t1), WCon{False{}, WCon{False{}, WCon{False{}, t2}}}, add.inc.n(b, 0n))
      (%Equal.sym(U32, Gr.U(t1), U32{WCon{False{}, WCon{False{}, WCon{False{}, t2}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(False{}, False{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(t1), U32{WCon{False{}, WCon{False{}, WCon{False{}, t2}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 0n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{False{}, WCon{False{}, t2}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, False{}, False{}, t2)) :
        {U32.to_nat(_) == 0n : Nat}; {==})
    case 1n _:
      +t4 = N.from(29n, b)
      -t3 = Nat.add(Q.times2(3n, b), 1n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t3), WCon{True{}, WCon{False{}, WCon{False{}, t4}}}, add.inc.n(b, 1n))
      (%Equal.sym(U32, Gr.U(t3), U32{WCon{True{}, WCon{False{}, WCon{False{}, t4}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(True{}, False{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(t3), U32{WCon{True{}, WCon{False{}, WCon{False{}, t4}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 8n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{False{}, WCon{False{}, t4}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, False{}, False{}, t4)) :
        {U32.to_nat(_) == 8n : Nat}; {==})
    case 2n _:
      +t6 = N.from(29n, b)
      -t5 = Nat.add(Q.times2(3n, b), 2n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t5), WCon{False{}, WCon{True{}, WCon{False{}, t6}}}, add.inc.n(b, 2n))
      (%Equal.sym(U32, Gr.U(t5), U32{WCon{False{}, WCon{True{}, WCon{False{}, t6}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(False{}, True{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(t5), U32{WCon{False{}, WCon{True{}, WCon{False{}, t6}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 16n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{True{}, WCon{False{}, t6}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, True{}, False{}, t6)) :
        {U32.to_nat(_) == 16n : Nat}; {==})
    case 3n _:
      +t8 = N.from(29n, b)
      -t7 = Nat.add(Q.times2(3n, b), 3n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t7), WCon{True{}, WCon{True{}, WCon{False{}, t8}}}, add.inc.n(b, 3n))
      (%Equal.sym(U32, Gr.U(t7), U32{WCon{True{}, WCon{True{}, WCon{False{}, t8}}}}, e) :
        {O.Right(_, 2n) == St.At(b) : U32}; shr2.low3(True{}, True{}, False{}, b, hb),
       %Equal.sym(U32, Gr.U(t7), U32{WCon{True{}, WCon{True{}, WCon{False{}, t8}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 24n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{True{}, WCon{False{}, t8}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, True{}, False{}, t8)) :
        {U32.to_nat(_) == 24n : Nat}; {==})
    case 4n _:
      +t10 = N.from(29n, b)
      -t9 = Nat.add(Q.times2(3n, b), 4n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t9), WCon{False{}, WCon{False{}, WCon{True{}, t10}}}, add.inc.n(b, 4n))
      (%Equal.sym(U32, Gr.U(t9), U32{WCon{False{}, WCon{False{}, WCon{True{}, t10}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(False{}, False{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(t9), U32{WCon{False{}, WCon{False{}, WCon{True{}, t10}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 0n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{False{}, WCon{True{}, t10}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, False{}, True{}, t10)) :
        {U32.to_nat(_) == 0n : Nat}; {==})
    case 5n _:
      +t12 = N.from(29n, b)
      -t11 = Nat.add(Q.times2(3n, b), 5n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t11), WCon{True{}, WCon{False{}, WCon{True{}, t12}}}, add.inc.n(b, 5n))
      (%Equal.sym(U32, Gr.U(t11), U32{WCon{True{}, WCon{False{}, WCon{True{}, t12}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(True{}, False{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(t11), U32{WCon{True{}, WCon{False{}, WCon{True{}, t12}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 8n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{False{}, WCon{True{}, t12}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, False{}, True{}, t12)) :
        {U32.to_nat(_) == 8n : Nat}; {==})
    case 6n _:
      +t14 = N.from(29n, b)
      -t13 = Nat.add(Q.times2(3n, b), 6n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t13), WCon{False{}, WCon{True{}, WCon{True{}, t14}}}, add.inc.n(b, 6n))
      (%Equal.sym(U32, Gr.U(t13), U32{WCon{False{}, WCon{True{}, WCon{True{}, t14}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(False{}, True{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(t13), U32{WCon{False{}, WCon{True{}, WCon{True{}, t14}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 16n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{False{}, WCon{True{}, WCon{True{}, t14}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(False{}, True{}, True{}, t14)) :
        {U32.to_nat(_) == 16n : Nat}; {==})
    case 7n _:
      +t16 = N.from(29n, b)
      -t15 = Nat.add(Q.times2(3n, b), 7n)
      +e = Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, t15), WCon{True{}, WCon{True{}, WCon{True{}, t16}}}, add.inc.n(b, 7n))
      (%Equal.sym(U32, Gr.U(t15), U32{WCon{True{}, WCon{True{}, WCon{True{}, t16}}}}, e) :
        {O.Right(_, 2n) == U32.add(St.At(b), 1) : U32}; shr2.low3(True{}, True{}, True{}, b, hb),
       %Equal.sym(U32, Gr.U(t15), U32{WCon{True{}, WCon{True{}, WCon{True{}, t16}}}}, e) :
        {Mw.Bits(O.Left(_, 3n)) == 24n : Nat};
       %Equal.sym(U32, U32.and(O.Left(U32{WCon{True{}, WCon{True{}, WCon{True{}, t16}}}}, 3n), 31), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(27n)}}}}}}, shl3.low5(True{}, True{}, True{}, t16)) :
        {U32.to_nat(_) == 24n : Nat}; {==})
    case 8n++p hf:
      K.ff(K.P2({O.Right(Gr.U(Nat.add(Q.times2(3n, b), 8n+p)), 2n) == U32.add(St.At(b), 1) : U32},
                {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, b), 8n+p)), 3n)) == Nat.mul(Nat.sub(8n+p, 4n), 8n) : Nat}), lt.zero.false(p, hf))

def ins.put.byte.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a0: Nat, +off: Nat, +b: Nat, +j: Nat, +byte: Word(8n), +w_new: Nt.Wd, +e_ins: U32, +xh: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  +epl: {Nt.Place.of(off, a0) == Nt.Place{b, j} : Nt.Place},
  +hhas: K.Yes(Nt.Mem.has(b, pg)), +hne1: K.No(Nat.is_eq(b, 1n)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  +hput: {Nt.Raw.put(j, Nt.Mem.get(ws, b), byte) == Some{w_new} : Maybe<&2, Nt.Wd>},
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 56, e_ins, 0, U32.add(Cd.Low8(a0), U32.from_nat(off)), xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh),
  harith: Sigma<&2, &2, Nat, b1 => Sigma<&2, &2, Nat, j1 =>
    K.P2({Nt.Place.of(off, a0) == Nt.Place{b1, j1} : Nt.Place},
      K.P2(K.Yes(Nat.is_lt(j1, 8n)), {Nat.add(Q.times2(3n, a0), off) == Nat.add(Q.times2(3n, b1), j1) : Nat}))>>) ->
  StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), acc, gs_h, xs, qs, most):
  (+b1, (+j1, (ep1, (hj1, eq1)))) = harith
  +t19: Nt.State = Nt.State{ws, gs, pg, cap, ok}
  -t18: Nt.Place = Nt.Place{b1, j1}
  +t17 = Gr.u.times2(b, j)
  -t16 = U32.from_nat(off)
  +t15 = Imp.Shift(Imp2.Bin.shl{}, Imp.K(255), Imp.V(Imp.W()))
  -t13 = Nat.add(Q.times2(3n, a0), off)
  -t8 = Gr.U(Q.times2(3n, a0))
  +t5 = Imp.Shift(Imp2.Bin.shl{}, Imp.V(Imp.YL()), Imp.V(Imp.W()))
  +t12 = Imp.Put(1, Imp.V(Imp.U()), Imp.Join(And.at(), t5), Imp.End())
  +t4: Nt.State = Nt.State{Nt.Wds.set(ws, b, w_new), gs, pg, cap, ok}
  +ep : {t18 == Nt.Place{b, j} : Nt.Place} = Equal.trans(Nt.Place, t18, Nt.Place.of(off, a0), Nt.Place{b, j}, Equal.sym(Nt.Place, Nt.Place.of(off, a0), t18, ep1), epl)
  +eb : {b1 == b : Nat} = Equal.cong(Nt.Place, Nat, p => {\{Nt.Place: a => _ => a; \{}} : @p2: Nt.Place -> Nat}(p), t18, Nt.Place{b, j}, ep)
  +ej : {j1 == j : Nat} = Equal.cong(Nt.Place, Nat, p => {\{Nt.Place: _ => k2 => k2; \{}} : @p3: Nt.Place -> Nat}(p), t18, Nt.Place{b, j}, ep)
  +hj : K.Yes(Nat.is_lt(j, 8n)) = (%ej : K.Yes(Nat.is_lt(_, 8n)); hj1)
  +eq : {t13 == Nat.add(Q.times2(3n, b), j) : Nat} =
    (%eb : {t13 == Nat.add(Q.times2(3n, _), j) : Nat};
     %ej : {t13 == Nat.add(Q.times2(3n, b1), _) : Nat}; eq1)
  +ex1 : {U32.add(Cd.Low8(a0), t16) == t17 : U32} =
    %eq : {U32.add(Cd.Low8(a0), t16) == Gr.U(_) : U32}
    (+e1 : {Cd.Low8(a0) == t8 : U32} = Equal.trans(U32, Cd.Low8(a0), U32.from_nat(Q.times2(3n, a0)), t8, Q.u32.shl(3n, a0), N.u32.from(Q.times2(3n, a0))); %Equal.sym(U32, Cd.Low8(a0), t8, e1) : {U32.add(_, t16) == Gr.u.times2(a0, off) : U32}; %Equal.sym(U32, t16, Gr.U(off), N.u32.from(off)) : {U32.add(t8, _) == Gr.u.times2(a0, off) : U32}; Equal.sym(U32, Gr.u.times2(a0, off), U32.add(t8, Gr.U(off)), Gr.nat(Q.times2(3n, a0), off)))
  +hb = mem.has.le(b, pg, hhas)
  wake.turn(n, top, two, t19, vs, t4, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), acc, gs_h, xs, qs, most,
    hgs, hvs, hsp, htop, hi5, hat, +m1 => ws1 => lw => hi1 =>
      {\{Tuple: +hi12 => r5_1 => {\{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: +hsz => _ => (+fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hle_q : Li.Le(1n+b, Q.times2(13n, q)) = K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb, (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _); Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq))); +t20 = Rf.buf.in.slot(m1, 1, q, b, hsz, fq, hle_q); +f29q = Dou.fits.times2(13n, 16n, q, fq); +f29b = N.fits.le(29n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle_q, {==})), f29q); +f31b = {N.fits.more(29n, 2n, b, f29b) : K.Yes(N.fits(31n, b))}; {\{Tuple: +lo => \{Tuple: +hi0 => \{Tuple: rold => \{Tuple: rlo => rhi => \{Tuple: in0 => in1 => \{Tuple: +eidx => esh => (+is_lo = Nat.is_lt(j, 4n); +t7 = pick.At2(is_lo, b); +sh = Bool.pick(Nat, is_lo, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)); +y1 : U32 = U32{Sd.Word.resize(8n, 32n, byte)}; +t10 = PutByte(lo, y1, sh); +t9 = PutByte(hi0, y1, sh); +x1 = t17; +t3 = O.Right(x1, 2n); +t2 = O.Left(x1, 3n); -t14 = PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, Mw.Bits(t2)); +t11 = O.Left(y1, Mw.Bits(t2)); +t6 = O.Left(255, Mw.Bits(t2)); +rnew0 = raw.put.eq(j, Nt.Mem.get(ws, b), byte, w_new, lo, hi0, n, hput, hj, rold); +rnew = {\{True: r0 => r0; \{False: r0 => r0; \{}}} : @c2: Bool -> @r2: Re.Is(n, w_new, Bool.pick(U32, c2, PutByte(lo, y1, Nat.mul(j, 8n)), lo), Bool.pick(U32, c2, hi0, PutByte(hi0, y1, Nat.mul(Nat.sub(j, 4n), 8n)))) -> Re.Is(n, w_new, Bool.pick(U32, c2, PutByte(lo, y1, Bool.pick(Nat, c2, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n))), lo), Bool.pick(U32, c2, hi0, PutByte(hi0, y1, Bool.pick(Nat, c2, Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)))))}(is_lo, rnew0); {\{Tuple: +m26 => \{Tuple: rat => \{Tuple: +hw3 => hhas2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.of6.of2(sp, top, bank); +alt = Fr.of4.of2(sp, top, bank); +v03 = PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh); +hw_hi : {Me.Write(m1, 1, Bool.pick(U32, Bool.not(is_lo), U32.add(St.At(b), 1), St.At(b)), v03) == Some{m26} : Maybe<&2, Mm.Buffers>} = (%By.bool(is_lo, c3 => {pick.At2(c3, b) == Bool.pick(U32, Bool.not(c3), U32.add(St.At(b), 1), St.At(b)) : U32}, {==}, {==}) : {Me.Write(m1, 1, _, v03) == Some{m26} : Maybe<&2, Mm.Buffers>}; hw3); +rat_ch : F.At(m1, 1, t3, Bool.pick(U32, is_lo, lo, hi0)) = (%Equal.sym(U32, t3, t7, eidx) : F.At(m1, 1, _, Bool.pick(U32, is_lo, lo, hi0)); rat); +hw_ch : {Me.Write(m1, 1, t3, t14) == Some{m26} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t3, t7, eidx) : {Me.Write(m1, 1, _, t14) == Some{m26} : Maybe<&2, Mm.Buffers>}; %Equal.sym(Nat, Mw.Bits(t2), sh, esh) : {Me.Write(m1, 1, t7, PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, _)) == Some{m26} : Maybe<&2, Mm.Buffers>}; hw3); (m26, (Bl.same3.write(m1, 1, t7, v03, m26, hw3, {==}), (same.mem.write(m1, 1, t7, v03, m26, hw3, {==}), ((inv.write.mem.any(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, m26, b, Bool.not(is_lo), v03, w_new, hw_hi, hb, hne1, hws, hhas2, hi12), (%r5_1 : {Me.Read(m26, 0, 5) == _ : Maybe<&2, U32>}; W.other(m1, 1, t7, v03, m26, 0, 5, hw3, St.apart.buf(1, t7, 0, 5, {==})))), D.none(56, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, 0, x1, xh, y1, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), acc, 0, x1, xh, fp, m26, (%ex1 : S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 56, e_ins, 0, _, xh, U32{Sd.Word.resize(8n, 32n, byte)}, yh); fins(m1)(ws1)(lw)), +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te2.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m26}; (t3, (t2, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.U(), Imp.Shr(Imp.V(Imp.XL()), 2), Imp.Let(Imp.W(), Imp.Shl(Imp.V(Imp.XL()), 3), t12), 56, 56, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, u, w, fs, fe, fm], m1, t3, {==}, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.W(), Imp.Shl(Imp.V(Imp.XL()), 3), t12, 56, 56, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, w, fs, fe, fm], m1, t2, {==}, Run.put(e0 => {e0 == Some{t1} : Run.End()}, 1, Imp.V(Imp.U()), Imp.Join(And.at(), t5), Imp.End(), 56, 56, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, t3, U32.or(U32.and(Bool.pick(U32, is_lo, lo, hi0), U32.xor(t6, 4294967295)), t11), m26, {==}, Run.bin(Imp2.Bin.or{}, And.at(), t5, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, U32.and(Bool.pick(U32, is_lo, lo, hi0), U32.xor(t6, 4294967295)), t11, U32.or(U32.and(Bool.pick(U32, is_lo, lo, hi0), U32.xor(t6, 4294967295)), t11), Run.bin(Imp2.Bin.and{}, Imp2.Exp.at{1, Imp.V(Imp.U())}, Imp.Xor(t15, Imp.K(4294967295)), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, Bool.pick(U32, is_lo, lo, hi0), U32.xor(t6, 4294967295), U32.and(Bool.pick(U32, is_lo, lo, hi0), U32.xor(t6, 4294967295)), Run.at(1, Imp.V(Imp.U()), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, t3, Bool.pick(U32, is_lo, lo, hi0), {==}, rat_ch), Run.bin(Imp2.Bin.xor{}, t15, Imp.K(4294967295), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, t6, 4294967295, U32.xor(t6, 4294967295), Run.bin(Imp2.Bin.shl{}, Imp.K(255), Imp.And(Imp.V(Imp.W()), Imp.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, 255, U32.and(t2, 31), t6, {==}, {==}, Mw.shl(255, t2)), {==}, {==}), {==}), Run.bin(Imp2.Bin.shl{}, Imp.V(Imp.YL()), Imp.And(Imp.V(Imp.W()), Imp.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 56, e_ins, pa, pb, 0, x1, xh, y1, yh, x1, xh, 0, fp, ok, t3, t2, fs, fe, fm], m1, y1, U32.and(t2, 31), t11, {==}, {==}, Mw.shl(y1, t2)), {==}), hw_ch, {==})))))), ({==}, {==}))))))); \{}}; \{}}; \{}} : @hstep2: Sigma<&2, &2, Mm.Buffers, m28 => K.P2(F.At(m1, 1, t7, Bool.pick(U32, is_lo, lo, hi0)), K.P2({Me.Write(m1, 1, t7, PutByte(Bool.pick(U32, is_lo, lo, hi0), y1, sh)) == Some{m28} : Maybe<&2, Mm.Buffers>}, St.Has(n, w_new, m28, 1, b)))> -> Sigma<&2, &1, Mm.Buffers, m28 => P2T(Bl.Same3(m1, m28), P2T(SameMem(m1, m28), P2T(Inv5(n, top, two, t4, vs, cs, bank, m28), Turns.of2(two, pc, cs, top, bank, acc, m1, m28))))>}({\{True: rn => {\{Tuple: +m22 => +hw => (+v0 = t10; +hhi2 = Equal.trans(Maybe<&2, U32>, Me.Read(m22, 1, U32.add(St.At(b), 1)), Me.Read(m1, 1, U32.add(St.At(b), 1)), Some{hi0}, W.other(m1, 1, St.At(b), v0, m22, 1, U32.add(St.At(b), 1), hw, St.apart.at.lh(1, b, b, f31b, f31b)), rhi); (m22, (rlo, (hw, (v0, (hi0, (rn, (W.there(m1, 1, St.At(b), v0, m22, hw), hhi2)))))))); \{}} : @can2: W.Can(m1, 1, St.At(b), t10) -> Sigma<&2, &2, Mm.Buffers, m23 => K.P2(F.At(m1, 1, St.At(b), lo), K.P2({Me.Write(m1, 1, St.At(b), t10) == Some{m23} : Maybe<&2, Mm.Buffers>}, St.Has(n, w_new, m23, 1, b)))>}(W.can(m1, 1, St.At(b), t10, in0)); \{False: rn => {\{Tuple: +m24 => +hw2 => (+v02 = t9; +hlo2 = Equal.trans(Maybe<&2, U32>, Me.Read(m24, 1, St.At(b)), Me.Read(m1, 1, St.At(b)), Some{lo}, W.other(m1, 1, U32.add(St.At(b), 1), v02, m24, 1, St.At(b), hw2, St.apart.at.hl(1, b, b, f31b, f31b)), rlo); (m24, (rhi, (hw2, (lo, (v02, (rn, (hlo2, W.there(m1, 1, U32.add(St.At(b), 1), v02, m24, hw2))))))))); \{}} : @can3: W.Can(m1, 1, U32.add(St.At(b), 1), t9) -> Sigma<&2, &2, Mm.Buffers, m25 => K.P2(F.At(m1, 1, U32.add(St.At(b), 1), hi0), K.P2({Me.Write(m1, 1, U32.add(St.At(b), 1), t9) == Some{m25} : Maybe<&2, Mm.Buffers>}, St.Has(n, w_new, m25, 1, b)))>}(W.can(m1, 1, U32.add(St.At(b), 1), t9, in1)); \{}}} : @is_lo2: Bool -> @rnew2: Re.Is(n, w_new, Bool.pick(U32, is_lo2, t10, lo), Bool.pick(U32, is_lo2, hi0, t9)) -> Sigma<&2, &2, Mm.Buffers, m27 => K.P2(F.At(m1, 1, pick.At2(is_lo2, b), Bool.pick(U32, is_lo2, lo, hi0)), K.P2({Me.Write(m1, 1, pick.At2(is_lo2, b), PutByte(Bool.pick(U32, is_lo2, lo, hi0), y1, sh)) == Some{m27} : Maybe<&2, Mm.Buffers>}, St.Has(n, w_new, m27, 1, b)))>}(is_lo, rnew))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hhas3: St.Has(n, Nt.Mem.get(ws, b), m1, 1, b) -> @hin2: K.P2(W.In(m1, 1, St.At(b)), W.In(m1, 1, U32.add(St.At(b), 1))) -> @hdec2: K.P2({O.Right(t17, 2n) == Bool.pick(U32, Nat.is_lt(j, 4n), St.At(b), U32.add(St.At(b), 1)) : U32}, {Mw.Bits(O.Left(t17, 3n)) == Bool.pick(Nat, Nat.is_lt(j, 4n), Nat.mul(j, 8n), Nat.mul(Nat.sub(j, 4n), 8n)) : Nat}) -> Sigma<&2, &1, Mm.Buffers, m210 => P2T(Bl.Same3(m1, m210), P2T(SameMem(m1, m210), P2T(Inv5(n, top, two, t4, vs, cs, bank, m210), Turns.of2(two, pc, cs, top, bank, acc, m1, m210))))>}((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, b), List.get(&2, Nt.Wd, ws, b), Rf.wds.get.eq(ws, b)) : St.Has(n, Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}), m1, 1, b); {\{Some: +w => e12 => (%K.add.zero(b) : St.Has(n, Maybe.default(&2, Nt.Wd, Some{w}, Nt.Wd.raw{Nil{}}), m1, 1, _); St.word.get(ws, b, n, m1, 1, 0n, w, {\{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: _ => \{Tuple: hmem => _ => _ => hmem; \{}}; \{}}; \{}}; \{}}; \{}} : @hi2: Sp.Inv(n, top, two, t19, vs, cs, bank, m1) -> St.Words(ws, n, m1, 1, 0n)}(hi12), e12)); \{None: _ => Rf.raw.nil.in(n, m1, 1, b, t20); \{}}} : @g2: Maybe<&2, Nt.Wd> -> @eg2: {List.get(&2, Nt.Wd, ws, b) == g2 : Maybe<&2, Nt.Wd>} -> St.Has(n, Maybe.default(&2, Nt.Wd, g2, Nt.Wd.raw{Nil{}}), m1, 1, b)}(List.get(&2, Nt.Wd, ws, b), {==})), t20, put.addr.decode(b, j, f29b, hj))); \{}}; \{}}; \{}}; \{}} : @hcnt2: St.Counts(m1, 1, 16n, pg) -> Sigma<&2, &1, Mm.Buffers, m211 => P2T(Bl.Same3(m1, m211), P2T(SameMem(m1, m211), P2T(Inv5(n, top, two, t4, vs, cs, bank, m211), Turns.of2(two, pc, cs, top, bank, acc, m1, m211))))>}(inv.mem.counts(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m1, hi12)); \{}} : @hi52: Inv5(n, top, two, t19, vs, cs, bank, m1) -> Sigma<&2, &1, Mm.Buffers, m2 => P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(Inv5(n, top, two, t4, vs, cs, bank, m2), Turns.of2(two, pc, cs, top, bank, acc, m1, m2))))>}(hi1))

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

def le.double(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.double(a), Nat.double(b)):
  match a b h:
    case 0n 0n _: {==}
    case 0n 1n+_ _: {==}
    case 1n+_ 0n h0: h0
    case 1n+p 1n+q h0: le.double(p, q, h0)

def tree.zero.weaken(t: Tr.Tree<Word(32n)>, d: Nat, +acc: Nat, +stride: Nat, +b1: Nat, +b2: Nat,
  +hle: Li.Le(b1, b2), h: TreeZero(t, d, acc, stride, b1)) -> TreeZero(t, d, acc, stride, b2):
  match t d h:
    case Tr.Tree.none{} _ _: Unit{}
    case Tr.Tree.leaf{+x} 0n h0:
      {\{True: \{True: e12 => e22 => eq => eq; \{False: e12 => e22 => _ => Unit{}; \{}}}; \{False: \{False: e12 => e22 => _ => Unit{}; \{True: e12 => e22 => _ => (+hb1 = K.le.trans(b1, b2, acc, hle, e22); K.ft({x == Word.zero(32n) : Word(32n)}, (%hb1 : {_ == False{} : Bool}; e12))); \{}}}; \{}}} : @c12: Bool -> @c22: Bool -> @e12: {Nat.is_le(b1, acc) == c12 : Bool} -> @e22: {Nat.is_le(b2, acc) == c22 : Bool} -> @h2: Bool.pick(Data, c12, {x == Word.zero(32n) : Word(32n)}, Unit) -> Bool.pick(Data, c22, {x == Word.zero(32n) : Word(32n)}, Unit)}(Nat.is_le(b1, acc), Nat.is_le(b2, acc), {==}, {==}, h0)
    case Tr.Tree.leaf{_} 1n+_ _: Unit{}
    case Tr.Tree.node{_, _} 0n _: Unit{}
    case Tr.Tree.node{lo, hi} 1n++p Tuple{hl, hh}:
      (tree.zero.weaken(lo, p, acc, Nat.double(stride), b1, b2, hle, hl),
       tree.zero.weaken(hi, p, Nat.add(acc, stride), Nat.double(stride), b1, b2, hle, hh))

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
          +hb : K.Yes(Nat.is_le(bound, acc)) = (%K.add.zero(acc) : Li.Le(bound, _); hle)
          (%hb : Bool.pick(Data, _, {x == Word.zero(32n) : Word(32n)}, Unit); h0)
    case 1n++p WCon{bit, +r}:
      match bit t h:
        case False{} Tr.Tree.node{lo, _} Tuple{hl, _}:
          +hle1 : Li.Le(bound, Nat.add(acc, mul.of2(p, r, stride))) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(bound, Nat.add(acc, _)); hle)
          tree.zero.get(p, r, acc, Nat.double(stride), bound, lo, hle1, hl)
        case True{} Tr.Tree.node{_, hi} Tuple{_, hh}:
          -t2 = Nat.add(Nat.add(acc, stride), mul.of2(p, r, stride))
          -t1 = Nat.add(acc, Nat.add(stride, mul.of2(p, r, stride)))
          +hle1 : Li.Le(bound, t1) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(bound, Nat.add(acc, Nat.add(stride, _))); hle)
          +hle2 : Li.Le(bound, t2) =
            (%Equal.sym(Nat, t2,
               t1,
               K.add.assoc(acc, stride, mul.of2(p, r, stride))) : Li.Le(bound, _); hle1)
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
      +ef = Sgrow.le.from.gt(b2, acc, hlt0)
      %Equal.sym(Bool, Nat.is_le(b2, acc), False{}, ef) : Bool.pick(Data, _, {v == Word.zero(32n) : Word(32n)}, Unit)
      Unit{}
    case 1n++p WCon{bit, +r}:
      match bit t h:
        case False{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          +hlt1 : Li.Le(1n+Nat.add(acc, mul.of2(p, r, stride)), b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, lo, hle, hlt1, hl),
           tree.zero.weaken(hi, p, Nat.add(acc, stride), Nat.double(stride), b1, b2, hle, hh))
        case True{} Tr.Tree.node{lo, hi} Tuple{hl, hh}:
          -t2 = Nat.add(Nat.add(acc, stride), mul.of2(p, r, stride))
          -t1 = Nat.add(acc, Nat.add(stride, mul.of2(p, r, stride)))
          +hlt1 : Li.Le(1n+t1, b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+t2, b2) =
            (%Equal.sym(Nat, t2,
               t1,
               K.add.assoc(acc, stride, mul.of2(p, r, stride))) : Li.Le(1n+_, b2); hlt1)
          (tree.zero.weaken(lo, p, acc, Nat.double(stride), b1, b2, hle, hl),
           tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, hi, hle, hlt2, hh))
        case False{} Tr.Tree.none{} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, mul.of2(p, r, stride)), b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, t, hle, hlt1, Unit{}), Unit{})
        case True{} Tr.Tree.none{} _:
          -t4 = Nat.add(Nat.add(acc, stride), mul.of2(p, r, stride))
          -t3 = Nat.add(acc, Nat.add(stride, mul.of2(p, r, stride)))
          +hlt1 : Li.Le(1n+t3, b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+t4, b2) =
            (%Equal.sym(Nat, t4,
               t3,
               K.add.assoc(acc, stride, mul.of2(p, r, stride))) : Li.Le(1n+_, b2); hlt1)
          (Unit{}, tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, t, hle, hlt2, Unit{}))
        case False{} Tr.Tree.leaf{_} _:
          +hlt1 : Li.Le(1n+Nat.add(acc, mul.of2(p, r, stride)), b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, _), b2); hlt)
          (tree.zero.set(p, r, v, acc, Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt1, Unit{}), Unit{})
        case True{} Tr.Tree.leaf{_} _:
          -t6 = Nat.add(Nat.add(acc, stride), mul.of2(p, r, stride))
          -t5 = Nat.add(acc, Nat.add(stride, mul.of2(p, r, stride)))
          +hlt1 : Li.Le(1n+t5, b2) =
            (%Equal.sym(Nat, mul.of2(p, r, stride), Nat.mul(Nat.double(Word.to_nat(p, r)), stride), Su.mul.move(Word.to_nat(p, r), stride)) : Li.Le(1n+Nat.add(acc, Nat.add(stride, _)), b2); hlt)
          +hlt2 : Li.Le(1n+t6, b2) =
            (%Equal.sym(Nat, t6,
               t5,
               K.add.assoc(acc, stride, mul.of2(p, r, stride))) : Li.Le(1n+_, b2); hlt1)
          (Unit{}, tree.zero.set(p, r, v, Nat.add(acc, stride), Nat.double(stride), b1, b2, Tr.Tree.none{}, hle, hlt2, Unit{}))

def buf.tree.zero.get(mb: Maybe<&2, Mm.Buffer>, +bound: Nat, +idx: Nat, +i: U32,
  +e: {i == Gr.U(idx) : U32}, +hf: K.Yes(N.fits(32n, idx)), +hle: Li.Le(bound, idx),
  h: BufTreeZero(mb, bound)) ->
  {Maybe.default(&2, Word(32n), Maybe.map(&2, Mm.Buffer, Word(32n), buf => Mm.Buffer.word(buf, i), mb), Word.zero(32n)) == Word.zero(32n) : Word(32n)}:
  match mb h:
    case None{} _: {==}
    case Some{Mm.Buffer{_, +ws, _}} hz:
      -t1 = Nat.mul(Word.to_nat(32n, N.from(32n, idx)), 1n)
      %Equal.sym(U32, i, Gr.U(idx), e) :
        {Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), ws, _), Word.zero(32n)) == Word.zero(32n) : Word(32n)}
      +eto : {t1 == idx : Nat} =
        %N.fits.eq(32n, idx, hf) : {t1 == _ : Nat}
        Li.mul.one(Word.to_nat(32n, N.from(32n, idx)))
      +hle1 : Li.Le(bound, Nat.add(0n, t1)) =
        (%Equal.sym(Nat, t1, idx, eto) : Li.Le(bound, _); hle)
      tree.zero.get(32n, N.from(32n, idx), 0n, 1n, bound, ws, hle1, hz)

def flat.zero.move(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +e: {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}, fz: FlatZero(m, k)) ->
  FlatZero(m2, k):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e) : BufTreeZero(_, Nat.double(k))
  fz

def buf.word.zero.read(+m: Mm.Buffers, +b: U32, +i: U32, hin: W.In(m, b, i), hz: {BufWord(m, b, i) == Word.zero(32n) : Word(32n)}) ->
  {Me.Read(m, b, i) == Some{0} : Maybe<&2, U32>}:
  (+sz, (esz, hlt)) = hin
  {\{Tuple: +d => \{Tuple: +hat => hhas => (+ez : {Mm.Buffer.word(d, i) == Word.zero(32n) : Word(32n)} = (%hat : {Maybe.default(&2, Word(32n), Maybe.map(&2, Mm.Buffer, Word(32n), buf => Mm.Buffer.word(buf, i), _), Word.zero(32n)) == Word.zero(32n) : Word(32n)}; hz); %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, b), Some{d}, hat) : {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, i)) == Some{0} : Maybe<&2, U32>}; %Equal.sym(Bool, Me.Has(d, i), True{}, hhas) : {Bool.pick(Maybe<&2, U32>, _, Some{U32{Mm.Buffer.word(d, i)}}, None{}) == Some{0} : Maybe<&2, U32>}; (%ez : {Some{U32{Mm.Buffer.word(d, i)}} == Some{U32{_}} : Maybe<&2, U32>}; {==})); \{}}; \{}} : @hd2: Sigma<&2, &2, Mm.Buffer, d2 => K.P2({Mm.Buffers.at(m, b) == Some{d2} : Maybe<&2, Mm.Buffer>}, K.Yes(Me.Has(d2, i)))> -> {Me.Read(m, b, i) == Some{0} : Maybe<&2, U32>}}(W.in.of(Mm.Buffers.at(m, b), i, sz, esz, hlt))

def flat.zero.has(+n: Re.Nums, +m: Mm.Buffers, +q: Nat, +k: Nat, +j: Nat,
  +sz: {W.Size(m, 2) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +hj_q: Li.Le(1n+j, Q.times2(13n, q)), +hle: Li.Le(k, j), +fz: FlatZero(m, k)) ->
  St.Has(n, Nt.Flat.word(), m, 2, j):
  +f31q = {Dou.more.times2(q, fq) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  +hfj = N.fits.le(31n, j, Q.times2(13n, q), Li.le([j, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hj_q, {==})), f31q)
  {\{Re.Nums: _ => _ => \{Tuple: in0 => in1 => \{Tuple: z0 => z1 => (0, (0, ((({==}, Unit{}), ({==}, {==})), (buf.word.zero.read(m, 2, St.At(j), in0, z0), buf.word.zero.read(m, 2, U32.add(St.At(j), 1), in1, z1))))); \{}}; \{}}; \{}} : @n2: Re.Nums -> @hin2: K.P2(W.In(m, 2, St.At(j)), W.In(m, 2, U32.add(St.At(j), 1))) -> @hz2: K.P2({BufWord(m, 2, St.At(j)) == Word.zero(32n) : Word(32n)}, {BufWord(m, 2, U32.add(St.At(j), 1)) == Word.zero(32n) : Word(32n)}) -> St.Has(n2, Nt.Flat.word(), m, 2, j)}(n, Rf.buf.in.slot(m, 2, q, j, sz, fq, hj_q), (+hle0 = le.double(k, j, hle); +hle1 = Li.le([Nat.double(k), Nat.double(j)], [Li.F{Li.V{0n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.C{1n}, Li.V{1n}}, (hle0, {==})); (buf.tree.zero.get(Mm.Buffers.at(m, 2), Nat.double(k), Nat.double(j), St.At(j), St.at.u(j), Q.fits.double(j, 31n, hfj), hle0, fz), buf.tree.zero.get(Mm.Buffers.at(m, 2), Nat.double(k), 1n+Nat.double(j), U32.add(St.At(j), 1), St.at.next.u(j), Q.fits.bit(True{}, j, 31n, hfj), hle1, fz))))

def flat.get.has.go(fws: List<&2, Nt.Wd>, a: Nat, +n: Re.Nums, +m: Mm.Buffers, +q: Nat, +i: Nat,
  +sz: {W.Size(m, 2) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +ha_q: Li.Le(1n+Nat.add(a, i), Q.times2(13n, q)),
  hfmem: St.Words(fws, n, m, 2, i),
  +fz: FlatZero(m, Te.add.of2(fws, i))) ->
  St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m, 2, Nat.add(a, i)):
  match fws a hfmem:
    case Nil{} +a0 _:
      flat.zero.has(n, m, q, i, Nat.add(a0, i), sz, fq, ha_q, Li.le([a0, i], [], Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}), fz)
    case Con{_, _} 0n Tuple{h0, _}:
      h0
    case Con{_, +rest} 1n++p Tuple{_, more}:
      +ek = K.add.succ(p, i)
      +er = K.add.succ(List.length(&2, Nt.Wd, rest), i)
      %ek : St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(rest, p), Nt.Flat.word()), m, 2, _)
      flat.get.has.go(rest, p, n, m, q, 1n+i, sz, fq,
        (%Equal.sym(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); ha_q),
        more,
        (%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), er) : FlatZero(m, _); fz))

def flat.get.body.has(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +fws: List<&2, Nt.Wd>, +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +eright: {O.Right(Cd.Low8(a), 2n) == St.At(a) : U32},
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()) == w : Nt.Wd},
  +hr1: Fr.Room(m1, top),
  hi1: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m1), r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 43, e_ins, Te.from_nat.of2(vs), Cd.Low8(a), xh, yl, yh),
  hhas: St.Has(n, Maybe.default(&2, Nt.Wd, Nt.Wds.get(fws, a), Nt.Flat.word()), m1, 2, Nat.add(a, 0n))) ->
  Sigma<&2, &1, Mm.Buffers, m2 =>
    P2T(Bl.Same3(m1, m2), P2T(SameFlat(m1, m2), P2T({Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>},
      P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
        Turns.of2(two, pc, cs, top, bank, acc, m1, m2)))))>:
  (+rl, (+rh, (rw0, (rlo0, rhi0)))) = hhas
  -t2 = O.Right(Cd.Low8(a), 2n)
  +t1 = Te.from_nat.of2(vs)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +rw : Re.Is(n, w, rl, rh) = (%ew : Re.Is(n, _, rl, rh); rw0)
  +rlo : F.At(m1, 2, t2, rl) =
    (%Equal.sym(U32, t2, St.At(a), eright) : F.At(m1, 2, _, rl);
     %K.add.zero(a) : F.At(m1, 2, St.At(_), rl); rlo0)
  +rhi : F.At(m1, 2, U32.add(t2, 1), rh) =
    (%Equal.sym(U32, t2, St.At(a), eright) : F.At(m1, 2, U32.add(_, 1), rh);
     %K.add.zero(a) : F.At(m1, 2, U32.add(St.At(_), 1), rh); rhi0)
  +slot = Te.add.of2(vs, fp)
  +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}
  +hfit = Fr.room.fits(m1, top, slot, hr1, hlt_end)
  +hge6 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
  {\{Tuple: +m22 => +hp => (+sp2 = List.length(&2, Fr.Saved, cs); +t3 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +slot2 = Te.add.of2(vs, fp2); +hp2 : {T.Puts(m1, 0, S.Place(U32.from_nat(fp2), t1), rl, rh) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, S.Place(U32.from_nat(fp2), t1), St.At(slot2), Sp.place.comm(fp2, List.length(&2, Nt.Wd, vs))) : {T.Puts(m1, 0, _, rl, rh) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); (m22, (Bl.same3.put(m1, 0, St.At(slot2), rl, rh, m22, hp, {==}), (same.flat.put(m1, 0, St.At(slot2), rl, rh, m22, hp, {==}), (same.buf.put(m1, 0, St.At(slot2), rl, rh, m22, 2, hp, {==}), ((Sp.inv.put.snoc(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, w, rl, rh, m1, m22, hgs, hvs, hsp, hp, rw, hi1), r5.put.ctl(m1, slot2, rl, rh, m22, hp, hfit, hge6, r5_1)), D.one(43, two, pc, U32.from_nat(fp2), t3, U32.from_nat(sp2), acc, e_ins, t1, Cd.Low8(a), xh, yl, yh, m1, False{}, U32.add(pc, 4), U32.from_nat(fp2), t3, U32.from_nat(sp2), acc, t1, rl, rh, U32.from_nat(fp2), m1, m22, ins, Rs.flat_get(Cd.Low8(a), xh, yl, yh, m1, rl, rh, rlo, rhi)(two)(pc)(U32.from_nat(fp2))(t3)(U32.from_nat(sp2))(acc)(e_ins)(t1), ({==}, {==}), hp2))))))); \{}} : @can2: W.Can.two(m1, 0, St.At(Fr.add.of2(vs, cs, top, bank)), rl, rh) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m1, m23), P2T(SameFlat(m1, m23), P2T({Mm.Buffers.at(m23, 2) == Mm.Buffers.at(m1, 2) : Maybe<&2, Mm.Buffer>}, P2T(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m23), Turns.of2(two, pc, cs, top, bank, acc, m1, m23)))))>}(Fr.room.can(m1, top, slot, rl, rh, hr1, hlt_end))

# LAW: Ma.Op.flat_get reads slot a of buffer 2 (matching Nt.Flat.get, including zero-initialized slots) and appends to vs in <= 2 steps
def ins.flat_get(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hhas: K.Yes(Nt.Mem.has(a, Te.pages.get(ws))),
  +ew: {Maybe.default(&2, Nt.Wd, Nt.Wds.get(Te.ws.get(ws), a), Nt.Flat.word()) == w : Nt.Wd},
  fz: FlatZero(m, Te.length.of6(ws)),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 43, e_ins, Te.from_nat.of2(vs), Cd.Low8(a), xh, yl, yh)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2), K.P2(Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, Nt.Wds.snoc(vs, w), cs, bank, m2),
      K.P2(FlatZero(m2, Te.length.of6(ws)),
        at.Steps(k, c, most, m2, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>:
  (+hi, r5) = hi5
  -t2 = Nt.Wds.snoc(vs, w)
  +t1: Nt.State = Nt.State{ws, gs, pg, cap, ok}
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs, {==}))
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, t1, vs, cs, bank, m, hi), hsp, htop)
  {\{Tuple: +k2 => \{Tuple: +m12 => (-t4 = Mm.Buffers.at(m12, 2); \{Tuple: +ws12 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm1 => \{Tuple: r5_1 => hup => (+fws = Te.ws.get(ws); +s3_1 = Bl.same3.low(ws12, m, m12, lw); +sf_1 = same.flat.low(ws12, m, m12, lw); +s2_1 = same.buf.low(ws12, m, m12, 2, {==}, lw); +hi1 = Sp.inv.low(n, top, two, t1, vs, cs, bank, ws12, m, m12, lw, hgs, hvs_le, hsp, calm1, hi); +fz1 = flat.zero.move(m, m12, List.length(&2, Nt.Wd, fws), s2_1, fz); {\{Tuple: +m22 => \{Tuple: s3_2 => \{Tuple: sf_2 => \{Tuple: s2_2 => \{Tuple: hi2 => turn => (+sp2 = List.length(&2, Fr.Saved, cs); +t3 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +at2 = Aw.going(Md.Steps(k2, c, most), left, two, pc, U32.from_nat(fp2), t3, U32.from_nat(sp2), acc, m12, U32.add(pc, 4), U32.from_nat(fp2), t3, U32.from_nat(sp2), acc, m22, b, ts, gs_h, xs, qs, most, hup, turn); (1n+k2, (m22, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same.flat.trans(m, m12, m22, sf_1, sf_2), (hi2, (flat.zero.move(m12, m22, List.length(&2, Nt.Wd, fws), s2_2, fz1), %Equal.sym(Md.Cfg, Md.Steps(1n+k2, c, most), Md.Step.Steps(k2, c, most), Sp.steps.succ(k2, c, most)) : Aw.At(_, m22, U32.add(pc, 4), U32.from_nat(fp2), t3, U32.from_nat(sp2), two, acc, gs_h, xs, qs); at2)))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @hbody2: Sigma<&2, &1, Mm.Buffers, m25 => P2T(Bl.Same3(m12, m25), P2T(SameFlat(m12, m25), P2T({Mm.Buffers.at(m25, 2) == t4 : Maybe<&2, Mm.Buffer>}, P2T(Inv5(n, top, two, t1, t2, cs, bank, m25), Turns.of2(two, pc, cs, top, bank, acc, m12, m25)))))> -> Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m25 => K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m25), K.P2(SameFlat(m, m25), K.P2(Inv5(n, top, two, t1, t2, cs, bank, m25), K.P2(FlatZero(m25, List.length(&2, Nt.Wd, fws)), at.Steps(k0, c, most, m25, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>}({\{Tuple: +hi12 => r5_12 => (+hr1 = inv.room(n, top, two, t1, vs, cs, bank, m12, hi12); +harr = inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m12, hi12); {\{Tuple: hfmem => \{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: hsz => _ => (+fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hle_q : Li.Le(1n+a, Q.times2(13n, q)) = K.le.trans(1n+a, Q.times2(13n, Te.pages.get(ws)), Q.times2(13n, q), mem.has.le(a, Te.pages.get(ws), hhas), (%Dou.mul.times2(13n, Te.pages.get(ws)) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Nat.mul(Te.pages.get(ws), Q.times2(13n, 1n)), _); Li.le.mul(Te.pages.get(ws), q, Q.times2(13n, 1n), hle_pq))); +hf8 = le.q.fits8(a, q, fq, hle_q); +eright = Rf.low8.right2(a, hf8); +ha0 : Li.Le(1n+Nat.add(a, 0n), Q.times2(13n, q)) = (%Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q); +fz0 : FlatZero(m12, Nat.add(Te.length.of6(ws), 0n)) = (%Equal.sym(Nat, Nat.add(Te.length.of6(ws), 0n), Te.length.of6(ws), K.add.zero(Te.length.of6(ws))) : FlatZero(m12, _); fz1); flat.get.body.has(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, Te.ws.get(ws), a, w, e_ins, xh, yl, yh, m12, pc, acc, hgs, hvs, hsp, eright, ew, hr1, hi12, r5_12, fins(m12)(ws12)(lw), flat.get.has.go(Te.ws.get(ws), a, n, m12, q, 0n, hsz, fq, ha0, hfmem, fz0))); \{}}; \{}}; \{}}; \{}}; \{}} : @harr02: K.P2(St.Words(Te.ws.get(ws), n, m12, 2, 0n), St.Counts(m12, 2, 18n, Te.pages.get(ws))) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m12, m23), P2T(SameFlat(m12, m23), P2T({Mm.Buffers.at(m23, 2) == t4 : Maybe<&2, Mm.Buffer>}, P2T(Inv5(n, top, two, t1, t2, cs, bank, m23), Turns.of2(two, pc, cs, top, bank, acc, m12, m23)))))>}(harr)); \{}} : @hi52: Inv5(n, top, two, t1, vs, cs, bank, m12) -> Sigma<&2, &1, Mm.Buffers, m24 => P2T(Bl.Same3(m12, m24), P2T(SameFlat(m12, m24), P2T({Mm.Buffers.at(m24, 2) == t4 : Maybe<&2, Mm.Buffer>}, P2T(Inv5(n, top, two, t1, t2, cs, bank, m24), Turns.of2(two, pc, cs, top, bank, acc, m12, m24)))))>}((hi1, r5_1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs_h, xs, qs, most) -> Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m27 => K.P2(L.Le(k3, 2n), K.P2(Bl.Same3(m, m27), K.P2(SameFlat(m, m27), K.P2(Inv5(n, top, two, t1, t2, cs, bank, m27), K.P2(FlatZero(m27, Te.length.of6(ws)), at.Steps(k3, c, most, m27, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>}(Hs.wake5(c, m, pc, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, t1, vs, cs, bank, m, hi), r5, nz, hat))

def buf.tree.zero.write.of(+m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +idx: Nat, +b1: Nat, +b2: Nat,
  +e: {i == Gr.U(idx) : U32}, +hf: K.Yes(N.fits(32n, idx)),
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+idx, b2),
  hz: BufTreeZero(Mm.Buffers.at(m, 2), b1), hc: W.Changed(m, 2, i, v, m2)) ->
  BufTreeZero(Mm.Buffers.at(m2, 2), b2):
  (+d, (+hat, (_, em))) = hc
  +t2 = N.from(32n, idx)
  -t1 = Nat.mul(Word.to_nat(32n, t2), 1n)
  %em : BufTreeZero(Mm.Buffers.at(_, 2), b2)
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(W.Written(m, 2, i, v, d), 2), Some{Te2.with_word.bits(d, i, v)},
    W.with.same(m, 2, Te2.with_word.bits(d, i, v))) : BufTreeZero(_, b2)
  {\{Mm.Buffer: _ => +ws => _ => hz0 => (%Equal.sym(U32, i, Gr.U(idx), e) : TreeZero(Tr.Tree.set(Word(32n), ws, _, Zf32.Float32.bits(v)), 32n, 0n, 1n, b2); +eto : {t1 == idx : Nat} = Equal.trans(Nat, t1, Word.to_nat(32n, t2), idx, Li.mul.one(Word.to_nat(32n, t2)), N.fits.eq(32n, idx, hf)); +hlt1 : Li.Le(1n+Nat.add(0n, t1), b2) = (%Equal.sym(Nat, t1, idx, eto) : Li.Le(1n+_, b2); hlt); tree.zero.set(32n, t2, Zf32.Float32.bits(v), 0n, 1n, b1, b2, ws, hle, hlt1, hz0)); \{}} : @d2: Mm.Buffer -> @hz2: BufTreeZero(Some{d2}, b1) -> BufTreeZero(Some{Te2.with_word.bits(d2, i, v)}, b2)}(d, (%hat : BufTreeZero(_, b1); hz))

def buf.tree.zero.write(+m: Mm.Buffers, +i: U32, +v: U32, +m2: Mm.Buffers, +idx: Nat, +b1: Nat, +b2: Nat,
  +e: {i == Gr.U(idx) : U32}, +hf: K.Yes(N.fits(32n, idx)),
  +hle: Li.Le(b1, b2), +hlt: Li.Le(1n+idx, b2),
  w: {Me.Write(m, 2, i, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  hz: BufTreeZero(Mm.Buffers.at(m, 2), b1)) ->
  BufTreeZero(Mm.Buffers.at(m2, 2), b2):
  buf.tree.zero.write.of(m, i, v, m2, idx, b1, b2, e, hf, hle, hlt, hz, W.changed(m, 2, i, v, m2, w))

def flat.sets.len(fws: List<&2, Nt.Wd>, a: Nat, +w: Nt.Wd) ->
  K.P2(Li.Le(List.length(&2, Nt.Wd, fws), length.of2(fws, a, w)),
       Li.Le(1n+a, length.of2(fws, a, w))):
  match fws a:
    case Nil{} 0n:
      ({==}, {==})
    case Nil{} 1n++p:
      ({==}, K.p2.snd(Li.Le(0n, length.of2(fws, p, w)), Li.Le(1n+p, length.of2(fws, p, w)), flat.sets.len(fws, p, w)))
    case Con{_, +rest} 0n:
      (K.le.refl(1n+List.length(&2, Nt.Wd, rest)), Li.le([List.length(&2, Nt.Wd, rest)], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}))
    case Con{_, +rest} 1n++p:
      flat.sets.len(rest, p, w)

def flat.zero.put.go(+m: Mm.Buffers, +m2: Mm.Buffers, +k1: Nat, +k2: Nat, +a: Nat, +lo: U32, +hi: U32,
  +hfa: K.Yes(N.fits(31n, a)), +hlen1: Li.Le(k1, k2), +hlen2: Li.Le(1n+a, k2),
  fz: FlatZero(m, k1),
  hf: Sigma<&2, &2, Mm.Buffers, c => K.P2({Me.Write(m, 2, St.At(a), lo) == Some{c} : Maybe<&2, Mm.Buffers>}, {Me.Write(c, 2, U32.add(St.At(a), 1), hi) == Some{m2} : Maybe<&2, Mm.Buffers>})>) ->
  FlatZero(m2, k2):
  (+c, (w1, w2)) = hf
  +hd1 = le.double(k1, k2, hlen1)
  +hd2 = le.double(1n+a, k2, hlen2)
  +hlt0 = Li.le([Nat.double(a), Nat.double(k2)], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hd2, {==}))
  +fzc = buf.tree.zero.write(m, St.At(a), lo, c, Nat.double(a), Nat.double(k1), Nat.double(k2), St.at.u(a), Q.fits.double(a, 31n, hfa), hd1, hlt0, w1, fz)
  buf.tree.zero.write(c, U32.add(St.At(a), 1), hi, m2, 1n+Nat.double(a), Nat.double(k2), Nat.double(k2), St.at.next.u(a), Q.fits.bit(True{}, a, 31n, hfa), K.le.refl(Nat.double(k2)), hd2, w2, fzc)

def words.put.flat_sets.go(fws: List<&2, Nt.Wd>, a: Nat, +m: Mm.Buffers, +q: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers, +n: Re.Nums, +w: Nt.Wd, +i: Nat,
  +p: W.Put(m, 2, St.At(Nat.add(a, i)), l0, h0, m2),
  +sz: {W.Size(m, 2) == Some{Te.mul.of2(q)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)),
  +f31q: K.Yes(N.fits(31n, Q.times2(13n, q))),
  +hfk: N.Yes.fits3(a, i),
  +hai: Li.Le(1n+Nat.add(a, i), Q.times2(13n, q)),
  +hf: K.Yes(N.fits(31n, Te.add.of2(fws, i))),
  hr: Re.Is(n, w, l0, h0), h: St.Words(fws, n, m, 2, i), +fz: FlatZero(m, Te.add.of2(fws, i))) ->
  St.Words(Nt.Flat.sets(fws, a, w), n, m2, 2, i):
  match fws a h:
    case Nil{} 0n _:
      ((l0, (h0, (hr, W.puts.there(m, 2, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))), Unit{})
    case Nil{} 1n++j _:
      +hi_lt = Li.le([i, j, Q.times2(13n, q)], [Li.f.P9()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{2n}, (hai, {==}))
      +hfi = N.fits.le(31n, i, Q.times2(13n, q), Li.le([i, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hi_lt, {==})), f31q)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.P{Li.C{1n}, Li.V{0n}}, Li.p.C6(), {==})))
      +h0_m = flat.zero.has(n, m, q, i, i, sz, fq, hi_lt, K.le.refl(i), fz)
      +ek = K.add.succ(j, i)
      (St.word.put.at(m, 2, 1n+Nat.add(j, i), l0, h0, m2, n, Nt.Flat.word(), i, p, hfk, hfi, hne, h0_m),
       words.put.flat_sets.go(fws, j, m, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, 2, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hai),
         N.fits.le(31n, 1n+i, Q.times2(13n, q), hi_lt, f31q), hr, Unit{},
         {\{None: _ => Unit{}; \{Some: \{Mm.Buffer: _ => ws => _ => hz => tree.zero.weaken(ws, 32n, 0n, 1n, Nat.double(i), Nat.double(1n+i), le.double(i, 1n+i, Li.le([i], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==})), hz); \{}}; \{}}} : @mb2: Maybe<&2, Mm.Buffer> -> @h2: BufTreeZero(mb2, Nat.double(i)) -> BufTreeZero(mb2, Nat.double(1n+i))}(Mm.Buffers.at(m, 2), fz)))
    case Con{_, +rest} 0n Tuple{_, more}:
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      ((l0, (h0, (hr, W.puts.there(m, 2, St.At(i), l0, h0, m2, St.at.ne.next(i, hfk), p)))),
       Rf.words.put.below(rest, m, 2, i, l0, h0, m2, n, 1n+i, p, hfk, hf2, K.le.refl(1n+i), more))
    case Con{+v, +rest} 1n++j Tuple{x, more}:
      +hfi = N.fits.le(31n, i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.V{0n}, Li.p.C6(), {==}), hfk)
      +hne = K.lt.ne(i, 1n+Nat.add(j, i), K.le.lt(i, 1n+Nat.add(j, i), Li.le([i, j], [], Li.P{Li.C{1n}, Li.V{0n}}, Li.p.C6(), {==})))
      +ek = K.add.succ(j, i)
      +er = K.add.succ(List.length(&2, Nt.Wd, rest), i)
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), er) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      (St.word.put.at(m, 2, 1n+Nat.add(j, i), l0, h0, m2, n, v, i, p, hfk, hfi, hne, x),
       words.put.flat_sets.go(rest, j, m, q, l0, h0, m2, n, w, 1n+i,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : W.Put(m, 2, St.At(_), l0, h0, m2); p),
         sz, fq, f31q,
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : K.Yes(N.fits(31n, _)); hfk),
         (%Equal.sym(Nat, Nat.add(j, 1n+i), 1n+Nat.add(j, i), ek) : Li.Le(1n+_, Q.times2(13n, q)); hai),
         hf2, hr, more,
         (%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), er) : FlatZero(m, _); fz)))

def buf.slot.holds(+m: Mm.Buffers, +pg: Nat, +k: Nat, +hpg: Li.Le(1n, pg), +hk: Li.Le(1n+k, 8192n),
  hcnt: St.Counts(m, 1, 16n, pg)) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m, 1, St.At(k), lo, hi)>>:
  (+q, (hle_pq, (hlt_q, (hsz, _)))) = hcnt
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_1q = K.le.trans(1n, pg, q, hpg, hle_pq)
  +hle_k : Li.Le(1n+k, Q.times2(13n, q)) =
    K.le.trans(1n+k, 8192n, Q.times2(13n, q), hk,
      (%Dou.mul.times2(13n, q) : Li.Le(8192n, _); Li.le.mul(1n, q, 8192n, hle_1q)))
  {\{Tuple: in0 => in1 => {\{Tuple: lo2 => hlo => \{Tuple: hi2 => hhi => (lo2, (hi2, (hlo, hhi))); \{}}; \{}} : @r02: Sigma<&2, &2, U32, lo3 => {Me.Read(m, 1, St.At(k)) == Some{lo3} : Maybe<&2, U32>}> -> @r12: Sigma<&2, &2, U32, hi3 => {Me.Read(m, 1, U32.add(St.At(k), 1)) == Some{hi3} : Maybe<&2, U32>}> -> Sigma<&2, &2, U32, lo3 => Sigma<&2, &2, U32, hi3 => W.Holds(m, 1, St.At(k), lo3, hi3)>>}(Rf.read.in(m, 1, St.At(k), in0), Rf.read.in(m, 1, U32.add(St.At(k), 1), in1)); \{}} : @hin2: K.P2(W.In(m, 1, St.At(k)), W.In(m, 1, U32.add(St.At(k), 1))) -> Sigma<&2, &2, U32, lo5 => Sigma<&2, &2, U32, hi5 => W.Holds(m, 1, St.At(k), lo5, hi5)>>}(Rf.buf.in.slot(m, 1, q, k, hsz, fq, hle_k))

def slot.has.unit(+n: Re.Nums, +m2: Mm.Buffers, +k: Nat, +w: Nt.Wd, ru: @+lo: U32 -> @+hi: U32 -> Re.Is(n, w, lo, hi),
  h: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(m2, 1, St.At(k), lo, hi)>>) ->
  St.Has(n, w, m2, 1, k):
  (+lo, (+hi, hh)) = h
  (lo, (hi, (ru(lo)(hi), hh)))

def arrays.put.flat_sets.of(+fws: List<&2, Nt.Wd>, +fpg: Nat, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +m: Mm.Buffers, +m2: Mm.Buffers, +n: Re.Nums,
  +p: W.Put(m, 2, St.At(a), lo, hi, m2),
  +ha: Li.Le(1n+a, Q.times2(13n, fpg)),
  +hfws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, fws))),
  hr: Re.Is(n, w, lo, hi), +fz: FlatZero(m, List.length(&2, Nt.Wd, fws)),
  harr: K.P2(St.Words(fws, n, m, 2, 0n), St.Counts(m, 2, 18n, fpg))) ->
  K.P2(St.Arrays(Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}, n, m2), FlatZero(m2, length.of2(fws, a, w))):
  (hfmem, (+q, (+hle_pq, (+hlt_q, (+hsz, (hcp, hcq)))))) = harr
  -t1 = Nat.add(a, 0n)
  +fq : K.Yes(N.fits(16n, q)) = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+a, Q.times2(13n, q)) =
    K.le.trans(1n+a, Q.times2(13n, fpg), Q.times2(13n, q), ha,
      (%Dou.mul.times2(13n, fpg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(fpg), _);
       Li.le.mul(fpg, q, Q.times2(13n, 1n), hle_pq)))
  +f31q = {Dou.more.times2(q, fq) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  +hfa = N.fits.le(31n, a, Q.times2(13n, q), Li.le([a, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle_q, {==})), f31q)
  +p0 : W.Put(m, 2, St.At(t1), lo, hi, m2) = (%Equal.sym(Nat, t1, a, K.add.zero(a)) : W.Put(m, 2, St.At(_), lo, hi, m2); p)
  +hle_q0 : Li.Le(1n+t1, Q.times2(13n, q)) = (%Equal.sym(Nat, t1, a, K.add.zero(a)) : Li.Le(1n+_, Q.times2(13n, q)); hle_q)
  +hfa0 : K.Yes(N.fits(31n, t1)) = (%Equal.sym(Nat, t1, a, K.add.zero(a)) : K.Yes(N.fits(31n, _)); hfa)
  +hfws0 : K.Yes(N.fits(31n, Te.add.of5(fws))) =
    (%Equal.sym(Nat, Te.add.of5(fws), List.length(&2, Nt.Wd, fws), K.add.zero(List.length(&2, Nt.Wd, fws))) : K.Yes(N.fits(31n, _)); hfws)
  +fz0 : FlatZero(m, Te.add.of5(fws)) =
    (%Equal.sym(Nat, Te.add.of5(fws), List.length(&2, Nt.Wd, fws), K.add.zero(List.length(&2, Nt.Wd, fws))) : FlatZero(m, _); fz)
  ((words.put.flat_sets.go(fws, a, m, q, lo, hi, m2, n, w, 0n, p0, hsz, fq, f31q, hfa0, hle_q0, hfws0, hr, hfmem, fz0),
    Wr.counts.put.buf(m, 2, St.At(a), lo, hi, m2, 2, 18n, fpg, p, {==}, (q, (hle_pq, (hlt_q, (hsz, (hcp, hcq))))))),
   {\{Tuple: hlen1 => hlen2 => flat.zero.put.go(m, m2, List.length(&2, Nt.Wd, fws), length.of2(fws, a, w), a, lo, hi, hfa, hlen1, hlen2, fz, W.first(m, 2, St.At(a), lo, hi, m2, p)); \{}} : @hlens2: K.P2(Li.Le(List.length(&2, Nt.Wd, fws), length.of2(fws, a, w)), Li.Le(1n+a, length.of2(fws, a, w))) -> FlatZero(m2, length.of2(fws, a, w))}(flat.sets.len(fws, a, w)))

def inv.put.flat_sets(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +a: Nat, +w: Nt.Wd, +lo: U32, +hi: U32,
  +hpg: Li.Le(1n, pg),
  +p: W.Put(m, 2, St.At(a), lo, hi, m2),
  +ha: Li.Le(1n+a, Q.times2(13n, Te.pages.get(ws))),
  +hfws: K.Yes(N.fits(31n, Te.length.of6(ws))),
  hr: Re.Is(n, w, lo, hi), fz: FlatZero(m, Te.length.of6(ws)),
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.P2(Sp.Inv(n, top, two, Nt.State{Te.set.flat(ws, a, w), gs, pg, cap, ok}, vs, cs, bank, m2),
       FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Te.ws.get(ws), a, w)))):
  (hcalm, (hroom, ((hgs, (hmem, (hcnt, harr))), (hvs, hcalls)))) = hinv
  +fws = Te.ws.get(ws)
  +fpg = Te.pages.get(ws)
  +t1: Nt.Wd = Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}
  -t2 = Nt.Wds.set(ws, Nt.Flat.at(), t1)
  {\{Tuple: harr1 => fz2 => (+hcnt2 = Wr.counts.put.buf(m, 2, St.At(a), lo, hi, m2, 1, 16n, pg, p, {==}, hcnt); +harr2 : St.Arrays(Nt.Mem.get(t2, Nt.Flat.at()), n, m2) = (%Equal.sym(Nt.Wd, Nt.Mem.get(t2, Nt.Flat.at()), t1, Wr.mem.get.set.at1(ws, t1)) : St.Arrays(_, n, m2); harr1); ((Wr.calm.put.buf(m, 2, St.At(a), lo, hi, m2, two, p, {==}, {==}, hcalm), (Fr.room.put(m, 2, St.At(a), lo, hi, m2, top, p, hroom), ((St.words.put.buf(gs, m, 2, St.At(a), lo, hi, m2, n, 0, 8n, p, {==}, hgs), ({\{Nil: _ => (slot.has.unit(n, m2, 0n, Nt.Wd.raw{Nil{}}, lo2 => hi2 => Unit{}, buf.slot.holds(m2, pg, 0n, hpg, {==}, hcnt2)), (slot.has.unit(n, m2, 1n, t1, lo2 => hi2 => Unit{}, buf.slot.holds(m2, pg, 1n, hpg, {==}, hcnt2)), Unit{})); \{Con: _ => \{Nil: \{Tuple: h0 => _ => (h0, (slot.has.unit(n, m2, 1n, t1, lo2 => hi2 => Unit{}, buf.slot.holds(m2, pg, 1n, hpg, {==}, hcnt2)), Unit{})); \{}}; \{Con: _ => _ => \{Tuple: h0 => \{Tuple: \{Tuple: lo2 => \{Tuple: hi2 => \{Tuple: _ => hh => hrest => (h0, ((lo2, (hi2, (Unit{}, hh))), hrest)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @ws2: List<&2, Nt.Wd> -> @h2: St.Words(ws2, n, m2, 1, 0n) -> St.Words(Nt.Wds.set(ws2, Nt.Flat.at(), t1), n, m2, 1, 0n)}(ws, St.words.put.buf(ws, m, 2, St.At(a), lo, hi, m2, n, 1, 0n, p, {==}, hmem)), (hcnt2, harr2))), (St.words.put.buf(vs, m, 2, St.At(a), lo, hi, m2, n, 0, Fr.fp.of2(cs, top, bank), p, {==}, hvs), Wr.calls.put.buf(cs, n, top, m, 2, St.At(a), lo, hi, m2, p, {==}, hcalls))))), fz2)); \{}} : @haf2: K.P2(St.Arrays(t1, n, m2), FlatZero(m2, length.of2(fws, a, w))) -> K.P2(Sp.Inv(n, top, two, Nt.State{t2, gs, pg, cap, ok}, vs, cs, bank, m2), FlatZero(m2, length.of2(fws, a, w)))}(arrays.put.flat_sets.of(fws, fpg, a, w, lo, hi, m, m2, n, p, ha, hfws, hr, fz, harr))

# LAW: Ma.Op.flat_set writes w at slot a of buffer 2 (matching Nt.Flat.set / Nt.Flat.sets), preserving Inv5, FlatZero, Bl.Same3, SameFlat in <= 2 steps
def ins.flat_set(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +a: Nat, +w: Nt.Wd, +e_ins: U32, +xh: U32, +lo: U32, +hi: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top), +hpg: Li.Le(1n, pg),
  +hhas: K.Yes(Nt.Mem.has(a, Te.pages.get(ws))),
  +hfws: K.Yes(N.fits(31n, Te.length.of6(ws))),
  hr: Re.Is(n, w, lo, hi), fz: FlatZero(m, Te.length.of6(ws)),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 57, e_ins, 0, Cd.Low8(a), xh, lo, hi)) ->
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n), K.P2(Bl.Same3(m, m2), K.P2(SameFlat(m, m2),
      K.P2(Inv5(n, top, two, Nt.State{Te.set.flat(ws, a, w), gs, pg, cap, ok}, vs, cs, bank, m2),
        K.P2(FlatZero(m2, List.length(&2, Nt.Wd, Nt.Flat.sets(Te.ws.get(ws), a, w))),
          at.Steps(k, c, most, m2, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>:
  (+hi0, r5) = hi5
  +t7: Nt.State = Nt.State{ws, gs, pg, cap, ok}
  -t4: Nt.State = Nt.State{Te.set.flat(ws, a, w), gs, pg, cap, ok}
  +t3 = O.Right(Cd.Low8(a), 2n)
  -t2 = List.length(&2, Nt.Wd, Nt.Flat.sets(Te.ws.get(ws), a, w))
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, t7, vs, cs, bank, m, hi0), hsp, htop)
  {\{Tuple: +k2 => \{Tuple: +m12 => \{Tuple: +ws12 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm1 => \{Tuple: r5_1 => hup => (+fws = Te.ws.get(ws); +fpg = Te.pages.get(ws); -t6: Nt.State = Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws, a, w), fpg}), gs, pg, cap, ok}; +s3_1 = Bl.same3.low(ws12, m, m12, lw); +sf_1 = same.flat.low(ws12, m, m12, lw); +s2_1 = same.buf.low(ws12, m, m12, 2, {==}, lw); +hi1 = Sp.inv.low(n, top, two, t7, vs, cs, bank, ws12, m, m12, lw, hgs, hvs, hsp, calm1, hi0); +fz1 = flat.zero.move(m, m12, List.length(&2, Nt.Wd, fws), s2_1, fz); {\{Tuple: +m24 => \{Tuple: s3_2 => \{Tuple: sf_2 => \{Tuple: hi22 => \{Tuple: fz22 => turn => (+sp2 = List.length(&2, Fr.Saved, cs); +t8 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +at2 = Aw.going(Md.Steps(k2, c, most), left, two, pc, U32.from_nat(fp2), t8, U32.from_nat(sp2), acc, m12, U32.add(pc, 4), U32.from_nat(fp2), t8, U32.from_nat(sp2), acc, m24, b, ts, gs_h, xs, qs, most, hup, turn); (1n+k2, (m24, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m24, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same.flat.trans(m, m12, m24, sf_1, sf_2), (hi22, (fz22, %Equal.sym(Md.Cfg, Md.Steps(1n+k2, c, most), Md.Step.Steps(k2, c, most), Sp.steps.succ(k2, c, most)) : Aw.At(_, m24, U32.add(pc, 4), U32.from_nat(fp2), t8, U32.from_nat(sp2), two, acc, gs_h, xs, qs); at2)))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @hbody2: Sigma<&2, &1, Mm.Buffers, m27 => P2T(Bl.Same3(m12, m27), P2T(SameFlat(m12, m27), P2T(Inv5(n, top, two, t6, vs, cs, bank, m27), P2T(FlatZero(m27, length.of2(fws, a, w)), Turns.of2(two, pc, cs, top, bank, acc, m12, m27)))))> -> Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m27 => K.P2(L.Le(k0, 2n), K.P2(Bl.Same3(m, m27), K.P2(SameFlat(m, m27), K.P2(Inv5(n, top, two, t6, vs, cs, bank, m27), K.P2(FlatZero(m27, length.of2(fws, a, w)), at.Steps(k0, c, most, m27, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>}({\{Tuple: +hi12 => r5_12 => (+harr = inv.arrays(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m12, hi12); {\{Tuple: _ => \{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: hsz => _ => (+fpg3 = Te.pages.get(ws); +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hle_q : Li.Le(1n+a, Q.times2(13n, q)) = K.le.trans(1n+a, Q.times2(13n, fpg3), Q.times2(13n, q), mem.has.le(a, Te.pages.get(ws), hhas), (%Dou.mul.times2(13n, fpg3) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(fpg3), _); Li.le.mul(fpg3, q, Q.times2(13n, 1n), hle_pq))); +hf8 = le.q.fits8(a, q, fq, hle_q); +eright = Rf.low8.right2(a, hf8); {\{Tuple: +m22 => +hp => (+fws2 = Te.ws.get(ws); +fpg2 = Te.pages.get(ws); -t5: Nt.State = Nt.State{Nt.Wds.set(ws, Nt.Flat.at(), Nt.Wd.flat{Nt.Flat.sets(fws2, a, w), fpg2}), gs, pg, cap, ok}; {\{Tuple: hi2 => fz2 => (+sp3 = List.length(&2, Fr.Saved, cs); +fp3 = Fr.of6.of2(sp3, top, bank); +alt = Fr.of4.of2(sp3, top, bank); +hp_ch : {T.Puts(m12, 2, t3, lo, hi) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t3, St.At(a), eright) : {T.Puts(m12, 2, _, lo, hi) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); (m22, (Bl.same3.put(m12, 2, St.At(a), lo, hi, m22, hp, {==}), (same.flat.put(m12, 2, St.At(a), lo, hi, m22, hp, {==}), ((hi2, r5.put.buf(m12, 2, St.At(a), lo, hi, m22, hp, {==}, r5_12)), (fz2, D.none(57, two, pc, fp3, alt, U32.from_nat(sp3), acc, e_ins, 0, Cd.Low8(a), xh, lo, hi, m12, False{}, U32.add(pc, 4), fp3, alt, U32.from_nat(sp3), acc, 0, Cd.Low8(a), xh, fp3, m22, fins(m12)(ws12)(lw), +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te2.pick.of2(run), left, pc, U32.add(pc, 4), fp3, alt, U32.from_nat(sp3), two, acc, 57, e_ins, pa, pb, 0, Cd.Low8(a), xh, lo, hi, Cd.Low8(a), xh, 0, fp3, ok, t3, w, fs, fe, fm], m22}; (t3, (w, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.U(), Imp.Shr(Imp.V(Imp.XL()), 2), Imp.Put(2, Imp.V(Imp.U()), Imp.V(Imp.YL()), Imp.Put(2, Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.YHi()), Imp.End())), 57, 57, [run, left, pc, U32.add(pc, 4), fp3, alt, U32.from_nat(sp3), two, acc, 57, e_ins, pa, pb, 0, Cd.Low8(a), xh, lo, hi, Cd.Low8(a), xh, 0, fp3, ok, u, w, fs, fe, fm], m12, t3, {==}, T.puts(e0 => {e0 == Some{t1} : Run.End()}, 2, Imp.V(Imp.U()), Imp.V(Imp.YL()), Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.YHi()), Imp.End(), 57, 57, [run, left, pc, U32.add(pc, 4), fp3, alt, U32.from_nat(sp3), two, acc, 57, e_ins, pa, pb, 0, Cd.Low8(a), xh, lo, hi, Cd.Low8(a), xh, 0, fp3, ok, t3, w, fs, fe, fm], m12, t3, lo, hi, m22, {==}, {==}, c => {==}, c => {==}, hp_ch, {==}))))), ({==}, {==})))))))); \{}} : @hif2: K.P2(Sp.Inv(n, top, two, t5, vs, cs, bank, m22), FlatZero(m22, length.of2(fws2, a, w))) -> Sigma<&2, &1, Mm.Buffers, m3 => P2T(Bl.Same3(m12, m3), P2T(SameFlat(m12, m3), P2T(Inv5(n, top, two, t5, vs, cs, bank, m3), P2T(FlatZero(m3, length.of2(fws2, a, w)), Turns.of2(two, pc, cs, top, bank, acc, m12, m3)))))>}(inv.put.flat_sets(n, top, two, ws, gs, pg, cap, ok, vs, cs, bank, m12, m22, a, w, lo, hi, hpg, hp, mem.has.le(a, Te.pages.get(ws), hhas), hfws, hr, fz1, hi12))); \{}} : @can2: W.Can.two(m12, 2, St.At(a), lo, hi) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m12, m23), P2T(SameFlat(m12, m23), P2T(Inv5(n, top, two, t4, vs, cs, bank, m23), P2T(FlatZero(m23, t2), Turns.of2(two, pc, cs, top, bank, acc, m12, m23)))))>}(Rf.buf.can(m12, 2, q, a, lo, hi, hsz, fq, hle_q))); \{}}; \{}}; \{}}; \{}}; \{}} : @harr02: St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m12) -> Sigma<&2, &1, Mm.Buffers, m25 => P2T(Bl.Same3(m12, m25), P2T(SameFlat(m12, m25), P2T(Inv5(n, top, two, t4, vs, cs, bank, m25), P2T(FlatZero(m25, t2), Turns.of2(two, pc, cs, top, bank, acc, m12, m25)))))>}(harr)); \{}} : @hi52: Inv5(n, top, two, t7, vs, cs, bank, m12) -> Sigma<&2, &1, Mm.Buffers, m26 => P2T(Bl.Same3(m12, m26), P2T(SameFlat(m12, m26), P2T(Inv5(n, top, two, t4, vs, cs, bank, m26), P2T(FlatZero(m26, t2), Turns.of2(two, pc, cs, top, bank, acc, m12, m26)))))>}((hi1, r5_1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs_h, xs, qs, most) -> Sigma<&2, &2, Nat, k3 => Sigma<&2, &2, Mm.Buffers, m29 => K.P2(L.Le(k3, 2n), K.P2(Bl.Same3(m, m29), K.P2(SameFlat(m, m29), K.P2(Inv5(n, top, two, t4, vs, cs, bank, m29), K.P2(FlatZero(m29, t2), at.Steps(k3, c, most, m29, pc, cs, top, bank, two, acc, gs_h, xs, qs))))))>>}(Hs.wake5(c, m, pc, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs_h, xs, qs, most, inv.calm(n, top, two, t7, vs, cs, bank, m, hi0), r5, nz, hat))

# 5. Cell allocation: Cell.put (Ma.Op.cell, Ma.Op.cell_two, Q0 pair, Fields.put, Ma.Op.new) -> Nt.State.cell
# ----------------------------------------------------------------------------------------------------------

# 5a. Bit-4 (Data flag) and Ptr.high arithmetic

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
      -t6 = Bool.and(b4, True{})
      -t5 = Bool.and(f3, False{})
      -t4 = Bool.and(f2, False{})
      -t3 = Bool.and(f1, False{})
      -t2 = Bool.and(f0, False{})
      -t1 = Word.zero(27n)
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.and(U32.or(_, fl), 16) == U32.and(fl, 16) : U32}
      +e1 : {Word.and(27n, Word.or(27n, s, r), t1) == t1 : Word(27n)} = Wd.and.zero(27n, Word.or(27n, s, r))
      +e2 : {Word.and(27n, r, t1) == t1 : Word(27n)} = Wd.and.zero(27n, r)
      %Equal.sym(Word(27n), Word.and(27n, Word.or(27n, s, r), t1), t1, e1) :
        {U32{WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, _}}}}}} == U32{WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, Word.and(27n, r, t1)}}}}}} : U32}
      %Equal.sym(Word(27n), Word.and(27n, r, t1), t1, e2) :
        {U32{WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, t1}}}}}} == U32{WCon{t2, WCon{t3, WCon{t4, WCon{t5, WCon{t6, _}}}}}} : U32}
      {==}

def high.and16(+k: U32, fl: U32) -> {U32.and(Wo.High(k, fl), 16) == U32.and(fl, 16) : U32}:
  high.and16.of(k, fl, u32.shl7.low5(k))

def shr29.and16(x: U32) -> {U32.and(U32.shrn(x, 29n), 16) == 0 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      %Equal.sym(Bool, Bool.and(b29, False{}), False{}, K.and.f(b29)) :
        {U32{WCon{_, WCon{Bool.and(b30, False{}), WCon{Bool.and(b31, False{}), Word.zero(29n)}}}} == 0 : U32}
      %Equal.sym(Bool, Bool.and(b30, False{}), False{}, K.and.f(b30)) :
        {U32{WCon{False{}, WCon{_, WCon{Bool.and(b31, False{}), Word.zero(29n)}}}} == 0 : U32}
      %Equal.sym(Bool, Bool.and(b31, False{}), False{}, K.and.f(b31)) :
        {U32{WCon{False{}, WCon{False{}, WCon{_, Word.zero(29n)}}}} == 0 : U32}
      {==}

def ptr.flags.and16(d: Bool, u: Bool, m: Nat, hm: K.Yes(Nat.is_lt(m, 16n))) ->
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
      %ptr.flags.and16(d, u, m, hm) : {U32.and(Wo.High(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), Cd.Ptr.flags(d, u, m)), 16) == _ : U32}
      high.and16(Maybe.default(&2, U32, Nm.Trie.get(U32, k, ls), 0), Cd.Ptr.flags(d, u, m))
    case Re.Nums{_, _} Nt.Cell.pair{+q} _:
      %ptr.flags.and16(d, u, 2n, {==}) : {U32.and(Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)), 16) == _ : U32}
      high.and16(Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n))
    case Re.Nums{_, _} Nt.Cell.con{} _:
      %ptr.flags.and16(d, u, 2n, {==}) : {U32.and(Wo.High(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n)), 16) == _ : U32}
      high.and16(Wo.Kind.con(), Cd.Ptr.flags(d, u, 2n))
    case Re.Nums{_, _} Nt.Cell.fun{} _:
      %ptr.flags.and16(d, u, 0n, {==}) : {U32.and(Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n)), 16) == _ : U32}
      high.and16(Wo.Kind.fun(), Cd.Ptr.flags(d, u, 0n))
    case Re.Nums{_, _} Nt.Cell.exp{} _:
      %ptr.flags.and16(d, u, 0n, {==}) : {U32.and(Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n)), 16) == _ : U32}
      high.and16(Wo.Kind.exp(), Cd.Ptr.flags(d, u, 0n))
    case Re.Nums{_, _} Nt.Cell.frame{} _:
      %ptr.flags.and16(d, u, 0n, {==}) : {U32.and(Wo.High(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n)), 16) == _ : U32}
      high.and16(Wo.Kind.frame(), Cd.Ptr.flags(d, u, 0n))

def wd.flagged.bit4(w: Nt.Wd, n: Re.Nums, +lo: U32, +hi: U32,
  hf: K.Yes(Nt.Wd.is_flagged(w)), hr: Re.Is(n, w, lo, hi)) ->
  {U32.and(hi, 16) == Bool.pick(U32, Nt.Wd.is_data(w), 16, 0) : U32}:
  match w n hf hr:
    case Nt.Wd.ptr{+t, +d, _, +u} Re.Nums{+ps, +ls} _ Tuple{Tuple{_, hh}, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Re.Number(n, Cd.Ptr.high(t, d, u)), ehi) : {U32.and(_, 16) == Bool.pick(U32, d, 16, 0) : U32}
      ptr.high.and16(n, t, d, u, hh)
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
      high.and16(Te.or.of5(m), 0)
    case Nt.Wd.fwd{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Wo.High(Wo.Kind.fwd(), 0), ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.adr{+a} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, Te.shrn.of2(a), ehi) : {U32.and(_, 16) == 0 : U32}
      shr29.and16(U32.from_nat(a))
    case Nt.Wd.num{_} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      %Equal.sym(U32, hi, 0, ehi) : {U32.and(_, 16) == 0 : U32}
      {==}
    case Nt.Wd.arr{_, +s, +k, +u} Re.Nums{_, _} _ Tuple{_, Tuple{_, ehi}}:
      -t1 = Wo.High(Te.or.of6(s, k), Bool.pick(U32, u, 80, 16))
      %Equal.sym(U32, hi, t1, ehi) : {U32.and(_, 16) == 16 : U32}
      %By.bool(u, u2 => {U32.and(Bool.pick(U32, u2, 80, 16), 16) == 16 : U32}, {==}, {==}) : {U32.and(t1, 16) == _ : U32}
      high.and16(Te.or.of6(s, k), Bool.pick(U32, u, 80, 16))
    case Nt.Wd.flat{_, _} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)
    case Nt.Wd.slot{_, _} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)
    case Nt.Wd.raw{_} _ hf0 _:
      K.ff({U32.and(hi, 16) == 0 : U32}, hf0)

def add16.bit4.false(b0: Bool, b1: Bool, b2: Bool, b3: Bool, +r: Word(27n)) ->
  {U32.add(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{False{}, r}}}}}}, 16) ==
   U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{True{}, r}}}}}} : U32}:
  match b0 b1 b2 b3:
    case False{} False{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b0, WCon{b0, WCon{True{}, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} False{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b0, WCon{b3, WCon{b3, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} False{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b2, WCon{b0, WCon{b2, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} False{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b2, WCon{b2, WCon{b2, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} True{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b0, WCon{b0, WCon{b1, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} True{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b0, WCon{b1, WCon{b1, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} True{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b1, WCon{b0, WCon{b1, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case False{} True{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b1, WCon{b1, WCon{b1, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} False{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b1, WCon{b1, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} False{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b1, WCon{b0, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} False{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b0, WCon{b1, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} False{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b1, WCon{b0, WCon{b0, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} True{} False{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b2, WCon{b2, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} True{} False{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b2, WCon{b0, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} True{} True{} False{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b0, WCon{b3, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))
    case True{} True{} True{} True{}:
      Equal.cong(Word(27n), U32, z => U32{WCon{b0, WCon{b0, WCon{b0, WCon{b0, WCon{b0, z}}}}}}, add.of2(r), r, Wd.adc.zero(27n, r))

def high.add16.flags.of(+k: U32, m: Nat, hm: K.Yes(Nat.is_lt(m, 16n)),
  h: Sigma<&2, &2, Word(27n), s => {U32.shln(k, 7n) == U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}} : U32}>) ->
  {U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, m)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, m)) : U32}:
  match m hm h:
    case 0n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 0n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 0n)) : U32}
      add16.bit4.false(False{}, False{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 0n)))))
    case 1n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 1n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 1n)) : U32}
      add16.bit4.false(True{}, False{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 1n)))))
    case 2n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 2n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 2n)) : U32}
      add16.bit4.false(False{}, True{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 2n)))))
    case 3n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 3n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 3n)) : U32}
      add16.bit4.false(True{}, True{}, False{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 3n)))))
    case 4n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 4n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 4n)) : U32}
      add16.bit4.false(False{}, False{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 4n)))))
    case 5n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 5n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 5n)) : U32}
      add16.bit4.false(True{}, False{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 5n)))))
    case 6n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 6n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 6n)) : U32}
      add16.bit4.false(False{}, True{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 6n)))))
    case 7n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 7n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 7n)) : U32}
      add16.bit4.false(True{}, True{}, True{}, False{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 7n)))))
    case 8n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 8n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 8n)) : U32}
      add16.bit4.false(False{}, False{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 8n)))))
    case 9n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 9n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 9n)) : U32}
      add16.bit4.false(True{}, False{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 9n)))))
    case 10n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 10n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 10n)) : U32}
      add16.bit4.false(False{}, True{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 10n)))))
    case 11n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 11n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 11n)) : U32}
      add16.bit4.false(True{}, True{}, False{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 11n)))))
    case 12n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 12n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 12n)) : U32}
      add16.bit4.false(False{}, False{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 12n)))))
    case 13n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 13n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 13n)) : U32}
      add16.bit4.false(True{}, False{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 13n)))))
    case 14n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 14n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 14n)) : U32}
      add16.bit4.false(False{}, True{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 14n)))))
    case 15n _ Tuple{+s, es}:
      %Equal.sym(U32, U32.shln(k, 7n), U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, s}}}}}}, es) :
        {U32.add(U32.or(_, Cd.Ptr.flags(False{}, True{}, 15n)), 16) == U32.or(_, Cd.Ptr.flags(True{}, True{}, 15n)) : U32}
      add16.bit4.false(True{}, True{}, True{}, True{}, Word.or(27n, s, Sd.Word.high(5n, 27n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, 15n)))))
    case 16n+p hf _:
      K.ff({U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, 16n+p)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, 16n+p)) : U32}, lt.zero.false(p, hf))

def high.add16.flags(+k: U32, m: Nat, hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {U32.add(Wo.High(k, Cd.Ptr.flags(False{}, True{}, m)), 16) == Wo.High(k, Cd.Ptr.flags(True{}, True{}, m)) : U32}:
  high.add16.flags.of(k, m, hm, u32.shl7.low5(k))

def ptr.high.add.true(n: Re.Nums, t: Nt.Cell, hh: Re.Held(n, t)) ->
  {U32.add(Re.Number(n, Te.high.of2(t)), 16) == Re.Number(n, Cd.Ptr.high(t, True{}, True{})) : U32}:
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

def acc.and.step(+acc: U32, +hi: U32, +ok: Bool, +d: Bool,
  +ha: {U32.and(acc, 16) == Bool.pick(U32, ok, 16, 0) : U32},
  +hb: {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}) ->
  {U32.and(U32.and(acc, hi), 16) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}:
  -t3 = Bool.pick(U32, Bool.and(ok, d), 16, 0)
  -t2 = U32.and(U32.and(acc, 16), U32.and(hi, 16))
  -t1 = U32.and(U32.and(acc, hi), 16)
  +e1 : {t1 == t2 : U32} =
    %Equal.sym(U32, t2, U32.and(acc, U32.and(16, U32.and(hi, 16))), Lo1.u32.and.assoc(acc, 16, U32.and(hi, 16))) : {t1 == _ : U32}
    %Equal.trans(U32, U32.and(hi, U32.and(16, 16)), U32.and(U32.and(hi, 16), 16), U32.and(16, U32.and(hi, 16)),
              Equal.sym(U32, U32.and(U32.and(hi, 16), 16), U32.and(hi, U32.and(16, 16)), Lo1.u32.and.assoc(hi, 16, 16)),
              {\{U32: a => \{U32: b => (%Lo1.and.comm(32n, a, b) : {U32{Word.and(32n, a, b)} == U32{_} : U32}; {==}); \{}}; \{}} : @x2: U32 -> @y2: U32 -> {U32.and(x2, y2) == U32.and(y2, x2) : U32}}(U32.and(hi, 16), 16)) : {t1 == U32.and(acc, _) : U32}
    %Lo1.u32.and.assoc(acc, hi, U32.and(16, 16)) : {t1 == _ : U32}
    {==}
  %Equal.sym(U32, t1, t2, e1) : {_ == t3 : U32}
  %Equal.sym(U32, U32.and(acc, 16), Bool.pick(U32, ok, 16, 0), ha) : {U32.and(_, U32.and(hi, 16)) == t3 : U32}
  %Equal.sym(U32, U32.and(hi, 16), Bool.pick(U32, d, 16, 0), hb) : {U32.and(Bool.pick(U32, ok, 16, 0), _) == t3 : U32}
  {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @ok2: Bool -> @d2: Bool -> {U32.and(Bool.pick(U32, ok2, 16, 0), Bool.pick(U32, d2, 16, 0)) == Bool.pick(U32, Bool.and(ok2, d2), 16, 0) : U32}}(ok, d)

# 5c. Single-word write to buffer 0 word 16 (Reg.hp low half) for Ma.Op.new

def low8.u(+a: Nat) -> {Cd.Low8(a) == Gr.U(Q.times2(3n, a)) : U32}:
  %N.u32.from(Q.times2(3n, a)) : {Cd.Low8(a) == _ : U32}
  Q.u32.shl(3n, a)

def words.write.ctl16.above(ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +v: U32, +m2: Mm.Buffers, +n: Re.Nums, +i: Nat,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hf: K.Yes(N.fits(31n, Te.add.of2(ws, i))),
  +hgt: Li.Le(9n, i), h: St.Words(ws, n, m, 0, i)) -> St.Words(ws, n, m2, 0, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Tuple{+lo, Tuple{+hi, Tuple{hr, Tuple{rlo, rhi}}}}, more}:
      +hfi = N.fits.le(31n, i, 1n+Te.add.of2(rest, i),
        Li.le([i, List.length(&2, Nt.Wd, rest)], [], Li.V{0n}, Li.p.C6(), {==}), hf)
      +hne = Equal.trans(Bool, Nat.is_eq(i, 8n), Nat.is_eq(8n, i), False{}, Q.neq.sym(i, 8n), K.lt.ne(8n, i, K.le.lt(8n, i, hgt)))
      +hf2 = {(%Equal.sym(Nat, Te.add.of3(rest, i), 1n+Te.add.of2(rest, i), K.add.succ(List.length(&2, Nt.Wd, rest), i)) : K.Yes(N.fits(31n, _)); hf) : K.Yes(N.fits(31n, Te.add.of3(rest, i)))}
      ((lo, (hi, (hr,
         (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(i)), Me.Read(m, 0, St.At(i)), Some{lo},
            W.other(m, 0, 16, v, m2, 0, St.At(i), w, St.apart.at.ll(0, 8n, i, {==}, hfi, hne)), rlo),
          (%rhi : {St.Read.At(m2, i) == _ : Maybe<&2, U32>}; W.other(m, 0, 16, v, m2, 0, U32.add(St.At(i), 1), w, St.apart.at.lh(0, 8n, i, {==}, hfi))))))),
       words.write.ctl16.above(rest, m, v, m2, n, 1n+i, w, hf2,
         Li.le([i], [Li.F{Li.C{9n}, Li.V{0n}}], Li.C{9n}, Li.P{Li.C{1n}, Li.V{0n}}, (hgt, {==})), more))

def counts.write.ctl16(+m: Mm.Buffers, +v: U32, +m2: Mm.Buffers, +b: U32, +j: Nat, +pg: Nat,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hj: K.Yes(N.fits(31n, 1n+j)), +hgt: Li.Le(9n, j), h: St.Counts(m, b, j, pg)) ->
  St.Counts(m2, b, j, pg):
  (+q, (le, (lt, (sz, ((rp0, rp1), (rq0, rq1)))))) = h
  +hj0 = N.fits.le(31n, j, 1n+j, Li.le([j], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), hj)
  +ne0 = Equal.trans(Bool, Nat.is_eq(j, 8n), Nat.is_eq(8n, j), False{}, Q.neq.sym(j, 8n), K.lt.ne(8n, j, K.le.lt(8n, j, hgt)))
  +ne1 = Equal.trans(Bool, Nat.is_eq(1n+j, 8n), Nat.is_eq(8n, 1n+j), False{}, Q.neq.sym(1n+j, 8n),
    K.lt.ne(8n, 1n+j, K.le.lt(8n, 1n+j, Li.le([j], [Li.F{Li.C{9n}, Li.V{0n}}], Li.C{9n}, Li.P{Li.C{1n}, Li.V{0n}}, (hgt, {==})))))
  (q, (le, (lt, (Equal.trans(Maybe<&2, U32>, W.Size(m2, b), W.Size(m, b), Some{Te.mul.of2(q)}, W.size(m, 0, 16, v, m2, b, w), sz),
    ((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(j)), Me.Read(m, 0, St.At(j)), Some{U32.from_nat(pg)}, W.other(m, 0, 16, v, m2, 0, St.At(j), w, St.apart.at.ll(0, 8n, j, {==}, hj0, ne0)), rp0),
      (%rp1 : {St.Read.At(m2, j) == _ : Maybe<&2, U32>}; W.other(m, 0, 16, v, m2, 0, U32.add(St.At(j), 1), w, St.apart.at.lh(0, 8n, j, {==}, hj0)))),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(1n+j)), Me.Read(m, 0, St.At(1n+j)), Some{U32.from_nat(q)}, W.other(m, 0, 16, v, m2, 0, St.At(1n+j), w, St.apart.at.ll(0, 8n, 1n+j, {==}, hj, ne1)), rq0),
      (%rq1 : {Me.Read(m2, 0, U32.add(St.At(1n+j), 1)) == _ : Maybe<&2, U32>}; W.other(m, 0, 16, v, m2, 0, U32.add(St.At(1n+j), 1), w, St.apart.at.lh(0, 8n, 1n+j, {==}, hj)))))))))

def calls.write.ctl16(cs: List<&2, Fr.Saved>, +n: Re.Nums, +top: Nat, +m: Mm.Buffers, +v: U32, +m2: Mm.Buffers,
  +w: {Me.Write(m, 0, 16, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hr: Fr.Room(m, top),
  +hsp: Li.Le(List.length(&2, Fr.Saved, cs), 16n), h: Fr.Calls(cs, n, top, m)) -> Fr.Calls(cs, n, top, m2):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{Fr.Saved{+pc, +bank, +ws}, +rest} Tuple{Tuple{+hwle, Tuple{Tuple{hh0, hh1}, hw}}, more}:
      +d = Fr.length.of2(rest)
      +t1 = St.At(Nat.add(32n, d))
      +hd32 = Li.le([d, Nat.mul(16n, Nat.double(top))], [Li.f.V()], Li.P{Li.C{1n}, Li.P{Li.C{32n}, Li.V{0n}}}, Li.P{Li.C{64n}, Li.V{1n}}, (hsp, {==}))
      +hd = Fr.room.fits(m, top, Nat.add(32n, d), hr, hd32)
      +hne = Equal.trans(Bool, Nat.is_eq(Nat.add(32n, d), 8n), Nat.is_eq(8n, Nat.add(32n, d)), False{}, Q.neq.sym(Nat.add(32n, d), 8n),
        K.lt.ne(8n, Nat.add(32n, d), K.le.lt(8n, Nat.add(32n, d), Li.le([d], [], Li.C{9n}, Li.P{Li.C{32n}, Li.V{0n}}, {==}))))
      +hfp9 = Li.le([Fr.Fp(d, top, bank)], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{9n}, Li.V{0n}, (Fr.fp.ge64(d, top, bank), {==}))
      +hend = Li.le([List.length(&2, Nt.Wd, ws), top, Fr.Fp(d, top, bank), Te.mul.of3(d, top), Nat.mul(16n, Nat.double(top))], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P5(), Li.F{Li.V{3n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.C{64n}, Li.V{4n}}, (hwle, (Fr.fp.end(d, top, bank), (Li.mul.of2(d, top, hsp), {==}))))
      +hff = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, ws), Fr.Fp(d, top, bank)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))
      ((hwle,
        ((Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, t1), Me.Read(m, 0, t1), Some{pc},
            W.other(m, 0, 16, v, m2, 0, t1, w, St.apart.at.ll(0, 8n, Nat.add(32n, d), {==}, hd, hne)), hh0),
          (%hh1 : {Me.Read(m2, 0, U32.add(t1, 1)) == _ : Maybe<&2, U32>}; W.other(m, 0, 16, v, m2, 0, U32.add(t1, 1), w, St.apart.at.lh(0, 8n, Nat.add(32n, d), {==}, hd)))),
         words.write.ctl16.above(ws, m, v, m2, n, Fr.Fp(d, top, bank), w, hff, hfp9, hw))),
       calls.write.ctl16(rest, n, top, m, v, m2, w, hr,
         Li.le([d], [Li.f.V()], Li.V{0n}, Li.C{16n}, (hsp, {==})), more))

def adr.is.zero.hi.of(n: Re.Nums, +a: Nat,
  efit: K.Yes(Nt.Nat.fits(a)), eshr: {Te.shrn.of2(a) == 0 : U32}) ->
  Re.Is(n, Nt.Wd.adr{a}, Cd.Low8(a), 0):
  match n:
    case Re.Nums{_, _}:
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.adr{a}), Nt.Nat.fits(a), True{}, efit), Unit{}),
       ({==}, Equal.sym(U32, Te.shrn.of2(a), 0, eshr)))

def adr.hi.zero(n: Re.Nums, +h: Nat, +lo0: U32, +hi0: U32, +hf8_1: Q.Yes.fits(h),
  rh0: Re.Is(n, Nt.Wd.adr{h}, lo0, hi0)) -> {hi0 == 0 : U32}:
  match n rh0:
    case Re.Nums{_, _} Tuple{_, Tuple{_, ehi}}:
      %K.p2.fst({U32.shrn(Su.U(h), 29n) == 0 : U32}, {U32.shln(Su.U(h), 3n) == Su.U(Q.times2(3n, h)) : U32}, Ei.small(h, hf8_1)) : {hi0 == _ : U32}
      ehi

def inv.write.hp(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, +m2: Mm.Buffers, +h2: Nat,
  +hw: {Me.Write(m, 0, 16, Cd.Low8(h2)) == Some{m2} : Maybe<&2, Mm.Buffers>},
  +hf8_1: Q.Yes.fits(h),
  +hf8_2: Q.Yes.fits(h2),
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  hinv: Sp.Inv(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, Te.State.adr(ws, h2, gs_rest, pg, cap, ok), vs, cs, bank, m2):
  ((bg, (r0, (r1, r4))), (+hroom, (((((+lo0, (+hi0, (rh0, (_, rhi0)))), hgs_r)), (hmem, (hcnt, harr))), (hvs_w, hcalls)))) = hinv
  +t1 = W.size(m, 0, 16, Cd.Low8(h2), m2, 0, hw)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +hcalm2 : Aw.Calm(m2, two) =
    (Lo.big.move(m, m2, bg, t1),
     (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 0), Me.Read(m, 0, 0), Some{0}, W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 0, hw, {==}), r0),
      (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 1), Me.Read(m, 0, 1), Some{0}, W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 1, hw, {==}), r1),
       (%r4 : {Me.Read(m2, 3, 4) == _ : Maybe<&2, U32>}; W.other(m, 0, 16, Cd.Low8(h2), m2, 3, 4, hw, {==})))))
  +hroom2 = Fr.room.move(m, m2, top, t1, hroom)
  +ehi0 = adr.hi.zero(n, h, lo0, hi0, hf8_1, rh0)
  +rhi2 : {Me.Read(m2, 0, 17) == Some{0} : Maybe<&2, U32>} =
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 17), Me.Read(m, 0, 17), Some{0},
      W.other(m, 0, 16, Cd.Low8(h2), m2, 0, 17, hw, {==}),
      (%ehi0 : {Me.Read(m, 0, 17) == Some{_} : Maybe<&2, U32>}; rhi0))
  +hf_gsr = N.fits.le(31n, Nat.add(Te.length.of2(gs_rest), 9n), 16n,
    Li.le([Te.length.of2(gs_rest)], [Li.f.P13()], Li.P{Li.V{0n}, Li.C{9n}}, Li.C{16n}, (hgs, {==})), {==})
  +hgs2 : St.Words(Con{Nt.Wd.adr{h2}, gs_rest}, n, m2, 0, 8n) =
    ((Cd.Low8(h2), (0, ((+fa : K.Yes(N.fits(32n, h2)) = Ei.small.fits(h2, hf8_2); +efit : K.Yes(Nt.Nat.fits(h2)) = Equal.trans(Bool, Nt.Nat.fits(h2), N.fits(32n, h2), True{}, Zlimits.fits.eq(h2), fa); +eshr : {Te.shrn.of2(h2) == 0 : U32} = K.p2.fst({U32.shrn(Su.U(h2), 29n) == 0 : U32}, {U32.shln(Su.U(h2), 3n) == Su.U(Q.times2(3n, h2)) : U32}, Ei.small(h2, hf8_2)); adr.is.zero.hi.of(n, h2, efit, eshr)), (W.there(m, 0, 16, Cd.Low8(h2), m2, hw), rhi2)))),
     words.write.ctl16.above(gs_rest, m, Cd.Low8(h2), m2, n, 9n, hw, hf_gsr, K.le.refl(9n), hgs_r))
  +harr2 : St.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, m2) =
    St.arrays.map(Nt.Mem.get(ws, Nt.Flat.at()), n, m, m2, harr,
      fws => fa => words.write.buf(fws, m, 0, 16, Cd.Low8(h2), m2, n, 2, 0n, hw, {==}, fa),
      fpg => fc => counts.write.ctl16(m, Cd.Low8(h2), m2, 2, 18n, fpg, hw, {==}, {==}, fc))
  +hend = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Te.mul.of3(sp, top), Nat.mul(16n, Nat.double(top))], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P5(), Li.F{Li.V{3n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.C{64n}, Li.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Li.mul.of2(sp, top, hsp), {==}))))
  +hfp_fit = Fr.le.end(vs, fp, top, hend, m, hroom)
  +hfp9 = Li.le([fp], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{9n}, Li.V{0n}, (Fr.fp.ge64(sp, top, bank), {==}))
  +hsp16 = Li.le([sp], [Li.f.V()], Li.V{0n}, Li.C{16n}, (hsp, {==}))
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
      Li.le([b], [], Li.C{1n}, Li.P{Li.C{1n}, Li.V{0n}}, {==})
    case Nil{} _ 0n _ h0:
      h0
    case Nil{} 1n+p 1n+b _ h0:
      wds.set.len.le(ws, p, w, b, Li.le([b], [], Li.C{0n}, Li.V{0n}, {==}), h0)
    case Con{_, _} 0n 1n+b h0 _:
      h0
    case Con{_, _} _ 0n h0 _:
      h0
    case Con{_, rest} 1n+p 1n+b h0 h1:
      wds.set.len.le(rest, p, w, b, h0, h1)
def wds.set.fits31(+ws: List<&2, Nt.Wd>, +k: Nat, +w: Nt.Wd, +q: Nat,
  +fq: K.Yes(N.fits(16n, q)), +hk: Li.Le(1n+k, Q.times2(13n, q)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws)))) ->
  K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)))):
  +f31q = {Dou.more.times2(q, fq) : K.Yes(N.fits(31n, Q.times2(13n, q)))}
  {\{True: ht => (+hle_ws = Li.le([List.length(&2, Nt.Wd, ws), Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (K.lt.le(List.length(&2, Nt.Wd, ws), Q.times2(13n, q), ht), {==})); N.fits.le(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)), Q.times2(13n, q), wds.set.len.le(ws, k, w, Q.times2(13n, q), hle_ws, hk), f31q)); \{False: hf => (+hq_ws = Sprog_o.nat.not.lt.le(List.length(&2, Nt.Wd, ws), Q.times2(13n, q), hf); N.fits.le(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w)), List.length(&2, Nt.Wd, ws), wds.set.len.le(ws, k, w, List.length(&2, Nt.Wd, ws), K.le.refl(List.length(&2, Nt.Wd, ws)), K.le.trans(1n+k, Q.times2(13n, q), List.length(&2, Nt.Wd, ws), hk, hq_ws)), hws)); \{}}} : @lt2: Bool -> @elt2: {Nat.is_lt(List.length(&2, Nt.Wd, ws), Q.times2(13n, q)) == lt2 : Bool} -> K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, k, w))))}(Nat.is_lt(List.length(&2, Nt.Wd, ws), Q.times2(13n, q)), {==})

def hp.read(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  hi: Sp.Inv(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m)) ->
  F.At(m, 0, 16, Cd.Low8(h)):
  (_, (_, ((((+lo, (+hi0, (hr, (rlo, _)))), _), _), _))) = hi
  {\{Re.Nums: _ => _ => \{Tuple: _ => \{Tuple: elo => _ => (%elo : F.At(m, 0, 16, _); rlo); \{}}; \{}}; \{}} : @n2: Re.Nums -> @hr2: Re.Is(n2, Nt.Wd.adr{h}, lo, hi0) -> F.At(m, 0, 16, Cd.Low8(h))}(n, hr)

def wds.set.comm.succ(ws: List<&2, Nt.Wd>, h: Nat, +wx: Nt.Wd, +wy: Nt.Wd) ->
  {Nt.Wds.set(Nt.Wds.set(ws, 1n+h, wy), h, wx) == Nt.Wds.set(Nt.Wds.set(ws, h, wx), 1n+h, wy) : List<&2, Nt.Wd>}:
  match ws h:
    case _ 0n:
      {==}
    case Nil{} 1n+p:
      %wds.set.comm.succ(ws, p, wx, wy) : {Con{Nt.Wd.raw{ws}, Nt.Wds.set(Nt.Wds.set(ws, 1n+p, wy), p, wx)} == Con{Nt.Wd.raw{ws}, _} : List<&2, Nt.Wd>}
      {==}
    case Con{z, rest} 1n+p:
      %wds.set.comm.succ(rest, p, wx, wy) : {Con{z, Nt.Wds.set(Nt.Wds.set(rest, 1n+p, wy), p, wx)} == Con{z, _} : List<&2, Nt.Wd>}
      {==}

def ge2.ne1(+k: Nat, hge: Li.Le(2n, k)) -> K.No(Nat.is_eq(k, 1n)):
  %K.lt.ne(1n, k, K.le.lt(1n, k, hge)) : {Nat.is_eq(k, 1n) == _ : Bool}
  Q.neq.sym(k, 1n)

# 5e. Single-instruction lemmas: Ma.Op.cell (59), Ma.Op.cell_two (60), Ma.Op.new (49)

def wds.set.fits31.inv(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers, +ws0: List<&2, Nt.Wd>, +k: Nat, +w: Nt.Wd,
  +hb: Li.Le(1n+k, Q.times2(13n, pg)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws0))),
  hi5: Inv5(n, top, two, Nt.State{ws, gs, pg, cap, ok}, vs, cs, bank, m)) ->
  K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws0, k, w)))):
  ((_, (_, ((_, (_, ((+q, (hle_pq, (hlt_q, _))), _))), _))), _) = hi5
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(1n+k, Q.times2(13n, q)) =
    K.le.trans(1n+k, Q.times2(13n, pg), Q.times2(13n, q), hb,
      (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _);
       Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq)))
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

def P2T.Same3(-m1: Mm.Buffers, -m33: Mm.Buffers, -n: Re.Nums, -top: Nat, -two: U32, -ws: List<&2, Nt.Wd>, -i: Nat, -h: Nat, -w1: Nt.Wd, -w2: Nt.Wd, -gs_rest: List<&2, Nt.Wd>, -pg: Nat, -cap: Nat, -ok: List<&2, Bool>, -vs: List<&2, Nt.Wd>, -cs: List<&2, Fr.Saved>, -bank: Bool, -pc: U32, -acc: U32, -h1: U32, -h2w: U32) -> Type:
  P2T(Bl.Same3(m1, m33), P2T(SameMem(m1, m33), P2T(SameAbove6(m1, m33), P2T(Inv5(n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m33), S.Turns(two, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), acc, m1, False{}, U32.add(pc, 4), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), U32.and(acc, U32.and(h1, h2w)), m33)))))


def same_above6.refl(+m: Mm.Buffers) -> SameAbove6(m, m):
  (Nil{}, {==})

def same_above6.app(ss1: List<&2, StepA6>, +ss2: List<&2, StepA6>, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameAbove6.go(ss1, m, m1), h2: SameAbove6.go(ss2, m1, m2)) -> SameAbove6.go(List.append(&2, StepA6, ss1, ss2), m, m2):
  match ss1 h1:
    case Nil{} e:
      %Equal.sym(Mm.Buffers, m, m1, e) : SameAbove6.go(ss2, _, m2)
      h2
    case Con{StepA6.low{_, +ma}, rest} Tuple{l, more}:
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
  +hf: K.Yes(N.fits(31n, k)), +hge: Li.Le(6n, k),
  h: SameAbove6.go(ss, m, m2)) ->
  K.P2({Me.Read(m2, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>},
       {St.Read.At(m2, k) == St.Read.At(m, k) : Maybe<&2, U32>}):
  match ss h:
    case Nil{} e:
      %e : K.P2({Me.Read(_, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>}, {Me.Read(_, 0, U32.add(St.At(k), 1)) == St.Read.At(m, k) : Maybe<&2, U32>})
      ({==}, {==})
    case Con{StepA6.low{+ws, +m1}, rest} Tuple{+l, more}:
      -t2 = Me.Read(m1, 0, St.At(k))
      -t1 = Me.Read(m2, 0, St.At(k))
      +pr = same_above6.read.go(rest, m1, m2, k, hf, hge, more)
      (Equal.trans(Maybe<&2, U32>, t1, t2, Me.Read(m, 0, St.At(k)),
         K.p2.fst({t1 == t2 : Maybe<&2, U32>}, {St.Read.At(m2, k) == St.Read.At(m1, k) : Maybe<&2, U32>}, pr),
         Lo.other(ws, m, m1, 0, St.At(k), l, St.at.far.lo(k, hf, hge))),
       (%Lo.other(ws, m, m1, 0, U32.add(St.At(k), 1), l, St.at.far.hi(k, hf, hge)) : {St.Read.At(m2, k) == _ : Maybe<&2, U32>}; K.p2.snd({t1 == t2 : Maybe<&2, U32>}, {St.Read.At(m2, k) == St.Read.At(m1, k) : Maybe<&2, U32>}, pr)))
    case Con{StepA6.buf0{+m1}, rest} Tuple{+e, more}:
      -t4 = Me.Read(m1, 0, St.At(k))
      -t3 = Me.Read(m2, 0, St.At(k))
      +pr = same_above6.read.go(rest, m1, m2, k, hf, hge, more)
      (Equal.trans(Maybe<&2, U32>, t3, t4, Me.Read(m, 0, St.At(k)),
         K.p2.fst({t3 == t4 : Maybe<&2, U32>}, {St.Read.At(m2, k) == St.Read.At(m1, k) : Maybe<&2, U32>}, pr),
         read.of.buf0(m, m1, St.At(k), e)),
       (%read.of.buf0(m, m1, U32.add(St.At(k), 1), e) : {St.Read.At(m2, k) == _ : Maybe<&2, U32>}; K.p2.snd({t3 == t4 : Maybe<&2, U32>}, {St.Read.At(m2, k) == St.Read.At(m1, k) : Maybe<&2, U32>}, pr)))

def same_above6.read(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat,
  +hf: K.Yes(N.fits(31n, k)), +hge: Li.Le(6n, k),
  h: SameAbove6(m, m2)) ->
  K.P2({Me.Read(m2, 0, St.At(k)) == Me.Read(m, 0, St.At(k)) : Maybe<&2, U32>},
       {St.Read.At(m2, k) == St.Read.At(m, k) : Maybe<&2, U32>}):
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
              Aw.At(Md.Steps(k, c, most), m3, pc2, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc2, gs, xs, qs))))))>>

def wake.turn0(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +s2: Nt.State, +vs2: List<&2, Nt.Wd>,
  +cs: List<&2, Fr.Saved>, +bank: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +pc2: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +htop: Li.Le(1n, top),
  hi5: Inv5(n, top, two, s, vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs),
  body: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> Inv5(n, top, two, s, vs, cs, bank, m1) ->
    Sigma<&2, &1, Mm.Buffers, m2 =>
      P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(SameAbove6(m1, m2), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m2),
        Fr.Turns.of2(two, pc, cs, top, bank, acc, m1, pc2, acc2, m2)))))>) ->
  StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most):
  (+hi, r5) = hi5
  -t1 = StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs, xs, qs, most)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, inv.room(n, top, two, s, vs, cs, bank, m, hi), hsp, htop)
  {\{Tuple: +k => \{Tuple: +m12 => \{Tuple: +ws12 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm1 => \{Tuple: r5_1 => hup => (+s3_1 = Bl.same3.low(ws12, m, m12, lw); +sm_1 = same.mem.low(ws12, m, m12, lw); +hi1 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws12, m, m12, lw, hgs, hvs, hsp, calm1, hi); {\{Tuple: +m22 => \{Tuple: s3_2 => \{Tuple: sm_2 => \{Tuple: sa6_2 => \{Tuple: hi2 => turn => (+sp2 = List.length(&2, Fr.Saved, cs); +t2 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), t2, U32.from_nat(sp2), acc, m12, pc2, U32.from_nat(fp2), t2, U32.from_nat(sp2), acc2, m22, b, ts, gs, xs, qs, most, hup, turn); (1n+k, (m22, (hk, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m22, 3), Mm.Buffers.at(m12, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same.mem.trans(m, m12, m22, sm_1, sm_2), (same_above6.trans(m, m12, m22, same_above6.low(ws12, m, m12, lw), sa6_2), (hi2, %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m22, pc2, U32.from_nat(fp2), t2, U32.from_nat(sp2), two, acc2, gs, xs, qs); at2)))))))); \{}}; \{}}; \{}}; \{}}; \{}} : @res2: Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m12, m23), P2T(SameMem(m12, m23), P2T(SameAbove6(m12, m23), P2T(Inv5(n, top, two, s2, vs2, cs, bank, m23), Fr.Turns.of2(two, pc, cs, top, bank, acc, m12, pc2, acc2, m23)))))> -> t1}(body(m12)(ws12)(lw)((hi1, r5_1)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Hs.Woke5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> t1}(Hs.wake5(c, m, pc, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, inv.calm(n, top, two, s, vs, cs, bank, m, hi), r5, nz, hat))

# LAW: Ma.Op.cell writes w to cell slot h + i and updates acc := acc & hi in <= 2 steps
def cell.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w: Nt.Wd, +e_ins: U32, +lo: U32, +hi: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  +h2: Li.Le(2n, h), +hb: Li.Le(1n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  hr: Re.Is(n, w, lo, hi),
  +hi5: Inv5(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 59, e_ins, U32.from_nat(i), lo, hi, yl, yh)) ->
  P2T(K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, Nat.add(i, h), w)))),
      StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most)):
  +t6 = Te.State.adr(ws, h, gs_rest, pg, cap, ok)
  -t5 = Fr.from_nat.of3(cs)
  -t4 = Fr.of2.of2(cs, top, bank)
  -t3 = Fr.of9.of2(cs, top, bank)
  -t2 = U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n))
  +t1: Nt.State = Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}
  (wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, Nat.add(i, h), w, hb, hws, hi5),
   wake.turn0(n, top, two, t6, vs,
     t1, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most,
     hgs, hvs, hsp, htop, hi5, hat, +m1 => ws1 => lw => hi1 =>
       {\{Tuple: +hi12 => r5_1 => {\{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: hsz => _ => (+b = Nat.add(i, h); +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hle_q : Li.Le(1n+b, Q.times2(13n, q)) = K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hb, (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _); Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq))); +hf8 = le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.F{Li.p.C(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{1n}}, Li.V{2n}, (hle_q, {==}))); +eaddr : {t2 == St.At(b) : U32} = (%K.add.comm(h, i) : {t2 == St.At(_) : U32}; Rf.cell.addr(h, i, hf8)); +hne1 = ge2.ne1(b, Li.le([i, h], [Li.F{Li.C{2n}, Li.V{1n}}], Li.C{2n}, Li.P{Li.V{0n}, Li.V{1n}}, (h2, {==}))); {\{Tuple: +m22 => +hp => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.of6.of2(sp, top, bank); +alt = Fr.of4.of2(sp, top, bank); +b2 = Nat.add(i, h); +hp_ch : {T.Puts(m1, 1, t2, lo, hi) == Some{m22} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t2, St.At(b2), eaddr) : {T.Puts(m1, 1, _, lo, hi) == Some{m22} : Maybe<&2, Mm.Buffers>}; hp); (m22, (Bl.same3.put(m1, 1, St.At(b2), lo, hi, m22, hp, {==}), (same.mem.put(m1, 1, St.At(b2), lo, hi, m22, hp, {==}), (same_above6.put.buf1(m1, St.At(b2), lo, hi, m22, hp), ((inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m22, b2, w, lo, hi, hp, hb, hne1, hws, hr, hi12), r5.put.buf(m1, 1, St.At(b2), lo, hi, m22, hp, {==}, r5_1)), D.none(59, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), lo, hi, yl, yh, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, hi), U32.from_nat(i), lo, hi, fp, m22, fins(m1)(ws1)(lw), (+t3 = Imp.And(Imp.V(Imp.Acc()), Imp.V(Imp.XHi())); +t2 = O.add.Left(Cd.Low8(h), U32.from_nat(i)); +run => +left => +pa => +pb => +ok2 => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te2.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, U32.and(acc, hi), 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, t2, w, fs, fe, fm], m22}; (t2, (w, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.U(), Imp.Add(Imp.Shr(Imp2.Exp.at{0, Imp.K(16)}, 2), Imp.Shl(Imp.V(Imp.PD()), 1)), Imp.Put(1, Imp.V(Imp.U()), Imp.V(Imp.XL()), Imp.Put(1, Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.XHi()), Imp.Let(Imp.Acc(), t3, Imp.End()))), 59, 59, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, u, w, fs, fe, fm], m1, t2, Run.bin(Imp2.Bin.add{}, Imp.Shr(Imp2.Exp.at{0, Imp.K(16)}, 2), Imp.Shl(Imp.V(Imp.PD()), 1), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, u, w, fs, fe, fm], m1, O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n), t2, Run.bin(Imp2.Bin.shr{}, Imp2.Exp.at{0, Imp.K(16)}, Imp.K(2), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, u, w, fs, fe, fm], m1, Cd.Low8(h), 2, O.Right(Cd.Low8(h), 2n), Run.at(0, Imp.K(16), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, u, w, fs, fe, fm], m1, 16, Cd.Low8(h), {==}, hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi12)), {==}, {==}), {==}, {==}), T.puts(e0 => {e0 == Some{t1} : Run.End()}, 1, Imp.V(Imp.U()), Imp.V(Imp.XL()), Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.XHi()), Imp.Let(Imp.Acc(), t3, Imp.End()), 59, 59, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, t2, w, fs, fe, fm], m1, t2, lo, hi, m22, {==}, {==}, c => {==}, c => {==}, hp_ch, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.Acc(), t3, Imp.End(), 59, 59, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 59, e_ins, pa, pb, U32.from_nat(i), lo, hi, yl, yh, lo, hi, 0, fp, ok2, t2, w, fs, fe, fm], m22, U32.and(acc, hi), {==}, {==}))))))), ({==}, {==})))))))); \{}} : @can2: W.Can.two(m1, 1, St.At(Nat.add(i, h)), lo, hi) -> Sigma<&2, &1, Mm.Buffers, m23 => P2T(Bl.Same3(m1, m23), P2T(SameMem(m1, m23), P2T(SameAbove6(m1, m23), P2T(Inv5(n, top, two, t1, vs, cs, bank, m23), S.Turns(two, pc, t3, t4, t5, acc, m1, False{}, U32.add(pc, 4), t3, t4, t5, U32.and(acc, hi), m23)))))>}(Rf.buf.can(m1, 1, q, b, lo, hi, hsz, fq, hle_q))); \{}}; \{}}; \{}}; \{}} : @hcnt2: St.Counts(m1, 1, 16n, pg) -> Sigma<&2, &1, Mm.Buffers, m25 => P2T(Bl.Same3(m1, m25), P2T(SameMem(m1, m25), P2T(SameAbove6(m1, m25), P2T(Inv5(n, top, two, t1, vs, cs, bank, m25), S.Turns(two, pc, t3, t4, t5, acc, m1, False{}, U32.add(pc, 4), t3, t4, t5, U32.and(acc, hi), m25)))))>}(inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi12)); \{}} : @hi52: Inv5(n, top, two, t6, vs, cs, bank, m1) -> Sigma<&2, &1, Mm.Buffers, m2 => P2T(Bl.Same3(m1, m2), P2T(SameMem(m1, m2), P2T(SameAbove6(m1, m2), P2T(Inv5(n, top, two, t1, vs, cs, bank, m2), S.Turns(two, pc, t3, t4, t5, acc, m1, False{}, U32.add(pc, 4), t3, t4, t5, U32.and(acc, hi), m2)))))>}(hi1)))

# LAW: Ma.Op.cell_two writes w1 at h + i and w2 at 1 + h + i and updates acc := acc & (h1 & h2w) in <= 2 steps
def cell_two.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +w1: Nt.Wd, +e_ins: U32, +l1: U32, +h1: U32, +w2: Nt.Wd, +l2: U32, +h2w: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hb2: Li.Le(2n+Nat.add(i, h), Q.times2(13n, pg)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  hr1: Re.Is(n, w1, l1, h1), hr2: Re.Is(n, w2, l2, h2w),
  +hi5: Inv5(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 60, e_ins, U32.from_nat(i), l1, h1, l2, h2w)) ->
  P2T(K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2)))),
      StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(Nt.Wds.set(ws, Nat.add(i, h), w1), 1n+Nat.add(i, h), w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), gs_h, xs, qs, most)):
  +t5 = Te.State.adr(ws, h, gs_rest, pg, cap, ok)
  +t2: Li.E = Li.P{Li.C{1n}, Li.V{0n}}
  -t1 = U32.add(O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n))
  -t4 = U32.add(t1, 2)
  +b = Nat.add(i, h)
  +hb1 = Li.le([b, Q.times2(13n, pg)], [Li.f.C()], t2, Li.V{1n}, (hb2, {==}))
  +hws1 = wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, ws, b, w1, hb1, hws, hi5)
  +hws2 = wds.set.fits31.inv(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m, Nt.Wds.set(ws, b, w1), 1n+b, w2, hb2,
    hws1, hi5)
  (hws2,
   wake.turn0(n, top, two, t5, vs,
     Nt.State{Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, pc, acc, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2w)), gs_h, xs, qs, most,
     hgs, hvs, hsp, htop, hi5, hat, +m1 => ws1 => lw => hi1 =>
       {\{Tuple: +hi12 => r5_1 => {\{Tuple: +q => \{Tuple: hle_pq => \{Tuple: hlt_q => \{Tuple: +hsz => _ => (+b4 = Nat.add(i, h); -t3 = U32.add(St.At(b4), 2); +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q)); +hb12 = Li.le([b4, Q.times2(13n, pg)], [Li.f.C()], t2, Li.V{1n}, (hb2, {==})); +hle_q2 : Li.Le(1n+(1n+b4), Q.times2(13n, q)) = K.le.trans(1n+(1n+b4), Q.times2(13n, pg), Q.times2(13n, q), hb2, (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q)); %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _); Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq))); +hle_q1 = Li.le([b4, Q.times2(13n, q)], [Li.f.C()], t2, Li.V{1n}, (hle_q2, {==})); +hf8 = le.q.fits8(h, q, fq, Li.le([i, h, Q.times2(13n, q)], [Li.F{Li.p.C(), Li.V{2n}}], Li.P{Li.C{1n}, Li.V{1n}}, Li.V{2n}, (hle_q1, {==}))); +eaddr : {t1 == St.At(b4) : U32} = (%K.add.comm(h, i) : {t1 == St.At(_) : U32}; Rf.cell.addr(h, i, hf8)); +eaddr2 : {t4 == St.At(1n+b4) : U32} = Equal.trans(U32, t4, t3, St.At(1n+b4), (%eaddr : {t4 == U32.add(_, 2) : U32}; {==}), (%Equal.sym(U32, St.At(1n+b4), Gr.U(Nat.double(1n+b4)), St.at.u(1n+b4)) : {t3 == _ : U32}; %Gr.eq([b4], [], Gr.G.a{Gr.G.n{Li.T{Li.V{0n}}}, Gr.G.n{Li.C{2n}}}, Gr.G.n{Li.T{t2}}, {==}) : {t3 == _ : U32}; %St.at.u(b4) : {t3 == U32.add(_, 2) : U32}; {==})); +hne1 = ge2.ne1(b4, Li.le([i, h], [Li.F{Li.C{2n}, Li.V{1n}}], Li.C{2n}, Li.P{Li.V{0n}, Li.V{1n}}, (hge2, {==}))); +hne2 = ge2.ne1(1n+b4, Li.le([i, h], [Li.F{Li.C{2n}, Li.V{1n}}], Li.C{2n}, Li.p.C(), (hge2, {==}))); {\{Tuple: +m2 => +hp1 => (+b3 = Nat.add(i, h); +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 1), W.Size(m1, 1), Some{Te.mul.of2(q)}, W.puts.size(m1, 1, St.At(b3), l1, h1, m2, 1, hp1), hsz); +hws22 = wds.set.fits31(ws, b3, w1, q, fq, hle_q1, hws); {\{Tuple: +m32 => +hp2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.of6.of2(sp, top, bank); +alt = Fr.of4.of2(sp, top, bank); +b2 = Nat.add(i, h); +hi2 = inv.put.mem.any(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, m2, b2, w1, l1, h1, hp1, hb12, hne1, hws, hr1, hi12); +r5_2 = r5.put.buf(m1, 1, St.At(b2), l1, h1, m2, hp1, {==}, r5_1); +hi3 = inv.put.mem.any(n, top, two, Nt.Wds.set(ws, b2, w1), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m2, m32, 1n+b2, w2, l2, h2w, hp2, hb2, hne2, hws22, hr2, hi2); +r5_3 = r5.put.buf(m2, 1, St.At(1n+b2), l2, h2w, m32, hp2, {==}, r5_2); +hp1_ch : {T.Puts(m1, 1, t1, l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t1, St.At(b2), eaddr) : {T.Puts(m1, 1, _, l1, h1) == Some{m2} : Maybe<&2, Mm.Buffers>}; hp1); +hp2_ch : {T.Puts(m2, 1, t4, l2, h2w) == Some{m32} : Maybe<&2, Mm.Buffers>} = (%Equal.sym(U32, t4, St.At(1n+b2), eaddr2) : {T.Puts(m2, 1, _, l2, h2w) == Some{m32} : Maybe<&2, Mm.Buffers>}; hp2); (m32, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m32, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Bl.same3.put(m2, 1, St.At(1n+b2), l2, h2w, m32, hp2, {==}), Bl.same3.put(m1, 1, St.At(b2), l1, h1, m2, hp1, {==})), (same.mem.trans(m1, m2, m32, same.mem.put(m1, 1, St.At(b2), l1, h1, m2, hp1, {==}), same.mem.put(m2, 1, St.At(1n+b2), l2, h2w, m32, hp2, {==})), (same_above6.trans(m1, m2, m32, same_above6.put.buf1(m1, St.At(b2), l1, h1, m2, hp1), same_above6.put.buf1(m2, St.At(1n+b2), l2, h2w, m32, hp2)), ((hi3, r5_3), D.none(60, two, pc, fp, alt, U32.from_nat(sp), acc, e_ins, U32.from_nat(i), l1, h1, l2, h2w, m1, False{}, U32.add(pc, 4), fp, alt, U32.from_nat(sp), U32.and(acc, U32.and(h1, h2w)), U32.from_nat(i), l1, h1, fp, m32, fins(m1)(ws1)(lw), (+t5 = Imp.Add(Imp.V(Imp.U()), Imp.K(3)); +t4 = Imp.And(Imp.V(Imp.Acc()), Imp.And(Imp.V(Imp.XHi()), Imp.V(Imp.YHi()))); +t3 = O.add.Left(Cd.Low8(h), U32.from_nat(i)); +t2 = Imp.Put(1, Imp.Add(Imp.V(Imp.U()), Imp.K(2)), Imp.V(Imp.YL()), Imp.Put(1, t5, Imp.V(Imp.YHi()), Imp.Let(Imp.Acc(), t4, Imp.End()))); +run => +left => +pa => +pb => +ok2 => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te2.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, U32.and(acc, U32.and(h1, h2w)), 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, t3, w, fs, fe, fm], m32}; (t3, (w, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.U(), Imp.Add(Imp.Shr(Imp2.Exp.at{0, Imp.K(16)}, 2), Imp.Shl(Imp.V(Imp.PD()), 1)), Imp.Put(1, Imp.V(Imp.U()), Imp.V(Imp.XL()), Imp.Put(1, Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.XHi()), t2)), 60, 60, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, u, w, fs, fe, fm], m1, t3, Run.bin(Imp2.Bin.add{}, Imp.Shr(Imp2.Exp.at{0, Imp.K(16)}, 2), Imp.Shl(Imp.V(Imp.PD()), 1), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, u, w, fs, fe, fm], m1, O.Right(Cd.Low8(h), 2n), O.Left(U32.from_nat(i), 1n), t3, Run.bin(Imp2.Bin.shr{}, Imp2.Exp.at{0, Imp.K(16)}, Imp.K(2), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, u, w, fs, fe, fm], m1, Cd.Low8(h), 2, O.Right(Cd.Low8(h), 2n), Run.at(0, Imp.K(16), [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, u, w, fs, fe, fm], m1, 16, Cd.Low8(h), {==}, hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi12)), {==}, {==}), {==}, {==}), T.puts(e0 => {e0 == Some{t1} : Run.End()}, 1, Imp.V(Imp.U()), Imp.V(Imp.XL()), Imp.Add(Imp.V(Imp.U()), Imp.K(1)), Imp.V(Imp.XHi()), t2, 60, 60, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, t3, w, fs, fe, fm], m1, t3, l1, h1, m2, {==}, {==}, c => {==}, c => {==}, hp1_ch, T.puts(e0 => {e0 == Some{t1} : Run.End()}, 1, Imp.Add(Imp.V(Imp.U()), Imp.K(2)), Imp.V(Imp.YL()), t5, Imp.V(Imp.YHi()), Imp.Let(Imp.Acc(), t4, Imp.End()), 60, 60, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, t3, w, fs, fe, fm], m2, U32.add(t3, 2), l2, h2w, m32, {==}, {==}, c => (%K.some.eq(U32, U32.add(t3, 3), U32.add(U32.add(t3, 2), 1), Equal.sym(U32, U32.add(U32.add(t3, 2), 1), U32.add(t3, 3), U322.add.assoc(t3, 2, 1))) : {Me.Exp.eval(t5, 0, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, t3, w, fs, fe, fm], c) == _ : Maybe<&2, U32>}; {==}), c => {==}, hp2_ch, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Imp.Acc(), t4, Imp.End(), 60, 60, [run, left, pc, U32.add(pc, 4), fp, alt, U32.from_nat(sp), two, acc, 60, e_ins, pa, pb, U32.from_nat(i), l1, h1, l2, h2w, l1, h1, 0, fp, ok2, t3, w, fs, fe, fm], m32, U32.and(acc, U32.and(h1, h2w)), {==}, {==})))))))), ({==}, {==})))))))); \{}} : @can22: W.Can.two(m2, 1, St.At(1n+Nat.add(i, h)), l2, h2w) -> Sigma<&2, &1, Mm.Buffers, m33 => P2T.Same3(m1, m33, n, top, two, ws, i, h, w1, w2, gs_rest, pg, cap, ok, vs, cs, bank, pc, acc, h1, h2w)>}(Rf.buf.can(m2, 1, q, 1n+b3, l2, h2w, hsz2, fq, hle_q2))); \{}} : @can12: W.Can.two(m1, 1, St.At(Nat.add(i, h)), l1, h1) -> Sigma<&2, &1, Mm.Buffers, m35 => P2T.Same3(m1, m35, n, top, two, ws, i, h, w1, w2, gs_rest, pg, cap, ok, vs, cs, bank, pc, acc, h1, h2w)>}(Rf.buf.can(m1, 1, q, b4, l1, h1, hsz, fq, hle_q1))); \{}}; \{}}; \{}}; \{}} : @hcnt2: St.Counts(m1, 1, 16n, pg) -> Sigma<&2, &1, Mm.Buffers, m36 => P2T.Same3(m1, m36, n, top, two, ws, i, h, w1, w2, gs_rest, pg, cap, ok, vs, cs, bank, pc, acc, h1, h2w)>}(inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi12)); \{}} : @hi52: Inv5(n, top, two, t5, vs, cs, bank, m1) -> Sigma<&2, &1, Mm.Buffers, m3 => P2T.Same3(m1, m3, n, top, two, ws, i, h, w1, w2, gs_rest, pg, cap, ok, vs, cs, bank, pc, acc, h1, h2w)>}(hi1)))

def ptr.is.of(n: Re.Nums, +t: Nt.Cell, +d: Bool, +h: Nat,
  hh: Re.Held(n, t), +hf8: Q.Yes.fits(h)) ->
  Re.Is(n, Nt.Wd.ptr{t, d, h, True{}}, Cd.Low8(h), Re.Number(n, Cd.Ptr.high(t, d, True{}))):
  match n hh:
    case Re.Nums{_, _} hh0:
      ((Equal.cong(Bool, Maybe<&2, Nt.Wd>, b => Nt.Op.fit(b, Nt.Wd.ptr{t, d, h, True{}}), Nt.Nat.fits8(h), True{}, Zlimits.fits8.back(h, hf8)), hh0), ({==}, {==}))

def new.body.put(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hfit: K.Yes(N.fits(31n, Fr.add.of2(vs, cs, top, bank))),
  +hge6: Li.Le(6n, Fr.add.of2(vs, cs, top, bank)),
  +hw16: {Me.Write(m1, 0, 16, Cd.Low8(Nat.add(len, h))) == Some{m2} : Maybe<&2, Mm.Buffers>},
  rhp: F.At(m1, 0, 16, Cd.Low8(h)),
  rptr: Re.Is(n, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), U32.add(Re.Number(n, Te.high.of2(t)), U32.and(acc, Cd.Cell.asks(t)))),
  hi2: Sp.Inv(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, vs, cs, bank, m2),
  r5_2: Ov.Reads(m2, 0, 5, 0),
  ins: S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 49, 0, Te.from_nat.of2(vs), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Te.high.of2(t))),
  can_put: W.Can.two(m2, 0, St.At(Fr.add.of2(vs, cs, top, bank)), Cd.Low8(h), U32.add(Re.Number(n, Te.high.of2(t)), U32.and(acc, Cd.Cell.asks(t))))) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Turns.of3(two, pc, cs, top, bank, acc, m1, m3))))>:
  (+m3, +hp) = can_put
  +t4 = Re.Number(n, Te.high.of2(t))
  +t3 = Te.from_nat.of2(vs)
  -t2 = Nat.add(Te.double.of2(h), Te.double.of2(len))
  -t1 = U32.add(Cd.Low8(h), Cd.Low8(len))
  +sp = List.length(&2, Fr.Saved, cs)
  +t5 = Fr.of4.of2(sp, top, bank)
  +fp = Fr.Fp(sp, top, bank)
  +h2 = Nat.add(len, h)
  +rh = U32.add(t4, U32.and(acc, Cd.Cell.asks(t)))
  +slot = Te.add.of2(vs, fp)
  +hp_ch : {T.Puts(m2, 0, S.Place(U32.from_nat(fp), t3), Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, S.Place(U32.from_nat(fp), t3), St.At(slot), Sp.place.comm(fp, List.length(&2, Nt.Wd, vs))) : {T.Puts(m2, 0, _, Cd.Low8(h), rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp)
  +hw16_ch : {Me.Write(m1, 0, 16, t1) == Some{m2} : Maybe<&2, Mm.Buffers>} =
    (%Equal.sym(U32, t1, Cd.Low8(h2), (%Equal.sym(U32, Cd.Low8(Nat.add(len, h)), Gr.U(Q.times2(3n, Nat.add(len, h))), low8.u(Nat.add(len, h))) : {t1 == _ : U32}; %{(%Q.times2.out(2n, h) : {Nat.add(_, Q.times2(3n, len)) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(1n, h) : {Nat.add(Nat.double(_), Q.times2(3n, len)) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(0n, h) : {Nat.add(Nat.double(Nat.double(_)), Q.times2(3n, len)) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(2n, len) : {Nat.add(Te.double.of2(h), _) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(1n, len) : {Nat.add(Te.double.of2(h), Nat.double(_)) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(0n, len) : {Nat.add(Te.double.of2(h), Nat.double(Nat.double(_))) == Q.times2(3n, Nat.add(len, h)) : Nat}; %Q.times2.out(2n, Nat.add(len, h)) : {t2 == _ : Nat}; %Q.times2.out(1n, Nat.add(len, h)) : {t2 == Nat.double(_) : Nat}; %Q.times2.out(0n, Nat.add(len, h)) : {t2 == Nat.double(Nat.double(_)) : Nat}; Li.eq([h, len], [], Li.P{Li.T{Li.T{Li.T{Li.V{0n}}}}, Li.T{Li.T{Li.T{Li.V{1n}}}}}, Li.T{Li.T{Li.T{Li.P{Li.V{1n}, Li.V{0n}}}}}, {==})) : {Nat.add(Q.times2(3n, h), Q.times2(3n, len)) == Q.times2(3n, Nat.add(len, h)) : Nat}} : {t1 == Gr.U(_) : U32}; %Gr.eq([Q.times2(3n, h), Q.times2(3n, len)], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.n{Li.V{1n}}}, Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}, {==}) : {t1 == _ : U32}; %low8.u(len) : {t1 == U32.add(Gr.U(Q.times2(3n, h)), _) : U32}; %low8.u(h) : {t1 == U32.add(_, Cd.Low8(len)) : U32}; {==})) : {Me.Write(m1, 0, 16, _) == Some{m2} : Maybe<&2, Mm.Buffers>}; hw16)
  (m3,
    (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3),
       Bl.same3.put(m2, 0, St.At(slot), Cd.Low8(h), rh, m3, hp, {==}), Bl.same3.write(m1, 0, 16, Cd.Low8(h2), m2, hw16, {==})),
     (same.mem.trans(m1, m2, m3, same.mem.write(m1, 0, 16, Cd.Low8(h2), m2, hw16, {==}), same.mem.put(m2, 0, St.At(slot), Cd.Low8(h), rh, m3, hp, {==})),
      ((Sp.inv.put.snoc(n, top, two, Te.State.adr(ws, h2, gs_rest, pg, cap, ok), vs, cs, bank, Nt.Wd.ptr{t, is_d, h, True{}}, Cd.Low8(h), rh, m2, m3, hgs, hvs, hsp, hp, rptr, hi2),
        r5.put.ctl(m2, slot, Cd.Low8(h), rh, m3, hp, hfit, hge6, r5_2)),
       D.one(49, two, pc, U32.from_nat(fp), t5, U32.from_nat(sp), acc, 0, t3, Cd.Cell.asks(t), x2, Cd.Low8(len), t4, m1, False{}, U32.add(pc, 4), U32.from_nat(fp), t5, U32.from_nat(sp), 4294967295, t3, Cd.Low8(h), rh, U32.from_nat(fp), m2, m3,
         ins, Ch.new(two, pc, U32.from_nat(fp), t5, U32.from_nat(sp), acc, 0, t3, Cd.Cell.asks(t), x2, Cd.Low8(len), t4, m1, Cd.Low8(h), m2, rhp, hw16_ch), ({==}, {==}), hp_ch)))))

def new.body.cnt(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  +hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  +hi1: Sp.Inv(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m1),
  r5_1: Ov.Reads(m1, 0, 5, 0),
  ins: S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 49, 0, Te.from_nat.of2(vs), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Te.high.of2(t))),
  hcnt: St.Counts(m1, 1, 16n, pg)) ->
  Sigma<&2, &1, Mm.Buffers, m3 =>
    P2T(Bl.Same3(m1, m3),
      P2T(SameMem(m1, m3),
        P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, m3),
          Turns.of3(two, pc, cs, top, bank, acc, m1, m3))))>:
  (+q, (hle_pq, (hlt_q, _))) = hcnt
  -t4: Nt.Wd = Nt.Wd.ptr{t, is_d, h, True{}}
  -t3 = Re.Number(n, Cd.Ptr.high(t, is_d, True{}))
  +t2 = inv.room(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m1, hi1)
  +t1 = Re.Number(n, Te.high.of2(t))
  +hr1 = t2
  +h2 = Nat.add(len, h)
  +fq = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hle_q : Li.Le(h2, Q.times2(13n, q)) =
    K.le.trans(h2, Q.times2(13n, pg), Q.times2(13n, q), hlen,
      (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _);
       Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Dou.fits.times2(13n, 16n, q, fq)
  +hf8_2 = Dou.fits.times2(3n, 29n, h2, N.fits.le(29n, h2, Q.times2(13n, q), hle_q, f29q))
  +hf8_1 = Dou.fits.times2(3n, 29n, h, N.fits.le(29n, h, Q.times2(13n, q),
    Li.le([len, h, Q.times2(13n, q)], [Li.f.P2()], Li.V{1n}, Li.V{2n}, (hle_q, {==})), f29q))
  +rhp = hp.read(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, hi1)
  +h16_end = Li.le([Nat.mul(16n, Nat.double(top))], [], Li.C{9n}, Li.P{Li.C{64n}, Li.V{0n}}, {==})
  +in16 = K.p2.fst(W.In(m1, 0, St.At(8n)), W.In(m1, 0, U32.add(St.At(8n), 1)), Fr.room.in.slot(m1, top, 8n, hr1, h16_end))
  {\{Tuple: +m2 => +hw16 => (+hr12 = t2; +sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); +h22 = Nat.add(len, h); +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs, {==})); +hi2 = inv.write.hp(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, m1, m2, h22, hw16, hf8_1, hf8_2, hgs, hvs_le, hsp, hi1); +r5_2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Some{0}, W.other(m1, 0, 16, Cd.Low8(h22), m2, 0, 5, hw16, {==}), r5_1); +hr2 = Fr.room.move(m1, m2, top, W.size(m1, 0, 16, Cd.Low8(h22), m2, 0, hw16), hr12); +rh = U32.add(t1, U32.and(acc, Cd.Cell.asks(t))); +erh : {rh == t3 : U32} = Equal.trans(U32, rh, U32.add(t1, Bool.pick(U32, is_d, 16, 0)), t3, Equal.cong(U32, U32, z => U32.add(t1, z), U32.and(acc, Cd.Cell.asks(t)), Bool.pick(U32, is_d, 16, 0), hacc), By.bool(is_d, d => {U32.add(t1, Bool.pick(U32, d, 16, 0)) == Re.Number(n, Cd.Ptr.high(t, d, True{})) : U32}, ptr.high.add.true(n, t, hheld), Zhalf.u32.add.zero(t1))); +rptr : Re.Is(n, t4, Cd.Low8(h), rh) = (%Equal.sym(U32, rh, t3, erh) : Re.Is(n, t4, Cd.Low8(h), _); ptr.is.of(n, t, is_d, h, hheld, hf8_1)); +slot = Te.add.of2(vs, fp); +hlt_end = {(%K.add.comm(fp, List.length(&2, Nt.Wd, vs)) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, List.length(&2, Nt.Wd, vs), hsp, hvs)) : Li.Le(1n+slot, Fr.Frame.end(top))}; +hfit = Fr.room.fits(m2, top, slot, hr2, hlt_end); +hge6 = Li.le([List.length(&2, Nt.Wd, vs), fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==})); new.body.put(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, m2, pc, acc, hgs, hvs, hsp, hfit, hge6, hw16, rhp, rptr, hi2, r5_2, ins, Fr.room.can(m2, top, slot, Cd.Low8(h), rh, hr2, hlt_end))); \{}} : @can162: W.Can(m1, 0, 16, Cd.Low8(Nat.add(len, h))) -> Sigma<&2, &1, Mm.Buffers, m33 => P2T(Bl.Same3(m1, m33), P2T(SameMem(m1, m33), P2T(Inv5(n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, t4), cs, bank, m33), Turns.of3(two, pc, cs, top, bank, acc, m1, m33))))>}(W.can(m1, 0, 16, Cd.Low8(h2), in16))

# LAW: Ma.Op.new advances Reg.hp by len, appends Nt.Wd.ptr{t, is_d, h, True{}} to vs, and resets acc to 4294967295 in <= 2 steps
def new.step(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +t: Nt.Cell, +is_d: Bool, +len: Nat, +x2: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hlen: Li.Le(Nat.add(len, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hacc: {U32.and(acc, Cd.Cell.asks(t)) == Bool.pick(U32, is_d, 16, 0) : U32},
  hi5: Inv5(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fins: @+m1: Mm.Buffers -> @+ws1: List<&2, Lo.Low> -> Lo.Lows(ws1, m, m1) -> S.Ins(m1, pc, Fr.of9.of2(cs, top, bank), 49, 0, Te.from_nat.of2(vs), Cd.Cell.asks(t), x2, Cd.Low8(len), Re.Number(n, Te.high.of2(t)))) ->
  StepTo(2n, n, top, two, Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}, Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}}), cs, bank, c, m, U32.add(pc, 4), 4294967295, gs_h, xs, qs, most):
  +t3 = Te.State.adr(ws, h, gs_rest, pg, cap, ok)
  +t2 = Nt.Wds.snoc(vs, Nt.Wd.ptr{t, is_d, h, True{}})
  +t1: Nt.State = Nt.State{ws, Con{Nt.Wd.adr{Nat.add(len, h)}, gs_rest}, pg, cap, ok}
  +htop = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hvs, {==}))
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hvs, {==}))
  wake.turn(n, top, two, t3, vs,
    t1, t2, cs, bank, c, m, pc, acc, U32.add(pc, 4), 4294967295, gs_h, xs, qs, most,
    hgs, hvs_le, hsp, htop, hi5, hat, +m1 => ws1 => lw => hi1 =>
      {\{Tuple: +hi12 => r5_1 => new.body.cnt(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, t, is_d, len, x2, m1, pc, acc, hgs, hvs, hsp, hlen, hheld, hacc, hi12, r5_1, fins(m1)(ws1)(lw), inv.mem.counts(n, top, two, ws, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, m1, hi12)); \{}} : @hi52: Inv5(n, top, two, t3, vs, cs, bank, m1) -> Sigma<&2, &1, Mm.Buffers, m3 => P2T(Bl.Same3(m1, m3), P2T(SameMem(m1, m3), P2T(Inv5(n, top, two, t1, t2, cs, bank, m3), Turns.of3(two, pc, cs, top, bank, acc, m1, m3))))>}(hi1))

# 5f. Composed Cell.put: Fields.put inductive lemma + Q0 pair, 2-field cell, general cell -> Nt.State.cell

def FieldsSteps(vals: List<&2, Nt.Wd>) -> Nat:
  match vals:
    case Nil{}:
      0n
    case Con{_, Nil{}}:
      1n
    case Con{_, Con{_, rest}}:
      1n+FieldsSteps(rest)

def shln.of2(vals: List<&2, Nt.Wd>) -> U32:
  U32.shln(U32.from_nat(FieldsSteps(vals)), 2n)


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
          Sigma<&1, &1, @+m1: Mm.Buffers -> Bl.Same3(m0, m1) -> SameAbove6(m0, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, pc, fp, 60, e_ins, U32.from_nat(i), l1, h1, l2, h2), _ => FieldsIns(rest, n, m0, U32.add(pc, 4), fp, 2n+i)>))>>>>>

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
  Bool.pick(Data, U32.is_eq(asks, 16), K.Yes(Nt.Wd.all_flagged(vals)), Unit)

def fields.acc.step(+asks: U32, +acc: U32, +hi: U32, +ok: Bool, +d: Bool,
  +ha: FieldsAcc(asks, acc, ok),
  fbit: Bool.pick(Data, U32.is_eq(asks, 16), {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}, Unit),
  +hasks: Bool.pick(Data, U32.is_eq(asks, 16), Unit, {asks == 0 : U32})) ->
  FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok, d)):
  {\{True: eq16 => ha0 => fbit0 => _ => (+e16 = Q.eq.of(asks, 16, eq16); %Equal.sym(U32, asks, 16, e16) : {U32.and(U32.and(acc, hi), _) == Bool.pick(U32, Bool.and(ok, d), 16, 0) : U32}; acc.and.step(acc, hi, ok, d, (%e16 : {U32.and(acc, _) == Bool.pick(U32, ok, 16, 0) : U32}; ha0), fbit0)); \{False: _ => _ => _ => e0 => (%Equal.sym(U32, asks, 0, e0) : {U32.and(U32.and(acc, hi), _) == 0 : U32}; {\{U32: +w => (%Wd.and.zero(32n, w) : {U32{Word.and(32n, w, Word.zero(32n))} == U32{_} : U32}; {==}); \{}} : @x2: U32 -> {U32.and(x2, 0) == 0 : U32}}(U32.and(acc, hi))); \{}}} : @b2: Bool -> @+eq2: {U32.is_eq(asks, 16) == b2 : Bool} -> @+ha2: {U32.and(acc, asks) == Bool.pick(U32, Bool.and(b2, ok), 16, 0) : U32} -> @fbit2: Bool.pick(Data, b2, {U32.and(hi, 16) == Bool.pick(U32, d, 16, 0) : U32}, Unit) -> @+hasks2: Bool.pick(Data, b2, Unit, {asks == 0 : U32}) -> {U32.and(U32.and(acc, hi), asks) == Bool.pick(U32, Bool.and(b2, Bool.and(ok, d)), 16, 0) : U32}}(U32.is_eq(asks, 16), {==}, ha, fbit, hasks)

def fields.fbit.head(b: Bool, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +n: Re.Nums, +lo: U32, +hi: U32,
  hfl: Bool.pick(Data, b, K.Yes(Nt.Wd.all_flagged(Con{w, rest})), Unit),
  hr: Re.Is(n, w, lo, hi)) ->
  Bool.pick(Data, b, {U32.and(hi, 16) == Bool.pick(U32, Nt.Wd.is_data(w), 16, 0) : U32}, Unit):
  match b hfl:
    case True{} hf0:
      wd.flagged.bit4(w, n, lo, hi, K.and.l(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), hf0), hr)
    case False{} _:
      Unit{}

def fields.fl.tail(b: Bool, +w: Nt.Wd, +rest: List<&2, Nt.Wd>,
  hfl: Bool.pick(Data, b, K.Yes(Nt.Wd.all_flagged(Con{w, rest})), Unit)) ->
  Bool.pick(Data, b, K.Yes(Nt.Wd.all_flagged(rest)), Unit):
  match b hfl:
    case True{} hf0:
      K.and.r(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), hf0)
    case False{} _:
      Unit{}

def u32.add.mul4(+pc: U32, +k: Nat) -> {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)) : U32}:
  -t6 = Gr.U(Q.times2(2n, k))
  -t4 = U32.shln(U32.from_nat(k), 2n)
  -t3 = U32.add(pc, 4)
  -t5 = U32.add(t3, Gr.U(Nat.double(Nat.double(k))))
  -t2 = Gr.U(Q.times2(2n, 1n+k))
  -t1 = U32.shln(U32.from_nat(1n+k), 2n)
  +ek : {t4 == t6 : U32} =
    %N.u32.from(Q.times2(2n, k)) : {t4 == _ : U32}
    Q.u32.shl(2n, k)
  +ek1 : {t1 == t2 : U32} =
    %N.u32.from(Q.times2(2n, 1n+k)) : {t1 == _ : U32}
    Q.u32.shl(2n, 1n+k)
  %Equal.sym(U32, t4, t6, ek) : {U32.add(t3, _) == U32.add(pc, t1) : U32}
  %Equal.sym(U32, t1, t2, ek1) : {U32.add(t3, t6) == U32.add(pc, _) : U32}
  %Q.times2.out(1n, k) : {U32.add(t3, Gr.U(_)) == U32.add(pc, t2) : U32}
  %Q.times2.out(0n, k) : {U32.add(t3, Gr.U(Nat.double(_))) == U32.add(pc, t2) : U32}
  %Q.times2.out(1n, 1n+k) : {t5 == U32.add(pc, Gr.U(_)) : U32}
  %Q.times2.out(0n, 1n+k) : {t5 == U32.add(pc, Gr.U(Nat.double(_))) : U32}
  Gr.eq([k], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{4n}}}, Gr.G.n{Li.T{Li.T{Li.V{0n}}}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.T{Li.T{Li.P{Li.C{1n}, Li.V{0n}}}}}}, {==})

def fields.put.after1(+n: Re.Nums, +top: Nat, +two: U32, +ws1: List<&2, Nt.Wd>, +ws_end: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +asks: U32, +ok_d: Bool, +w1: Nt.Wd, +w2: Nt.Wd, +rest: List<&2, Nt.Wd>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc1: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  res1: P2T(K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws1))),
    StepTo0(2n, n, top, two, Te.State.adr(ws1, h, gs_rest, pg, cap, ok), vs, cs, bank, c, m, U32.add(pc, 4), acc1, gs_h, xs, qs, most)),
  go: @+j1: Nat -> @+m1: Mm.Buffers -> K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws1))) -> Bl.Same3(m, m1) -> SameAbove6(m, m1) ->
    Inv5(n, top, two, Te.State.adr(ws1, h, gs_rest, pg, cap, ok), vs, cs, bank, m1) ->
    at.Steps(j1, c, most, m1, pc, cs, top, bank, two, acc1, gs_h, xs, qs) ->
    Sigma<&2, &2, U32, acc2 =>
      K.P2(FieldsAcc(asks, acc2, Bool.and(Bool.and(Bool.and(ok_d, Nt.Wd.is_data(w1)), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))),
        StepTo(Nat.double(FieldsSteps(rest)), n, top, two, Te.State.adr(ws_end, h, gs_rest, pg, cap, ok), vs, cs, bank, Md.Steps(j1, c, most), m1, U32.add(U32.add(pc, 4), shln.of2(rest)), acc2, gs_h, xs, qs, most))>) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(ok_d, Bool.and(Nt.Wd.is_data(w1), Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))))),
      StepTo(Nat.double(1n+FieldsSteps(rest)), n, top, two, Te.State.adr(ws_end, h, gs_rest, pg, cap, ok), vs, cs, bank, c, m, U32.add(pc, U32.shln(U32.from_nat(1n+FieldsSteps(rest)), 2n)), acc2, gs_h, xs, qs, most))>:
  (+hws2, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (hi1, hat1)))))))) = res1
  -t9 = Te.State.adr(ws_end, h, gs_rest, pg, cap, ok)
  -t5 = U32.add(pc, U32.shln(U32.from_nat(1n+FieldsSteps(rest)), 2n))
  +t3 = Nt.Wd.is_data(w1)
  -t2 = Bool.and(Bool.and(Bool.and(ok_d, t3), Nt.Wd.is_data(w2)), Nt.Wd.all_data(rest))
  -t1 = Bool.and(Nt.Wd.is_data(w2), Nt.Wd.all_data(rest))
  -t4 = Bool.and(ok_d, Bool.and(t3, t1))
  {\{Tuple: +acc22 => \{Tuple: hacc_end => \{Tuple: +j2 => (-t6 = Md.Steps.of2(j1, j2, c, most); \{Tuple: +m2 => \{Tuple: hj2 => \{Tuple: s3_2 => \{Tuple: sm_2 => \{Tuple: hi2 => hat2 => (+eacc : {t2 == t4 : Bool} = Equal.trans(Bool, t2, Bool.and(Bool.and(ok_d, t3), t1), t4, K.assoc(Bool.and(ok_d, t3), Nt.Wd.is_data(w2), Nt.Wd.all_data(rest)), K.assoc(ok_d, t3, t1)); +sp = List.length(&2, Fr.Saved, cs); -t8 = Fr.of4.of2(sp, top, bank); -t7 = Fr.of6.of2(sp, top, bank); +epc = u32.add.mul4(pc, FieldsSteps(rest)); +hj = Li.le([j1, j2, FieldsSteps(rest)], [Li.F{Li.V{0n}, Li.C{2n}}, Li.F{Li.V{1n}, Li.T{Li.V{2n}}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{2n}, Li.T{Li.V{2n}}}, (hj1, (hj2, {==}))); +hat_end : Aw.At(t6, m2, t5, t7, t8, U32.from_nat(sp), two, acc22, gs_h, xs, qs) = (%epc : Aw.At(t6, m2, _, t7, t8, U32.from_nat(sp), two, acc22, gs_h, xs, qs); %Equal.sym(Md.Cfg, t6, Md.Steps.of3(j2, j1, c, most), Hs.steps.add(j1, j2, c, most)) : Aw.At(_, m2, U32.add(U32.add(pc, 4), shln.of2(rest)), t7, t8, U32.from_nat(sp), two, acc22, gs_h, xs, qs); hat2); (acc22, ((%eacc : FieldsAcc(asks, acc22, _); hacc_end), (Nat.add(j1, j2), (m2, (hj, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same.mem.trans(m, m1, m2, sm_1, sm_2), (hi2, hat_end))))))))); \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}}; \{}} : @res22: Sigma<&2, &2, U32, acc23 => K.P2(FieldsAcc(asks, acc23, t2), StepTo(Nat.double(FieldsSteps(rest)), n, top, two, t9, vs, cs, bank, Md.Steps(j1, c, most), m1, U32.add(U32.add(pc, 4), shln.of2(rest)), acc23, gs_h, xs, qs, most))> -> Sigma<&2, &2, U32, acc23 => K.P2(FieldsAcc(asks, acc23, t4), StepTo(Nat.double(1n+FieldsSteps(rest)), n, top, two, t9, vs, cs, bank, c, m, t5, acc23, gs_h, xs, qs, most))>}(go(j1)(m1)(hws2)(s3_1)(sa6_1)(hi1)(hat1))

def cell.step.drop(+n: Re.Nums, +top: Nat, +two: U32, +s2: Nt.State, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc2: U32, +acc2: U32, +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  -A: Data, r: P2T(A, StepTo0(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most))) ->
  StepTo(2n, n, top, two, s2, vs2, cs, bank, c, m, pc2, acc2, gs_h, xs, qs, most):
  (_, st) = r
  (+k, (+m3, (hk, (s3, (sm, (_, (hi5, at))))))) = st
  (k, (m3, (hk, (s3, (sm, (hi5, at))))))

# LAW: Fields.put writes vals into cell memory from h + i on (computing Nt.Mem.put(vals, ws, h + i)) and tracks data bits in acc
def fields.put.step(vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +i: Nat, +asks: U32, +ok_d: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest), +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs), +htop: Li.Le(1n, top),
  +hge2: Li.Le(2n, h), +hlen: Li.Le(Nat.add(List.length(&2, Nt.Wd, vals), Nat.add(i, h)), Q.times2(13n, pg)),
  +hws: K.Yes(N.fits(31n, List.length(&2, Nt.Wd, ws))),
  +hasks: Bool.pick(Data, U32.is_eq(asks, 16), Unit, {asks == 0 : U32}),
  +hacc: FieldsAcc(asks, acc, ok_d),
  +hfl: FieldsFlagged(asks, vals),
  hi5: Inv5(n, top, two, Te.State.adr(ws, h, gs_rest, pg, cap, ok), vs, cs, bank, m),
  hat: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs_h, xs, qs),
  fi: FieldsIns(vals, n, m, pc, Fr.of9.of2(cs, top, bank), i)) ->
  Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(asks, acc2, Bool.and(ok_d, Nt.Wd.all_data(vals))),
      StepTo(Nat.double(FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, Nat.add(i, h)), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, shln.of2(vals)), acc2, gs_h, xs, qs, most))>:
  match vals hlen hfl fi:
    case Nil{} _ _ _:
      (acc,
        ((%Equal.sym(Bool, Bool.and(ok_d, True{}), ok_d, K.and.t(ok_d)) : FieldsAcc(asks, acc, _); hacc),
         (0n, (m, ({==}, ({==}, (({==}, ({==}, {==})), (hi5, (%Equal.sym(U32, U32.add(pc, 0), pc, Zhalf.u32.add.zero(pc)) : Aw.At(c, m, _, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs_h, xs, qs); hat)))))))))
    case Con{+w, Nil{}} +hl1 hfl1 Tuple{+e_ins, Tuple{+lo, Tuple{+hi, Tuple{+yl, Tuple{+yh, Tuple{+hr, f}}}}}}:
      +t1 = Nt.Wd.is_data(w)
      +fbit = fields.fbit.head(U32.is_eq(asks, 16), w, Nil{}, n, lo, hi, hfl1, hr)
      +hacc2 : FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, Bool.and(t1, True{}))) =
        (%Equal.sym(Bool, Bool.and(t1, True{}), t1, K.and.t(t1)) : FieldsAcc(asks, U32.and(acc, hi), Bool.and(ok_d, _));
         fields.acc.step(asks, acc, hi, ok_d, t1, hacc, fbit, hasks))
      +st = cell.step.drop(n, top, two, Nt.State{Nt.Wds.set(ws, Nat.add(i, h), w), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(acc, hi), gs_h, xs, qs, most,
        K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, Nat.add(i, h), w)))),
        cell.step(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w, e_ins, lo, hi, yl, yh, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hl1, hws, hr, hi5, hat, m1 => ws1 => lw => f(m)({==})(same_above6.refl(m))(ws1)(m1)(lw)))
      (U32.and(acc, hi), (hacc2, st))
    case Con{+w1, Con{+w2, +rest}} +hl2 hfl2 Tuple{+e_ins, Tuple{+l1, Tuple{+h1, Tuple{+l2, Tuple{+h2, Tuple{+hr1, Tuple{+hr2, Tuple{f, more}}}}}}}}:
      +t3 = Nt.Wd.is_data(w2)
      +t2 = Nt.Wd.is_data(w1)
      +b = Nat.add(i, h)
      +ws1 = Nt.Wds.set(Nt.Wds.set(ws, b, w1), 1n+b, w2)
      +hb2 = Li.le([List.length(&2, Nt.Wd, rest), b, Q.times2(13n, pg)], [Li.F{Li.p.C2(), Li.V{2n}}], Li.P{Li.C{2n}, Li.V{1n}}, Li.V{2n}, (hl2, {==}))
      +fbit1 = fields.fbit.head(U32.is_eq(asks, 16), w1, Con{w2, rest}, n, l1, h1, hfl2, hr1)
      +hfl_1 = fields.fl.tail(U32.is_eq(asks, 16), w1, Con{w2, rest}, hfl2)
      +fbit2 = fields.fbit.head(U32.is_eq(asks, 16), w2, rest, n, l2, h2, hfl_1, hr2)
      +hfl_rest = fields.fl.tail(U32.is_eq(asks, 16), w2, rest, hfl_1)
      +hacc1 = fields.acc.step(asks, acc, h1, ok_d, t2, hacc, fbit1, hasks)
      +hacc12 : FieldsAcc(asks, U32.and(acc, U32.and(h1, h2)), Bool.and(Bool.and(ok_d, t2), t3)) =
        (%Lo1.u32.and.assoc(acc, h1, h2) : FieldsAcc(asks, _, Bool.and(Bool.and(ok_d, t2), t3));
         fields.acc.step(asks, U32.and(acc, h1), h2, Bool.and(ok_d, t2), t3, hacc1, fbit2, hasks))
      +hl_rest = Li.le([List.length(&2, Nt.Wd, rest), i, h, Q.times2(13n, pg)], [Li.F{Li.P{Li.C{2n}, Li.p.V()}, Li.V{3n}}], Li.P{Li.V{0n}, Li.p.C4()}, Li.V{3n}, (hl2, {==}))
      fields.put.after1(n, top, two, ws1, Nt.Mem.put(rest, ws1, 2n+b), h, gs_rest, pg, cap, ok, vs, cs, bank, asks, ok_d, w1, w2, rest,
        c, m, pc, U32.and(acc, U32.and(h1, h2)), gs_h, xs, qs, most,
        cell_two.step(n, top, two, ws, h, gs_rest, pg, cap, ok, vs, cs, bank, i, w1, e_ins, l1, h1, w2, l2, h2, c, m, pc, acc, gs_h, xs, qs, most,
          hgs, hvs, hsp, htop, hge2, hb2, hws, hr1, hr2, hi5, hat, m1 => ws1_lo => lw => f(m)({==})(same_above6.refl(m))(ws1_lo)(m1)(lw)),
        j1 => +m1 => hws2 => s3_1 => sa6_1 => hi1 => hat1 =>
          fields.put.step(rest, n, top, two, ws1, h, gs_rest, pg, cap, ok, vs, cs, bank, 2n+i, asks, Bool.and(Bool.and(ok_d, t2), t3),
            Md.Steps(j1, c, most), m1, U32.add(pc, 4), U32.and(acc, U32.and(h1, h2)), gs_h, xs, qs, most,
            hgs, hvs, hsp, htop, hge2, hl_rest, hws2, hasks, hacc12, hfl_rest, hi1, hat1,
            fields.ins.move(rest, n, m, m1, U32.add(pc, 4), Fr.of9.of2(cs, top, bank), 2n+i, s3_1, sa6_1, more)))

def cell.q0.step.of(+n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +wx: Nt.Wd, +lx: U32, +hx: U32, +wy: Nt.Wd, +ly: U32, +hy: U32, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hge2: Li.Le(2n, h), +hlen_q: Li.Le(2n+h, Q.times2(13n, pg)),
  +htop: Li.Le(1n, top), +hvs_le: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hfy: K.Yes(Nt.Wd.is_flagged(wy)),
  hrx: Re.Is(n, wx, lx, hx), +hry: Re.Is(n, wy, ly, hy),
  res1: P2T(K.Yes(N.fits(31n, List.length(&2, Nt.Wd, Nt.Wds.set(ws, 1n+h, wy)))),
    StepTo0(2n, n, top, two, Nt.State{Nt.Wds.set(ws, 1n+h, wy), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, 4), U32.and(4294967295, hy), gs_h, xs, qs, most)),
  fi2: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> SameAbove6(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 4), Fr.of9.of2(cs, top, bank), 55, 0, 0, Cd.Low8(h), Te.shrn.of2(h), lx, hx),
  fi3: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) -> S.Ins(m2, U32.add(pc, 8), Fr.of9.of2(cs, top, bank), 49, 0, Te.from_nat.of2(vs), 16, x2_new, Cd.Low8(2n), Re.Number(n, Cd.Ptr.high(Nt.Cell.pair{Bk.Quan.Q0{}}, False{}, True{})))) ->
  StepTo(6n, n, top, two,
    Nt.State{Nt.Mem.put([wx, wy], ws, h), Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok},
    Te.snoc.ptr(vs, wx, wy, h),
    cs, bank, c, m, U32.add(pc, 12), 4294967295, gs_h, xs, qs, most):
  (+hws1, (+j1, (+m1, (+hj1, (+s3_1, (sm_1, (sa6_1, (+hi1, hat1)))))))) = res1
  +t6 = Nt.Wd.is_data(wy)
  +t5 = Te.snoc.ptr(vs, wx, wy, h)
  +t4 = Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, [wx, wy])
  +t3 = Nt.Wds.set(ws, 1n+h, wy)
  +t2 = Nt.Mem.put([wx, wy], ws, h)
  +t7: Nt.State = Nt.State{t2, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}
  +t1: Nt.State = Nt.State{t2, Con{Nt.Wd.adr{Nat.add(2n, h)}, gs_rest}, pg, cap, ok}
  +hacc_y : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, t4, 16, 0) : U32} =
    (%Equal.sym(Bool, Bool.and(t6, True{}), t6, K.and.t(t6)) : {U32.and(U32.and(4294967295, hy), 16) == Bool.pick(U32, _, 16, 0) : U32};
     acc.and.step(4294967295, hy, True{}, t6, {==}, wd.flagged.bit4(wy, n, ly, hy, hfy, hry)))
  +hhas_h : K.Yes(Nt.Mem.has(h, pg)) =
    (%Equal.sym(Nat, Nat.mul(pg, 8192n), Q.times2(13n, pg), Dou.mul.times2(13n, pg)) : K.Yes(Nat.is_lt(h, _));
     K.le.lt(h, Q.times2(13n, pg), Li.le([h, Q.times2(13n, pg)], [Li.f.C()], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (hlen_q, {==}))))
  +hne1_h = ge2.ne1(h, hge2)
  +ecomm : {Nt.Wds.set(t3, h, wx) == t2 : List<&2, Nt.Wd>} = wds.set.comm.succ(ws, h, wx, wy)
  +epc8 : {U32.add(U32.add(pc, 4), 4) == U32.add(pc, 8) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{4n}}}, Gr.G.n{Li.C{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{8n}}}, {==})
  +epc12 : {U32.add(U32.add(pc, 8), 4) == U32.add(pc, 12) : U32} =
    Gr.eq([], [pc], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{8n}}}, Gr.G.n{Li.C{4n}}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.C{12n}}}, {==})
  +c1 = Md.Steps(j1, c, most)
  +hrh = {\{Tuple: \{Tuple: _ => \{Tuple: _ => \{Tuple: \{Tuple: \{Tuple: \{Tuple: hlo => \{Tuple: hhi => \{Tuple: hrh0 => _ => _ => _ => _ => _ => {\{Re.Nums: _ => _ => \{Tuple: hok => \{Tuple: _ => _ => (hok, ({==}, {==})); \{}}; \{}}; \{}} : @n2: Re.Nums -> @hrh02: Re.Is(n2, Nt.Wd.adr{h}, hlo, hhi) -> Re.Is(n2, Nt.Wd.adr{h}, Cd.Low8(h), Te.shrn.of2(h))}(n, hrh0); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @hi12: Inv5(n, top, two, Nt.State{t3, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, m1) -> Re.Is(n, Nt.Wd.adr{h}, Cd.Low8(h), Te.shrn.of2(h))}(hi1)
  +st2 : StepTo(2n, n, top, two, t7, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most) =
    (%ecomm : StepTo(2n, n, top, two, Nt.State{_, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most);
     %epc8 : StepTo(2n, n, top, two, Nt.State{Nt.Wds.set(t3, h, wx), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c1, m1, _, U32.and(4294967295, hy), gs_h, xs, qs, most);
     ins.store(n, top, two, t3, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok, vs, cs, bank, Nt.Wd.adr{h}, 0n, h, wx, 0, Cd.Low8(h), Te.shrn.of2(h), lx, hx,
       c1, m1, U32.add(pc, 4), U32.and(4294967295, hy), gs_h, xs, qs, most, hgs, hvs_le, hsp, htop, {==}, hhas_h, hne1_h, hws1, hrh,
       hrx, hi1, hat1, m2 => ws2 => lw2 => fi2(m1)(s3_1)(sa6_1)(ws2)(m2)(lw2)))
  step.trans.of(2n, 4n, j1, n, top, two,
    t1,
    t5,
    cs, bank, c, m, m1, U32.add(pc, 12), 4294967295, gs_h, xs, qs, most, hj1, s3_1, sm_1,
    step.trans(2n, 2n, n, top, two, t7, vs,
      t1,
      t5,
      cs, bank, c1, m1, U32.add(pc, 8), U32.and(4294967295, hy), U32.add(pc, 12), 4294967295, gs_h, xs, qs, most, st2,
      +c2 => +m2 => s3_2 => hi2 => hat2 =>
        %epc12 : StepTo(2n, n, top, two, t1, t5, cs, bank, c2, m2, _, 4294967295, gs_h, xs, qs, most)
        new.step(n, top, two, t2, h, gs_rest, pg, cap, ok, vs, cs, bank, Nt.Cell.pair{Bk.Quan.Q0{}}, t4, 2n, x2_new,
          c2, m2, U32.add(pc, 8), U32.and(4294967295, hy), gs_h, xs, qs, most, hgs, hvs, hsp, hlen_q, Unit{}, hacc_y, hi2, hat2,
          m3 => ws3 => lw3 => fi3(m2)(Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1))(ws3)(m3)(lw3))))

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

def cell.general.step.of(+t: Nt.Cell, +vals: List<&2, Nt.Wd>, +n: Re.Nums, +top: Nat, +two: U32, +ws: List<&2, Nt.Wd>, +h: Nat, +gs_rest: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +ok: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +x2_new: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32,
  +gs_h: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: le.adr(h, gs_rest),
  +hvs: Li.Le(1n+List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hlen_q: Li.Le(Te.add.of2(vals, h), Q.times2(13n, pg)),
  hheld: Re.Held(n, t),
  +hnot_q0: K.Yes(Cell.not_q0(t)),
  res1: Sigma<&2, &2, U32, acc2 =>
    K.P2(FieldsAcc(Cd.Cell.asks(t), acc2, Bool.and(True{}, Nt.Wd.all_data(vals))),
      StepTo(Nat.double(FieldsSteps(vals)), n, top, two, Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs, cs, bank, c, m, U32.add(pc, shln.of2(vals)), acc2, gs_h, xs, qs, most))>,
  fnew: @+m1: Mm.Buffers -> Bl.Same3(m, m1) -> @+ws1: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> Lo.Lows(ws1, m1, m2) ->
    S.Ins(m2, U32.add(pc, shln.of2(vals)), Fr.of9.of2(cs, top, bank), 49, 0, Te.from_nat.of2(vs), Cd.Cell.asks(t), x2_new, Cd.Low8(List.length(&2, Nt.Wd, vals)), Re.Number(n, Te.high.of2(t)))) ->
  StepTo(Nat.add(Nat.double(FieldsSteps(vals)), 2n), n, top, two,
    Nt.State{Nt.Mem.put(vals, ws, h), Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Te.ptr.is_data(t, vals, h)),
    cs, bank, c, m, U32.add(U32.add(pc, shln.of2(vals)), 4), 4294967295, gs_h, xs, qs, most):
  (+acc2, (+hacc2, st1)) = res1
  +t1 = Nt.Mem.put(vals, ws, h)
  +hacc_d : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, Nt.Cell.is_data(t, vals), 16, 0) : U32} =
    (%{\{Nt.Cell.ctor: _ => _ => _ => {==}; \{Nt.Cell.pair: \{Bk.Quan.Q0: hf => K.ff({Nt.Wd.all_data(vals) == Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q0{}}, vals) : Bool}, hf); \{Bk.Quan.Q1: _ => {==}; \{Bk.Quan.Q2: _ => {==}; \{}}}}; \{Nt.Cell.con: _ => {==}; \{Nt.Cell.fun: _ => {==}; \{Nt.Cell.exp: _ => {==}; \{Nt.Cell.frame: _ => {==}; \{}}}}}}} : @t2: Nt.Cell -> @hnot_q02: K.Yes(Cell.not_q0(t2)) -> {Bool.and(U32.is_eq(Cd.Cell.asks(t2), 16), Nt.Wd.all_data(vals)) == Nt.Cell.is_data(t2, vals) : Bool}}(t, hnot_q0) : {U32.and(acc2, Cd.Cell.asks(t)) == Bool.pick(U32, _, 16, 0) : U32}; hacc2)
  step.trans(Nat.double(FieldsSteps(vals)), 2n, n, top, two,
    Nt.State{t1, Con{Nt.Wd.adr{h}, gs_rest}, pg, cap, ok}, vs,
    Nt.State{t1, Con{Nt.Wd.adr{Te.add.of2(vals, h)}, gs_rest}, pg, cap, ok},
    Nt.Wds.snoc(vs, Te.ptr.is_data(t, vals, h)),
    cs, bank, c, m, U32.add(pc, shln.of2(vals)), acc2,
    U32.add(U32.add(pc, shln.of2(vals)), 4), 4294967295, gs_h, xs, qs, most, st1,
    c1 => +m1 => s3_1 => hi1 => hat1 =>
      new.step(n, top, two, t1, h, gs_rest, pg, cap, ok, vs, cs, bank, t, Nt.Cell.is_data(t, vals), List.length(&2, Nt.Wd, vals), x2_new,
        c1, m1, U32.add(pc, shln.of2(vals)), acc2, gs_h, xs, qs, most, hgs, hvs, hsp, hlen_q, hheld, hacc_d, hi1, hat1,
        m2 => ws2 => lw2 => fnew(m1)(s3_1)(ws2)(m2)(lw2)))
