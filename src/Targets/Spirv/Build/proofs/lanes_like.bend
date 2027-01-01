import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_lists.bend as Ll
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F

# The buffers of the model and those of the lane
# ==============================================
#
# For Follow.law (./lanes_follow.bend). Sim says more than F.Alike: what holds from one step to the next one. hs: what the host will put on the rest of the way; the memory of the model has the words that the lane finds behind the end of
# its memory later.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Hs() -> Data:
  List<&2, Mm.Buffers>

# control
type Pt is Data:
  Pt{m: Mm.Buffers, v: Mm.Buffers, asked: Bool, waits: Bool}

def Wd(p: Pt, +i: U32) -> Data:
  match p:
    case Pt{+m, +v, +asked, +waits}:
      Sa.Alt(Yes(F.Free(i, asked, waits)), Sa.Is(m, v, 0, i))

def Words(+two: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sa.All(~Pt, ~Wd, Pt{m, v, asked, waits}, Sl.Slice.size(two))

def Mems(+n: Nat, +hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Sa.All(~Sa.Late, ~Sa.Mem, Sa.Late{hs, m, v}, n)

# While the lane asks for pages of the memory, it has as many as the model
def Even(host: Bool, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match host:
    case True{}:
      Sa.Alt(F.Size.same(m, v, 1), {(F.Asked(v) && U32.is_eq(Sv.Spirv.control(v, 3), 1)) == False{} : Bool})
    case False{}:
      Unit

# what no step changes
def Fixed(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2({W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, K.P2({Mm.Buffers.at(m, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, K.P2({Me.Read(m, 0, 1) == Some{0} : Mu()}, K.P2({Me.Read(m, 3, 4) == Some{Gr.U(two)} : Mu()}, K.P2(Lo.Big(m), {n == U32.to_nat(1073741824) : Nat})))))

# the memory and the arrays
def Mats(+n: Nat, +hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(Mems(n, hs, m, v), K.P2({Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, Sa.Lesses(m, v)))

def Sim(+host: Bool, +two: Nat, +n: Nat, +waits: Bool, +hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  K.P2(Words(two, F.Asked(v), waits, m, v), K.P2(K.P2(F.Pages.like(host, m, v), Even(host, m, v)), K.P2(Mats(n, hs, m, v), Fixed(two, n, m, v))))

# One word
# --------

# the number of a word that is there is below the size of the slice
def size.in(+m: Mm.Buffers, +two: Nat, +i: U32, e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, h: W.In(m, 0, i)) -> Yes(Nat.is_lt(U32.to_nat(i), Sl.Slice.size(two))):
  (+n, h1) = h
  (en, l) = h1
  +q : {n == Gr.U(Sl.Slice.size(two)) : U32} = K.some.inj(U32, n, Gr.U(Sl.Slice.size(two)), Equal.trans(Mu(), Some{n}, W.Size(m, 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(m, 0), Some{n}, en), e))
  K.lt.le.lt(U32.to_nat(i), U32.to_nat(Gr.U(Sl.Slice.size(two))), Sl.Slice.size(two), Q.lt.nat(i, Gr.U(Sl.Slice.size(two)), (%q : Yes(U32.is_lt(i, _)); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, n), l))), Ll.number.le(Sl.Slice.size(two)))

def word.at(+two: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, h: Words(two, asked, waits, m, v), e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, g: W.In(m, 0, i)) -> Wd(Pt{m, v, asked, waits}, i):
  Sa.all.at(~Pt, ~Wd, Pt{m, v, asked, waits}, Sl.Slice.size(two), i, h, size.in(m, two, i, e, g))

def word.fixed(+f: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, e: {f == False{} : Bool}, h: Sa.Alt(Yes(f), Sa.Is(m, v, 0, i))) -> Sa.Is(m, v, 0, i):
  match h:
    case Inl{t}:
      K.ft(Sa.Is(m, v, 0, i), Equal.trans(Bool, True{}, f, False{}, Equal.sym(Bool, f, True{}, t), e))
    case Inr{s}:
      s

# a word that is not free is the same
def word.is(+two: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, h: Words(two, asked, waits, m, v), e: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, g: W.In(m, 0, i), f: {F.Free(i, asked, waits) == False{} : Bool}) -> Sa.Is(m, v, 0, i):
  word.fixed(F.Free(i, asked, waits), m, v, i, f, word.at(two, asked, waits, m, v, i, h, e, g))

# F.Words.like
def like.one(-m: Mm.Buffers, -v: Mm.Buffers, -asked: Bool, -waits: Bool, -i: U32, a: Wd(Pt{m, v, asked, waits}, i)) -> Gc.Alt({F.Free(i, asked, waits) == True{} : Bool}, F.Word.same(m, v, i)):
  match a:
    case Inl{t}:
      Inl{t}
    case Inr{s}:
      Inr{Equal.sym(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), s)}

def like(n: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, h: Sa.All(~Pt, ~Wd, Pt{m, v, asked, waits}, n)) -> F.Words.like(n, asked, waits, m, v):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (a, b) = h
      (like.one(m, v, asked, waits, Gr.U(p), a), like(p, asked, waits, m, v, b))

def of.one(-m: Mm.Buffers, -v: Mm.Buffers, -asked: Bool, -waits: Bool, -i: U32, a: Gc.Alt({F.Free(i, asked, waits) == True{} : Bool}, F.Word.same(m, v, i))) -> Wd(Pt{m, v, asked, waits}, i):
  match a:
    case Inl{t}:
      Inl{t}
    case Inr{s}:
      Inr{Equal.sym(Mu(), Me.Read(v, 0, i), Me.Read(m, 0, i), s)}

def of.like(n: Nat, +asked: Bool, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, h: F.Words.like(n, asked, waits, m, v)) -> Sa.All(~Pt, ~Wd, Pt{m, v, asked, waits}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (a, b) = h
      (of.one(m, v, asked, waits, Gr.U(p), a), of.like(p, asked, waits, m, v, b))

# The memory and the arrays
# -------------------------

def mem.of(+hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, s: Sigma<&2, &2, U32, y => {Me.Read(v, 1, i) == Some{y} : Mu()}>, g: W.In(m, 1, i), a: Sa.Mem(Sa.Late{hs, m, v}, i)) -> Sa.Is(m, v, 1, i):
  (+y, +e) = s
  K.trans3(Mu(), Me.Read(m, 1, i), Sa.Raw(m, 1, i), Some{y}, Me.Read(v, 1, i), Sa.in.raw(m, 1, i, g), (%e : Sa.Opt(Sa.Else(_, Sa.Fst(hs, i)), Sa.Raw(m, 1, i)); a), Equal.sym(Mu(), Me.Read(v, 1, i), Some{y}, e))

def less.in(+m: Mm.Buffers, +v: Mm.Buffers, +b: U32, +i: U32, l: Sa.Less(m, v, b), g: W.In(m, b, i)) -> W.In(v, b, i):
  Sa.less.in(m, v, m, v, b, i, l, {==}, {==}, g)

# no word has a number from 2^30 on
def none.of(a: Maybe<&2, Mm.Buffer>, +i: U32, e: {U32.is_lt(i, 1073741824) == False{} : Bool}) -> {W.Read.at(a, i) == None{} : Mu()}:
  match a:
    case None{}:
      {==}
    case Some{+d}:
      %Equal.sym(Bool, U32.is_lt(i, 1073741824), False{}, e) : {Bool.pick(Mu(), _ && U32.is_lt(i, Mm.Buffer.size(d)), Some{U32{Mm.Buffer.word(d, i)}}, None{}) == None{} : Mu()}
      {==}

def mem.at(+n: Nat, +hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +i: U32, a: Mems(n, hs, m, v), +l: Sa.Less(m, v, 1), +e: {n == U32.to_nat(1073741824) : Nat}, +g: W.In(m, 1, i)) -> Sa.Is(m, v, 1, i):
  mem.of(hs, m, v, i, Sa.in.some(v, 1, i, less.in(m, v, 1, i, l, g)), g, Sa.all.at(~Sa.Late, ~Sa.Mem, Sa.Late{hs, m, v}, n, i, a, Sa.in.small(m, 1, i, n, g, e)))

# both have the same first words
def longer.one(b: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +c: U32, +n: U32, +i: U32, e: {W.Size(m, c) == Some{n} : Mu()}, l: Yes(U32.is_lt(i, n)), +s: {U32.is_lt(i, 1073741824) == b : Bool}, f: @+g: W.In(m, c, i) -> Sa.Is(m, v, c, i)) -> Sa.Is(m, v, c, i):
  match b:
    case True{}:
      f((n, (e, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), s, l))))
    case False{}:
      Equal.trans(Mu(), Me.Read(m, c, i), None{}, Me.Read(v, c, i), none.of(Mm.Buffers.at(m, c), i, s), Equal.sym(Mu(), Me.Read(v, c, i), None{}, none.of(Mm.Buffers.at(v, c), i, s)))

def below(+p: Nat, +k: Nat, +n: U32, l: Gc.Le(1n+p, k), g: Gc.Le(k, U32.to_nat(n))) -> Yes(U32.is_lt(Gr.U(p), n)):
  %Equal.sym(Bool, U32.is_lt(Gr.U(p), n), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(n)), Nt.lt.to(Gr.U(p), n)) : Yes(_)
  K.le.lt.lt(U32.to_nat(Gr.U(p)), p, U32.to_nat(n), Ll.number.le(p), K.le.lt(p, U32.to_nat(n), K.le.trans(1n+p, k, U32.to_nat(n), l, g)))

def longer.one.go(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +n: U32, +j: Nat, +hs: Hs(), +a: Mems(j, hs, m, v), +t: Sa.Less(m, v, 1), +z: {j == U32.to_nat(1073741824) : Nat}, +e: {W.Size(m, 1) == Some{n} : Mu()}, +l: Gc.Le(k, U32.to_nat(n))) -> S.Words.both(k, m, 1, 0n, v, 1, 0n):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (longer.one(U32.is_lt(Gr.U(p), 1073741824), m, v, 1, n, Gr.U(p), e, below(p, 1n+p, n, K.le.refl(1n+p), l), {==}, +g => mem.at(j, hs, m, v, Gr.U(p), a, t, z, g)), longer.one.go(p, m, v, n, j, hs, a, t, z, e, K.le.trans(p, 1n+p, U32.to_nat(n), K.le.succ(p, p, K.le.refl(p)), l)))

def longer.one.of(+m: Mm.Buffers, +v: Mm.Buffers, +j: Nat, +hs: Hs(), +a: Mems(j, hs, m, v), +t: Sa.Less(m, v, 1), +z: {j == U32.to_nat(1073741824) : Nat}, s: Sa.Less(m, v, 1)) -> N.Longer(m, v, 1):
  (+n, h1) = s
  (+e, _) = h1
  (n, (e, longer.one.go(U32.to_nat(n), m, v, n, j, hs, a, t, z, e, K.le.refl(U32.to_nat(n)))))

def longer.two.go(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +n: U32, +a: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +t: Sa.Less(m, v, 2), +e: {W.Size(m, 2) == Some{n} : Mu()}, +l: Gc.Le(k, U32.to_nat(n))) -> S.Words.both(k, m, 2, 0n, v, 2, 0n):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (longer.one(U32.is_lt(Gr.U(p), 1073741824), m, v, 2, n, Gr.U(p), e, below(p, 1n+p, n, K.le.refl(1n+p), l), {==}, +g => K.trans3(Mu(), Me.Read(m, 2, Gr.U(p)), Sa.Raw(m, 2, Gr.U(p)), Sa.Raw(v, 2, Gr.U(p)), Me.Read(v, 2, Gr.U(p)), Sa.in.raw(m, 2, Gr.U(p), g), Sa.words.raw(m, v, 2, Gr.U(p), a), Equal.sym(Mu(), Me.Read(v, 2, Gr.U(p)), Sa.Raw(v, 2, Gr.U(p)), Sa.in.raw(v, 2, Gr.U(p), less.in(m, v, 2, Gr.U(p), t, g))))), longer.two.go(p, m, v, n, a, t, e, K.le.trans(p, 1n+p, U32.to_nat(n), K.le.succ(p, p, K.le.refl(p)), l)))

def longer.two.of(+m: Mm.Buffers, +v: Mm.Buffers, +a: {Sa.Words.of(Mm.Buffers.at(m, 2)) == Sa.Words.of(Mm.Buffers.at(v, 2)) : Sa.Ws()}, +t: Sa.Less(m, v, 2), s: Sa.Less(m, v, 2)) -> N.Longer(m, v, 2):
  (+n, h1) = s
  (+e, _) = h1
  (n, (e, longer.two.go(U32.to_nat(n), m, v, n, a, t, e, K.le.refl(U32.to_nat(n)))))

# LEMMA
def alike(+two: Nat, +most: U32, +n: Nat, +waits: Bool, +hs: Hs(), +m: Mm.Buffers, +v: Mm.Buffers, h: Sim(Md.Has.host(most), two, n, waits, hs, m, v)) -> F.Alike(two, most, waits, m, v):
  (w, h1) = h
  (pe, h2) = h1
  (pg, _) = pe
  (mt, fx) = h2
  (+ms, mt1) = mt
  (+ws, ls) = mt1
  (_, ls1) = ls
  (+l1, +l2) = ls1
  (sz, fx1) = fx
  (b3, fx2) = fx1
  (_, fx3) = fx2
  (_, fx4) = fx3
  (_, +en) = fx4
  (sz, (like(Sl.Slice.size(two), F.Asked(v), waits, m, v, w), (pg, (longer.one.of(m, v, n, hs, ms, l1, en, l1), (longer.two.of(m, v, ws, l2, l2), (Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), b3), ws))))))
