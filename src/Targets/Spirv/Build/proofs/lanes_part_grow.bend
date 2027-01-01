# The lane in Turn.out while the host puts more memory
# ====================================================
#
# For the laws of ./lanes_done_parts.bend. Between two turns of Turn.out the host may put more memory (Grow of ./lanes_part_step.bend). FACTS: the words of control that the program reads stay, the memory and the arrays have what they had, and the word 34 says the new count. LEMMA stands: Stands of ../../Link/proofs/lane_start.bend stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/boot_line.bend as Lb
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/lane_start.bend as Lt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_follow.bend as Fo
import ./lanes_make_memory.bend as Mk
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_part_step.bend as Ps
import ./lanes_scans.bend as Sc
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The clauses
# -----------

def grow.puts(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ps.Grow(two, v, w)) -> N.Break.puts(v, w, two):
  match h:
    case Tuple{Tuple{+p, _}, _}:
      p

def zero(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> S.Control.is(w, 0, 0):
  match h:
    case Tuple{Tuple{+z, _}, _}:
      z

def words.low(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> S.Words.both(23n, v, 0, 11n, w, 0, 11n):
  match h:
    case Tuple{Tuple{_, Tuple{+a, _}}, _}:
      a

def words.mid(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> S.Words.both(3n, v, 0, 35n, w, 0, 35n):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}, _}:
      a

def words.high(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}, _}:
      a

def long(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> N.Longer(v, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}, _}:
      a

def long2(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> N.Longer(v, w, 2):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}}}}, _}:
      a

def code(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}}}}}}}}, _}:
      a

def size0(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> {W.Size(w, 0) == W.Size(v, 0) : Mu()}:
  match h:
    case Tuple{_, Tuple{_, +a}}:
      a

def stay(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(v, w, two)) -> N.Arrays.stay(v, w):
  match h:
    case Tuple{_, Tuple{+a, _}}:
      a

# Control
# -------

def keep.low(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +h: N.Break.puts(v, w, two), +g: Gc.Le(11n, U32.to_nat(o)), +l: Gc.Lt(U32.to_nat(o), 34n), r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, Sc.kept.of(two, v, w, o, words.low(two, v, w, h), words.high(two, v, w, h), Inl{(g, l)}), r)

# control is one slice
def One(+two: Nat, +v: Mm.Buffers) -> Data:
  K.P2({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, {Nm.fits(Nms.n30(), Sl.Slice.size(two)) == True{} : Bool})

def size.back(+n: Nat, +f: {Nm.fits(Nms.n30(), n) == True{} : Bool}) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  %Nm.u32.from(n) : {U32.to_nat(_) == n : Nat}
  U321.to.from(n, Nm.fits.more(Nms.n30(), 2n, n, f))

def below(+two: Nat, +v: Mm.Buffers, +o: U32, +x: U32, s: One(two, v), r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> Gc.Lt(U32.to_nat(o), Sl.Slice.size(two)):
  (+hz, +f) = s
  %size.back(Sl.Slice.size(two), f) : Gc.Lt(U32.to_nat(o), _)
  %Na.lt.to(o, Gr.U(Sl.Slice.size(two))) : Yes(_)
  Tt.read.lt.size.of(Mm.Buffers.at(v, 0), o, Gr.U(Sl.Slice.size(two)), x, hz, r)

def keep.high(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: U32, +x: U32, +h: N.Break.puts(v, w, two), +s: One(two, v), +g: Gc.Le(39n, U32.to_nat(o)), +r: {Me.Read(v, 0, o) == Some{x} : Mu()}) -> {Me.Read(w, 0, o) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, o), Me.Read(v, 0, o), Some{x}, Sc.kept.of(two, v, w, o, words.low(two, v, w, h), words.high(two, v, w, h), Inr{(g, below(two, v, o, x, s, r))}), r)

def Mid(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  K.P2({Me.Read(w, 0, 35) == Me.Read(v, 0, 35) : Mu()}, K.P2({Me.Read(w, 0, 36) == Me.Read(v, 0, 36) : Mu()}, {Me.Read(w, 0, 37) == Me.Read(v, 0, 37) : Mu()}))

def mid.of(+v: Mm.Buffers, +w: Mm.Buffers, h: S.Words.both(3n, v, 0, 35n, w, 0, 35n)) -> Mid(v, w):
  (+a, (+b, (+c, _))) = h
  (Equal.sym(Mu(), Me.Read(v, 0, 35), Me.Read(w, 0, 35), c), (Equal.sym(Mu(), Me.Read(v, 0, 36), Me.Read(w, 0, 36), b), Equal.sym(Mu(), Me.Read(v, 0, 37), Me.Read(w, 0, 37), a)))

def keep.mid(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: N.Break.puts(v, w, two)) -> Mid(v, w):
  mid.of(v, w, words.mid(two, v, w, h))

# The counts
# ----------

def Memory(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, q => Gc.And(Gc.And(N.Pages.are(v, 1, p), N.Pages.are(w, 1, q)), Gc.And(Yes(U32.is_le(p, q)), S.Control.is(w, 34, q)))))

def pages.same(+v: Mm.Buffers, +b: U32, +p: U32, +q: U32, a: N.Pages.are(v, b, p), c: N.Pages.are(v, b, q)) -> {p == q : U32}:
  (+l, +e) = a
  (+m, +f) = c
  Sc.pages.one(p, q, Lb.pages.back(p, l), Lb.pages.back(q, m), K.some.inj(U32, U32.mul(p, 16384), U32.mul(q, 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, W.Size(v, b), Some{U32.mul(q, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{U32.mul(p, 16384)}, e), f)))

def self(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      self(p)

def self.word(+q: U32) -> {U32.is_lt(q, q) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(q, q), Nat.is_lt(U32.to_nat(q), U32.to_nat(q)), False{}, Na.lt.to(q, q), self(U32.to_nat(q)))

def no.less(-G: Type, +p: U32, +q: U32, +e: {p == q : U32}, l: Yes(U32.is_lt(p, q))) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(p, q), False{}, Equal.sym(Bool, U32.is_lt(p, q), True{}, l), (%Equal.sym(U32, p, q, e) : {U32.is_lt(_, q) == False{} : Bool}; self.word(q))))

def four(-G: Type, +v: Mm.Buffers, a: S.Control.is(v, 0, 0), b: S.Control.is(v, 0, 4)) -> G:
  K.ft(G, Equal.cong(Mu(), Bool, x => Ps.Zero.is(x), Some{0}, Some{4}, Equal.trans(Mu(), Some{0}, Me.Read(v, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, a), b)))

def memory.at(+v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), +p: U32, +q: U32, +a: N.Pages.are(v, 1, p), +b: N.Pages.are(w, 1, q), +l: Yes(U32.is_lt(p, q)), +p1: U32, +q1: U32, +a1: N.Pages.are(v, 1, p1), +b1: N.Pages.are(w, 1, q1), +most: U32,
  h: Gc.Alt(Gc.And({p1 == q1 : U32}, Gc.Alt(Fo.Word.same(v, w, 34), S.Control.is(w, 34, q1))), Gc.And(Gc.Alt(S.Control.is(w, 34, q1), Gc.And(Fo.Wants(v), Fo.Word.same(v, w, 34))), Gc.And({U32.is_le(p1, q1) == True{} : Bool}, {U32.is_le(q1, Md.Cap(most)) == True{} : Bool})))) -> Memory(v, w):
  match h:
    case Inl{Tuple{+e, _}}:
      no.less(Memory(v, w), p, q, Equal.trans(U32, p, p1, q, pages.same(v, 1, p, p1, a, a1), Equal.trans(U32, p1, q1, q, e, pages.same(w, 1, q1, q, b1, b))), l)
    case Inr{Tuple{Inl{s}, Tuple{g, _}}}:
      (p1, (q1, ((a1, b1), (g, s))))
    case Inr{Tuple{Inr{Tuple{Tuple{f, _}, _}}, _}}:
      four(Memory(v, w), v, z, f)

def grow.memory(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ps.Grow(two, v, w)) -> Memory(v, w):
  match h:
    case Tuple{Tuple{_, Tuple{+z, Tuple{+p, Tuple{+q, Tuple{Tuple{+a, +b}, +l}}}}}, Tuple{Tuple{_, Tuple{_, Tuple{+p1, Tuple{+q1, Tuple{Tuple{+a1, +b1}, x}}}}}, _}}:
      memory.at(v, w, z, p, q, a, b, l, p1, q1, a1, b1, Gr.U(N.Pages.most()), x)

def arrays.at(+v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)))) -> Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)):
  match h:
    case Inl{Tuple{f, _}}:
      four(Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)), v, z, f)
    case Inr{x}:
      x

def grow.arrays(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ps.Grow(two, v, w)) -> Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)):
  match h:
    case Tuple{Tuple{_, Tuple{+z, _}}, Tuple{Tuple{_, Tuple{x, _}}, _}}:
      arrays.at(v, w, z, x)

def grow.low(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Ps.Grow(two, v, w)) -> N.Served.low(v, w):
  match h:
    case Tuple{_, Tuple{_, +a}}:
      a

# THE RELATION. What the host does between two turns, or what it does with its answer: the program sees the same memory, and it may be longer
def Move(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(N.Break.puts(v, w, two), Gc.And(Memory(v, w), Gc.And(Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)), N.Served.low(v, w))))

def move(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Ps.Grow(two, v, w)) -> Move(two, v, w):
  (grow.puts(two, v, w, h), (grow.memory(two, v, w, h), (grow.arrays(two, v, w, h), grow.low(two, v, w, h))))

def puts.of(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Move(two, v, w)) -> N.Break.puts(v, w, two):
  (a, _) = h
  a

def memory(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Move(two, v, w)) -> Memory(v, w):
  (_, (a, _)) = h
  a

def arrays(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Move(two, v, w)) -> Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38)):
  (_, (_, (a, _))) = h
  a

def low(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, h: Move(two, v, w)) -> N.Served.low(v, w):
  (_, (_, (_, a))) = h
  a

# The registers
# -------------

def Facts(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(N.Break.puts(v, w, two), Gc.And(One(two, v), Gc.And(Hp.Ex(U32, q => S.Control.is(w, 34, q)), Gc.And(Mid(v, w), Fo.Word.same(v, w, 38)))))

def has.low(+two: Nat, +n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +f: Facts(two, v, w), +g: Gc.Le(11n, U32.to_nat(Ls.At(i))), +l: Gc.Lt(U32.to_nat(Ls.At(i)), 34n), +g2: Gc.Le(11n, U32.to_nat(U32.add(Ls.At(i), 1))), +l2: Gc.Lt(U32.to_nat(U32.add(Ls.At(i), 1)), 34n), h: Ls.Has(n, x, v, 0, i)) -> Ls.Has(n, x, w, 0, i):
  (+p, _) = f
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (keep.low(two, v, w, Ls.At(i), lo, p, g, l, a), keep.low(two, v, w, U32.add(Ls.At(i), 1), hi, p, g2, l2, b)))))

def has.high(+two: Nat, +n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +f: Facts(two, v, w), +g: Gc.Le(39n, U32.to_nat(Ls.At(i))), +g2: Gc.Le(39n, U32.to_nat(U32.add(Ls.At(i), 1))), h: Ls.Has(n, x, v, 0, i)) -> Ls.Has(n, x, w, 0, i):
  (+p, (+o, _)) = f
  (+lo, (+hi, (r, (+a, +b)))) = h
  (lo, (hi, (r, (keep.high(two, v, w, Ls.At(i), lo, p, o, g, a), keep.high(two, v, w, U32.add(Ls.At(i), 1), hi, p, o, g2, b)))))

def blank(+n: Lr.Nums, +x: Nt.Wd, +w: Mm.Buffers, +i: Nat, +e: {x == Ls.Blank() : Nt.Wd}, +lo: U32, +hi: U32, +a: {Me.Read(w, 0, Ls.At(i)) == Some{lo} : Mu()}, +b: {Me.Read(w, 0, U32.add(Ls.At(i), 1)) == Some{hi} : Mu()}) -> Ls.Has(n, x, w, 0, i):
  %Equal.sym(Nt.Wd, x, Ls.Blank(), e) : Ls.Has(n, _, w, 0, i)
  (lo, (hi, (Unit{}, (a, b))))

def has17(+two: Nat, +n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w), +e: {x == Ls.Blank() : Nt.Wd}, h: Ls.Has(n, x, v, 0, 17n)) -> Ls.Has(n, x, w, 0, 17n):
  (_, (_, ((+q, +r), ((+a, _), _)))) = f
  (_, (+hi, (_, (_, +b)))) = h
  blank(n, x, w, 17n, e, q, hi, r, Equal.trans(Mu(), Me.Read(w, 0, 35), Me.Read(v, 0, 35), Some{hi}, a, b))

def has18(+two: Nat, +n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w), +e: {x == Ls.Blank() : Nt.Wd}, h: Ls.Has(n, x, v, 0, 18n)) -> Ls.Has(n, x, w, 0, 18n):
  (_, (_, (_, ((_, (+a, +c)), _)))) = f
  (+lo, (+hi, (_, (+b0, +b)))) = h
  blank(n, x, w, 18n, e, lo, hi, Equal.trans(Mu(), Me.Read(w, 0, 36), Me.Read(v, 0, 36), Some{lo}, a, b0), Equal.trans(Mu(), Me.Read(w, 0, 37), Me.Read(v, 0, 37), Some{hi}, c, b))

def has19(+two: Nat, +n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w), +e: {x == Ls.Blank() : Nt.Wd}, h: Ls.Has(n, x, v, 0, 19n)) -> Ls.Has(n, x, w, 0, 19n):
  (+p, (+o, (_, (_, +a)))) = f
  (+lo, (+hi, (_, (+b0, +b)))) = h
  blank(n, x, w, 19n, e, lo, hi, Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Some{lo}, a, b0), keep.high(two, v, w, 39, hi, p, o, {==}, b))

def regs32(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 0n), a: Ls.Words(gs, n, v, 0, 32n)) -> Ls.Words(gs, n, w, 0, 32n):
  match gs le:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} l:
      K.ff(Ls.Words(Con{x, rest}, n, w, 0, 32n), l)

def regs31(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 1n), a: Ls.Words(gs, n, v, 0, 31n)) -> Ls.Words(gs, n, w, 0, 31n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 31n, f, {==}, {==}, y), regs32(rest, two, n, v, w, f, l, more))

def regs30(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 2n), a: Ls.Words(gs, n, v, 0, 30n)) -> Ls.Words(gs, n, w, 0, 30n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 30n, f, {==}, {==}, y), regs31(rest, two, n, v, w, f, l, more))

def regs29(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 3n), a: Ls.Words(gs, n, v, 0, 29n)) -> Ls.Words(gs, n, w, 0, 29n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 29n, f, {==}, {==}, y), regs30(rest, two, n, v, w, f, l, more))

def regs28(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 4n), a: Ls.Words(gs, n, v, 0, 28n)) -> Ls.Words(gs, n, w, 0, 28n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 28n, f, {==}, {==}, y), regs29(rest, two, n, v, w, f, l, more))

def regs27(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 5n), a: Ls.Words(gs, n, v, 0, 27n)) -> Ls.Words(gs, n, w, 0, 27n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 27n, f, {==}, {==}, y), regs28(rest, two, n, v, w, f, l, more))

def regs26(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 6n), a: Ls.Words(gs, n, v, 0, 26n)) -> Ls.Words(gs, n, w, 0, 26n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 26n, f, {==}, {==}, y), regs27(rest, two, n, v, w, f, l, more))

def regs25(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 7n), a: Ls.Words(gs, n, v, 0, 25n)) -> Ls.Words(gs, n, w, 0, 25n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 25n, f, {==}, {==}, y), regs26(rest, two, n, v, w, f, l, more))

def regs24(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 8n), a: Ls.Words(gs, n, v, 0, 24n)) -> Ls.Words(gs, n, w, 0, 24n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 24n, f, {==}, {==}, y), regs25(rest, two, n, v, w, f, l, more))

def regs23(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 9n), a: Ls.Words(gs, n, v, 0, 23n)) -> Ls.Words(gs, n, w, 0, 23n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 23n, f, {==}, {==}, y), regs24(rest, two, n, v, w, f, l, more))

def regs22(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 10n), a: Ls.Words(gs, n, v, 0, 22n)) -> Ls.Words(gs, n, w, 0, 22n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 22n, f, {==}, {==}, y), regs23(rest, two, n, v, w, f, l, more))

def regs21(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 11n), a: Ls.Words(gs, n, v, 0, 21n)) -> Ls.Words(gs, n, w, 0, 21n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 21n, f, {==}, {==}, y), regs22(rest, two, n, v, w, f, l, more))

def regs20(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), le: Li.Le(Nv.Wds.length(gs), 12n), a: Ls.Words(gs, n, v, 0, 20n)) -> Ls.Words(gs, n, w, 0, 20n):
  match gs le a:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} l Tuple{y, more}:
      (has.high(two, n, x, v, w, 20n, f, {==}, {==}, y), regs21(rest, two, n, v, w, f, l, more))

def regs19(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Blanks(1n, gs), le: Li.Le(Nv.Wds.length(gs), 13n), a: Ls.Words(gs, n, v, 0, 19n)) -> Ls.Words(gs, n, w, 0, 19n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} Tuple{+e, _} l Tuple{y, more}:
      (has19(two, n, x, v, w, f, e, y), regs20(rest, two, n, v, w, f, l, more))

def regs18(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Blanks(2n, gs), le: Li.Le(Nv.Wds.length(gs), 14n), a: Ls.Words(gs, n, v, 0, 18n)) -> Ls.Words(gs, n, w, 0, 18n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} Tuple{+e, g0} l Tuple{y, more}:
      (has18(two, n, x, v, w, f, e, y), regs19(rest, two, n, v, w, f, g0, l, more))

def regs17(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Blanks(3n, gs), le: Li.Le(Nv.Wds.length(gs), 15n), a: Ls.Words(gs, n, v, 0, 17n)) -> Ls.Words(gs, n, w, 0, 17n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} Tuple{+e, g0} l Tuple{y, more}:
      (has17(two, n, x, v, w, f, e, y), regs18(rest, two, n, v, w, f, g0, l, more))

def regs16(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Blanks(4n, gs), le: Li.Le(Nv.Wds.length(gs), 16n), a: Ls.Words(gs, n, v, 0, 16n)) -> Ls.Words(gs, n, w, 0, 16n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} Tuple{_, g0} l Tuple{y, more}:
      (has.low(two, n, x, v, w, 16n, f, {==}, {==}, {==}, {==}, y), regs17(rest, two, n, v, w, f, g0, l, more))

def regs15(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(1n, gs), le: Li.Le(Nv.Wds.length(gs), 17n), a: Ls.Words(gs, n, v, 0, 15n)) -> Ls.Words(gs, n, w, 0, 15n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 15n, f, {==}, {==}, {==}, {==}, y), regs16(rest, two, n, v, w, f, g0, l, more))

def regs14(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(2n, gs), le: Li.Le(Nv.Wds.length(gs), 18n), a: Ls.Words(gs, n, v, 0, 14n)) -> Ls.Words(gs, n, w, 0, 14n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 14n, f, {==}, {==}, {==}, {==}, y), regs15(rest, two, n, v, w, f, g0, l, more))

def regs13(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(3n, gs), le: Li.Le(Nv.Wds.length(gs), 19n), a: Ls.Words(gs, n, v, 0, 13n)) -> Ls.Words(gs, n, w, 0, 13n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 13n, f, {==}, {==}, {==}, {==}, y), regs14(rest, two, n, v, w, f, g0, l, more))

def regs12(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(4n, gs), le: Li.Le(Nv.Wds.length(gs), 20n), a: Ls.Words(gs, n, v, 0, 12n)) -> Ls.Words(gs, n, w, 0, 12n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 12n, f, {==}, {==}, {==}, {==}, y), regs13(rest, two, n, v, w, f, g0, l, more))

def regs11(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(5n, gs), le: Li.Le(Nv.Wds.length(gs), 21n), a: Ls.Words(gs, n, v, 0, 11n)) -> Ls.Words(gs, n, w, 0, 11n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 11n, f, {==}, {==}, {==}, {==}, y), regs12(rest, two, n, v, w, f, g0, l, more))

def regs10(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(6n, gs), le: Li.Le(Nv.Wds.length(gs), 22n), a: Ls.Words(gs, n, v, 0, 10n)) -> Ls.Words(gs, n, w, 0, 10n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 10n, f, {==}, {==}, {==}, {==}, y), regs11(rest, two, n, v, w, f, g0, l, more))

def regs9(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(7n, gs), le: Li.Le(Nv.Wds.length(gs), 23n), a: Ls.Words(gs, n, v, 0, 9n)) -> Ls.Words(gs, n, w, 0, 9n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 9n, f, {==}, {==}, {==}, {==}, y), regs10(rest, two, n, v, w, f, g0, l, more))

def regs8(gs: List<&2, Nt.Wd>, +two: Nat, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +f: Facts(two, v, w), g: Ls.Gap(8n, gs), le: Li.Le(Nv.Wds.length(gs), 24n), a: Ls.Words(gs, n, v, 0, 8n)) -> Ls.Words(gs, n, w, 0, 8n):
  match gs g le a:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} g0 l Tuple{y, more}:
      (has.low(two, n, x, v, w, 8n, f, {==}, {==}, {==}, {==}, y), regs9(rest, two, n, v, w, f, g0, l, more))

# The memory and the arrays
# -------------------------

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def few(+q: Nat, +l: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> {Nm.fits(Nms.n16(), q) == True{} : Bool}:
  Nl.f16(q, l)

def few.word(+q: Nat, +l: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> Yes(U32.is_lt(U32.from_nat(q), 65536)):
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(q), 65536), Nat.is_lt(U32.to_nat(U32.from_nat(q)), U32.to_nat(65536)), Na.lt.to(U32.from_nat(q), 65536)) : Yes(_)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, U321.to.from(q, Nm.fits.more(Nms.n16(), 16n, q, few(q, l)))) : Yes(Nat.is_lt(_, U32.to_nat(65536)))
  l

def up(+p1: U32, +q1: U32, +v: Mm.Buffers, +q: Nat, +l: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +sz: {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +a: N.Pages.are(v, 1, p1), +le: Yes(U32.is_le(p1, q1))) -> Gc.Le(q, U32.to_nat(q1)):
  Sc.pages.up(q, p1, q1, few(q, l), pages.same(v, 1, p1, U32.from_nat(q), a, (few.word(q, l), sz)), le)

def mid35(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w)) -> {Me.Read(w, 0, 35) == Me.Read(v, 0, 35) : Mu()}:
  (_, (_, (_, ((a, _), _)))) = f
  a

def mid37(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w)) -> {Me.Read(w, 0, 37) == Me.Read(v, 0, 37) : Mu()}:
  (_, (_, (_, ((_, (_, a)), _)))) = f
  a

def mid36(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w)) -> {Me.Read(w, 0, 36) == Me.Read(v, 0, 36) : Mu()}:
  (_, (_, (_, ((_, (a, _)), _)))) = f
  a

def word38(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, f: Facts(two, v, w)) -> {Me.Read(w, 0, 38) == Me.Read(v, 0, 38) : Mu()}:
  (_, (_, (_, (_, a)))) = f
  a

def counts.on(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +f: Facts(two, v, w), m: Memory(v, w), h: Ls.Counts(True{}, v, 1, Nms.n16(), p)) -> Ls.Counts(True{}, w, 1, Nms.n16(), p):
  (+g, _) = f
  (+p1, (+q1, ((+a, (+l1, +s1)), (+le, +r34)))) = m
  (+q, (+pq, (+lq, (+sz, ((+c1, +c2), (_, +c4)))))) = h
  (U32.to_nat(q1), (K.le.trans(p, q, U32.to_nat(q1), pq, up(p1, q1, v, q, lq, sz, a, le)), ((%Na.lt.to(q1, 65536) : Yes(_); l1), ((%Equal.sym(U32, U32.from_nat(U32.to_nat(q1)), q1, Na.from.to(q1)) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}; s1),
    ((keep.low(two, v, w, 32, U32.from_nat(p), g, {==}, {==}, c1), keep.low(two, v, w, 33, 0, g, {==}, {==}, c2)),
      ((%Equal.sym(U32, U32.from_nat(U32.to_nat(q1)), q1, Na.from.to(q1)) : {Me.Read(w, 0, 34) == Some{_} : Mu()}; r34), Equal.trans(Mu(), Me.Read(w, 0, 35), Me.Read(v, 0, 35), Some{0}, mid35(two, v, w, f), c4)))))))

def counts.arrays(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +p: Nat, +f: Facts(two, v, w), +s: Fo.Size.same(v, w, 2), h: Ls.Counts(True{}, v, 2, Nms.n18(), p)) -> Ls.Counts(True{}, w, 2, Nms.n18(), p):
  (+g, (+o, _)) = f
  (+q, (+pq, (+lq, (+sz, ((+c1, +c2), (+c3, +c4)))))) = h
  (q, (pq, (lq, (Equal.trans(Mu(), W.Size(w, 2), W.Size(v, 2), Some{U32.mul(U32.from_nat(q), 16384)}, s, sz),
    ((Equal.trans(Mu(), Me.Read(w, 0, 36), Me.Read(v, 0, 36), Some{U32.from_nat(p)}, mid36(two, v, w, f), c1), Equal.trans(Mu(), Me.Read(w, 0, 37), Me.Read(v, 0, 37), Some{0}, mid37(two, v, w, f), c2)),
      (Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Some{U32.from_nat(q)}, word38(two, v, w, f), c3), keep.high(two, v, w, 39, 0, g, o, {==}, c4)))))))

def cell.long(+n: Lr.Nums, +x: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +g: N.Longer(v, w, 2), h: Ls.Has(n, x, v, 2, i)) -> Ls.Has(n, x, w, 2, i):
  (+lo, (+hi, (r, (+a, +b)))) = h
  (lo, (hi, (r, (Sc.longer(2, v, w, g, Ls.At(i), lo, a), Sc.longer(2, v, w, g, U32.add(Ls.At(i), 1), hi, b)))))

def cells.long(xs: List<&2, Nt.Wd>, +n: Lr.Nums, +v: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +g: N.Longer(v, w, 2), h: Ls.Words(xs, n, v, 2, i)) -> Ls.Words(xs, n, w, 2, i):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, more}:
      (cell.long(n, x, v, w, i, g, a), cells.long(rest, n, v, w, 1n+i, g, more))

def zero.of(a: Mb(), b: Mb(), +k: Nat, e: {N.Buffer.all(b) == N.Buffer.all(a) : Maybe<&2, Mt.Tree<Word(Nms.n32())>>}, h: Ce.BufTreeZero(a, k)) -> Ce.BufTreeZero(b, k):
  match a b e h:
    case _ None{} _ _:
      Unit{}
    case None{} Some{Mm.Buffer{+n, +ws, +c}} +e0 _:
      K.none.some(Mt.Tree<Word(Nms.n32())>, Ce.BufTreeZero(Some{Mm.Buffer{n, ws, c}}, k), ws, Equal.sym(Maybe<&2, Mt.Tree<Word(Nms.n32())>>, Some{ws}, None{}, e0))
    case Some{Mm.Buffer{_, +xs, _}} Some{Mm.Buffer{_, +ws, _}} +e0 +h0:
      %K.some.inj(Mt.Tree<Word(Nms.n32())>, xs, ws, Equal.sym(Maybe<&2, Mt.Tree<Word(Nms.n32())>>, Some{ws}, Some{xs}, e0)) : Ce.TreeZero(_, Nms.n32(), 0n, 1n, k)
      h0

# The state
# ---------

def wide(+b: U32, +most: U32, +q: Nat, +v: Mm.Buffers, +e: {most == Md.Unasked() : U32}, +s: {W.Size(v, b) == Some{U32.mul(U32.from_nat(q), 16384)} : Mu()}, +l: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}) -> Gw.SizeBound(v, b, most):
  %Equal.sym(U32, most, Md.Unasked(), e) : Gw.SizeBound(v, b, _)
  (q, (s, (l, Mk.q.most(q, l))))

def wide.same(+b: U32, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +s: Fo.Size.same(v, w, b), h: Gw.SizeBound(v, b, most)) -> Gw.SizeBound(w, b, most):
  (+q, (e, r)) = h
  (q, (Equal.trans(Mu(), W.Size(w, b), W.Size(v, b), Some{U32.mul(U32.from_nat(q), 16384)}, s, e), r))

def wide.more(+most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +e: {most == Md.Unasked() : U32}, m: Memory(v, w)) -> Gw.SizeBound(w, 1, most):
  (_, (+q, ((_, (+l, +s)), _))) = m
  wide(1, most, U32.to_nat(q), w, e, (%Equal.sym(U32, U32.from_nat(U32.to_nat(q)), q, Na.from.to(q)) : {W.Size(w, 1) == Some{U32.mul(_, 16384)} : Mu()}; s), (%Na.lt.to(q, 65536) : Yes(_); l))

def one.of(+top: Nat, +v: Mm.Buffers, h: Lt.Slice(top, v)) -> One(Nat.double(top), v):
  h

def same38(+v: Mm.Buffers, +w: Mm.Buffers, h: Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38))) -> Fo.Word.same(v, w, 38):
  (_, b) = h
  b

def same2(+v: Mm.Buffers, +w: Mm.Buffers, h: Gc.And(Fo.Size.same(v, w, 2), Fo.Word.same(v, w, 38))) -> Fo.Size.same(v, w, 2):
  (a, _) = h
  a

def word34(+v: Mm.Buffers, +w: Mm.Buffers, m: Memory(v, w)) -> Hp.Ex(U32, q => S.Control.is(w, 34, q)):
  (_, (+q, (_, (_, r)))) = m
  (q, r)

def facts(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +o: One(two, v), +h: Move(two, v, w)) -> Facts(two, v, w):
  +p = puts.of(two, v, w, h)
  (p, (o, (word34(v, w, memory(two, v, w, h)), (keep.mid(two, v, w, p), same38(v, w, arrays(two, v, w, h))))))

def quiet(+two: Nat, +tw: U32, +v: Mm.Buffers, +w: Mm.Buffers, +h: Move(two, v, w), +l: N.Served.low(v, w), q: Lt.Quiet(tw, v)) -> Lt.Quiet(tw, w):
  (+a, +b) = l
  (_, (r1, (_, r4))) = q
  (zero(two, v, w, puts.of(two, v, w, h)), (Equal.trans(Mu(), Me.Read(w, 0, 1), Me.Read(v, 0, 1), Some{0}, a, r1), (b, Equal.trans(Mu(), Me.Read(w, 3, 4), Me.Read(v, 3, 4), Some{tw}, Sc.host.code(v, w, two, 4, puts.of(two, v, w, h)), r4))))

def arrays.on(+two: Nat, +n: Lr.Nums, +a: Nt.Wd, +v: Mm.Buffers, +w: Mm.Buffers, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, +f: Facts(two, v, w), +s: Fo.Size.same(v, w, 2), +l: N.Longer(v, w, 2), h: Ls.Arrays(a, n, v)) -> Ls.Arrays(a, n, w):
  (x, c) = h
  (cells.long(Nt.Flat.ws(a), n, v, w, 0n, l, x), Ls.counts.own(Lr.Nums.has_host(n), hh, w, 2, Nms.n18(), Nt.Flat.pages(a), counts.arrays(two, v, w, Nt.Flat.pages(a), f, s, Ls.counts.mine(Lr.Nums.has_host(n), hh, v, 2, Nms.n18(), Nt.Flat.pages(a), c))))

def state(+two: Nat, +n: Lr.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +p: Nat, +most: U32, +v: Mm.Buffers, +w: Mm.Buffers, +hh: {Lr.Nums.has_host(n) == True{} : Bool}, +e: {most == Md.Unasked() : U32}, +f: Facts(two, v, w), +h: Move(two, v, w),
  x: K.P2(K.P2(Ls.Words(gs, n, v, 0, 8n), K.P2(Ls.Words(ws, n, v, 1, 0n), K.P2(Ls.Counts(Lr.Nums.has_host(n), v, 1, Nms.n16(), p), Ls.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, v)))), K.P2(Ce.FlatZero(v, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
    K.P2(Gw.SizeBound(v, 1, most), K.P2(Gw.SizeBound(v, 2, most), K.P2(Li.Le(1n, p), Ls.Regs(gs))))))) ->
  K.P2(K.P2(Ls.Words(gs, n, w, 0, 8n), K.P2(Ls.Words(ws, n, w, 1, 0n), K.P2(Ls.Counts(Lr.Nums.has_host(n), w, 1, Nms.n16(), p), Ls.Arrays(Nt.Mem.get(ws, Nt.Flat.at()), n, w)))), K.P2(Ce.FlatZero(w, Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))),
    K.P2(Gw.SizeBound(w, 1, most), K.P2(Gw.SizeBound(w, 2, most), K.P2(Li.Le(1n, p), Ls.Regs(gs)))))):
  ((a, (b, (c, d))), (z, (_, (s2, (l1, (+le, +gp)))))) = x
  +g = puts.of(two, v, w, h)
  +s = same2(v, w, arrays(two, v, w, h))
  ((regs8(gs, two, n, v, w, f, gp, le, a), (Sc.words.long(ws, n, v, w, 0n, long(two, v, w, g), b),
      (Ls.counts.own(Lr.Nums.has_host(n), hh, w, 1, Nms.n16(), p, counts.on(two, v, w, p, f, memory(two, v, w, h), Ls.counts.mine(Lr.Nums.has_host(n), hh, v, 1, Nms.n16(), p, c))), arrays.on(two, n, Nt.Mem.get(ws, Nt.Flat.at()), v, w, hh, f, s, long2(two, v, w, g), d)))),
    (zero.of(Mm.Buffers.at(v, 2), Mm.Buffers.at(w, 2), Nat.double(Nv.Wds.length(Nt.Flat.ws(Nt.Mem.get(ws, Nt.Flat.at())))), stay(two, v, w, g), z),
      (wide.more(most, v, w, e, memory(two, v, w, h)), (wide.same(2, most, v, w, s, s2), (l1, (le, gp))))))

def one.still(+two: Nat, +v: Mm.Buffers, +w: Mm.Buffers, +h: Move(two, v, w), x: One(two, v)) -> One(two, w):
  (a, b) = x
  (Equal.trans(Mu(), W.Size(w, 0), W.Size(v, 0), Some{Gr.U(Sl.Slice.size(two))}, size0(two, v, w, puts.of(two, v, w, h)), a), b)

# LEMMA
def stands(+ev: I.Env, st: I.St, +v: Mm.Buffers, +w: Mm.Buffers, +hh: {Lr.Nums.has_host(I.Env.n(ev)) == True{} : Bool}, +e: {I.Env.most(ev) == Md.Unasked() : U32}, +h: Move(Nat.double(I.Env.top(ev)), v, w), x: Lt.Stands(ev, st, v)) -> Lt.Stands(ev, st, w):
  match st x:
    case I.St{+ws, +gs, +p} Tuple{+sl, Tuple{q, s}}:
      +two = Nat.double(I.Env.top(ev))
      (one.still(two, v, w, h, sl), (quiet(two, I.Env.two(ev), v, w, h, low(two, v, w, h), q), state(two, I.Env.n(ev), ws, gs, p, I.Env.most(ev), v, w, hh, e, facts(two, v, w, one.of(I.Env.top(ev), v, sl), h), h, s)))
