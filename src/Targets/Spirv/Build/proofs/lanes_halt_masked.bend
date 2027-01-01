# The memory of a stop, with any word in the places that it does not name
# =======================================================================
#
# A stop of the program starts from the places ps of the memory: the bottom frame, the checkpoint, the watched frames, the shown cells and those of the lane (Halted.spots of ./lanes_now.bend). The lanes that stop write the other
# ones until they are out of the way. So for a memory m of the first lane, Masked(m, ps, 0) has its words in the places ps, and elsewhere a word that says nothing (raw of no bytes). The word 1, which is the arrays, stays too.
#
#   get     LEMMA: a word of it
#   spots   LEMMA: it has the words of m in the places ps
#   words   LEMMA: a buffer that is as before in the places ps, and as long as before, has this memory

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_words.bend as Lw
import ./lanes_boots_act.bend as Ba
import ./lanes_rest_off_low.bend as Ol
import ./lanes_enter_control.bend as Ec

def Mu() -> Data:
  Maybe<&2, U32>

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Yes(+b: Bool) -> Data:
  {b == True{} : Bool}

# The memory
# ----------

# the word i is in one of the places
def Here(+a: Nat, n: Nat, +i: Nat) -> Bool:
  Nat.is_le(a, i) && Nat.is_le(1n+i, Nat.add(n, a))

def In(ps: Spots(), +i: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{Gc.Spot{+a, +n}, rest}:
      Here(a, n, i) || In(rest, i)

def Flat(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.flat{_, _}:
      True{}
    case _:
      False{}

def Mask(b: Bool, +w: Nt.Wd) -> Nt.Wd:
  Bool.pick(Nt.Wd, b || Flat(w), w, Nt.Wd.raw{Nil{}})

# m from the word i on
def Masked(m: Words(), +ps: Spots(), +i: Nat) -> Words():
  match m:
    case Nil{}:
      Nil{}
    case Con{+w, rest}:
      Con{Mask(In(ps, i), w), Masked(rest, ps, 1n+i)}

# A word of it
# ------------

def mask.raw(b: Bool) -> {Mask(b, Nt.Wd.raw{Nil{}}) == Nt.Wd.raw{Nil{}} : Nt.Wd}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mask.in(b: Bool, +w: Nt.Wd, e: Yes(b)) -> {Mask(b, w) == w : Nt.Wd}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Mask(False{}, w) == w : Nt.Wd}, e)

def mask.flat(b: Bool, +w: Nt.Wd, +e: Yes(Flat(w))) -> {Mask(b, w) == w : Nt.Wd}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Flat(w), True{}, e) : {Bool.pick(Nt.Wd, _, w, Nt.Wd.raw{Nil{}}) == w : Nt.Wd}
      {==}

# LEMMA
def get(m: Words(), +ps: Spots(), +i: Nat, j: Nat) -> {Nt.Mem.get(Masked(m, ps, i), j) == Mask(In(ps, Nat.add(j, i)), Nt.Mem.get(m, j)) : Nt.Wd}:
  match m j:
    case Nil{} +k:
      Equal.sym(Nt.Wd, Mask(In(ps, Nat.add(k, i)), Nt.Wd.raw{Nil{}}), Nt.Wd.raw{Nil{}}, mask.raw(In(ps, Nat.add(k, i))))
    case Con{_, _} 0n:
      {==}
    case Con{+w, rest} 1n+(+p):
      %K.add.succ(p, i) : {Nt.Mem.get(Masked(rest, ps, 1n+i), p) == Mask(In(ps, _), Nt.Mem.get(rest, p)) : Nt.Wd}
      get(rest, ps, 1n+i, p)

def get.in(+m: Words(), +ps: Spots(), +j: Nat, +h: Yes(In(ps, j))) -> {Nt.Mem.get(Masked(m, ps, 0n), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Masked(m, ps, 0n), j), Mask(In(ps, Nat.add(j, 0n)), Nt.Mem.get(m, j)), Nt.Mem.get(m, j), get(m, ps, 0n, j), mask.in(In(ps, Nat.add(j, 0n)), Nt.Mem.get(m, j), (%Equal.sym(Nat, Nat.add(j, 0n), j, K.add.zero(j)) : Yes(In(ps, _)); h)))

def get.flat(+m: Words(), +ps: Spots(), +j: Nat, +h: Yes(Flat(Nt.Mem.get(m, j)))) -> {Nt.Mem.get(Masked(m, ps, 0n), j) == Nt.Mem.get(m, j) : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Masked(m, ps, 0n), j), Mask(In(ps, Nat.add(j, 0n)), Nt.Mem.get(m, j)), Nt.Mem.get(m, j), get(m, ps, 0n, j), mask.flat(In(ps, Nat.add(j, 0n)), Nt.Mem.get(m, j), h))

# The places
# ----------

def or.left(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(False{} || b), h)

def or.right(a: Bool, +b: Bool, +h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or.of(a: Bool, +b: Bool, h: Yes(a || b)) -> Gc.Alt(Yes(a), Yes(b)):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

def has.in(ps: Spots(), +a: Nat, +n: Nat, +i: Nat, h: Gc.Spots.has(ps, a, n), +l: Gc.Le(a, i), +r: Gc.Le(1n+i, Nat.add(n, a))) -> Yes(In(ps, i)):
  match ps h:
    case Nil{} e:
      Empty.absurd(Yes(In(Nil{}, i)), e)
    case Con{Gc.Spot{+b, +m}, +rest} Inl{Tuple{+ea, +en}}:
      or.left(Here(b, m, i), In(rest, i), (%Equal.sym(Nat, b, a, ea) : Yes(Here(_, m, i)); %Equal.sym(Nat, m, n, en) : Yes(Here(a, _, i)); K.and.i(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)), l, r)))
    case Con{Gc.Spot{+b, +m}, +rest} Inr{g}:
      or.right(Here(b, m, i), In(rest, i), has.in(rest, a, n, i, g, l, r))

# k words in a place of ps
def part(k: Nat, +m: Words(), +ps: Spots(), +a: Nat, +n: Nat, +x: Nat, +h: Gc.Spots.has(ps, a, n), +l: Gc.Le(a, x), +r: Gc.Le(Nat.add(k, x), Nat.add(n, a))) -> {Hp.Mem.words(k, Masked(m, ps, 0n), x) == Hp.Mem.words(k, m, x) : Words()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +lo = {K.le.trans(1n+x, 1n+Nat.add(p, x), Nat.add(n, a), K.le.right(p, x), r) : Gc.Le(1n+x, Nat.add(n, a))}
      %Equal.sym(Nt.Wd, Nt.Mem.get(Masked(m, ps, 0n), x), Nt.Mem.get(m, x), get.in(m, ps, x, has.in(ps, a, n, x, h, l, lo))) : {Con{_, Hp.Mem.words(p, Masked(m, ps, 0n), 1n+x)} == Hp.Mem.words(1n+p, m, x) : Words()}
      Equal.cong(Words(), Words(), ws => Con{Nt.Mem.get(m, x), ws}, Hp.Mem.words(p, Masked(m, ps, 0n), 1n+x), Hp.Mem.words(p, m, 1n+x), part(p, m, ps, a, n, 1n+x, h, K.le.trans(a, x, 1n+x, l, K.le.right(1n, x)), (%Equal.sym(Nat, Nat.add(p, 1n+x), 1n+Nat.add(p, x), K.add.succ(p, x)) : Gc.Le(_, Nat.add(n, a)); r)))

# all of qs are in ps
def Sub(qs: Spots(), +ps: Spots()) -> Data:
  match qs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.Spots.has(ps, a, n), Sub(rest, ps))

def sub.more(qs: Spots(), +x: Gc.Spot, +ps: Spots(), h: Sub(qs, ps)) -> Sub(qs, Con{x, ps}):
  match qs x h:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Gc.Spot{+b, +m} Tuple{i, more}:
      (Inr{i}, sub.more(rest, Gc.Spot{b, m}, ps, more))

def sub.refl(ps: Spots()) -> Sub(ps, ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (Inl{({==}, {==})}, sub.more(rest, Gc.Spot{a, n}, rest, sub.refl(rest)))

def spots.of(qs: Spots(), +ps: Spots(), +m: Words(), h: Sub(qs, ps)) -> Hp.Spots.same(qs, m, Masked(m, ps, 0n)):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{i, more}:
      (part(n, m, ps, a, n, a, i, K.le.refl(a), K.le.refl(Nat.add(n, a))), spots.of(rest, ps, m, more))

# LEMMA
def spots(+ps: Spots(), +m: Words()) -> Hp.Spots.same(ps, m, Masked(m, ps, 0n)):
  spots.of(ps, ps, m, sub.refl(ps))

# The arrays
# ----------

def Same(+v: Nt.Wd, +w: Nt.Wd) -> Data:
  Gc.And({Nt.Flat.ws(v) == Nt.Flat.ws(w) : Words()}, {Nt.Flat.pages(v) == Nt.Flat.pages(w) : Nat})

def same.at(w: Nt.Wd) -> Same(Mask(False{}, w), w):
  match w:
    case Nt.Wd.flat{_, _}:
      ({==}, {==})
    case Nt.Wd.ptr{_, _, _, _}:
      ({==}, {==})
    case Nt.Wd.ctor{_}:
      ({==}, {==})
    case Nt.Wd.odd{_}:
      ({==}, {==})
    case Nt.Wd.lab{_}:
      ({==}, {==})
    case Nt.Wd.rfl{}:
      ({==}, {==})
    case Nt.Wd.opq{}:
      ({==}, {==})
    case Nt.Wd.nil{}:
      ({==}, {==})
    case Nt.Wd.nat{_}:
      ({==}, {==})
    case Nt.Wd.word{_, _}:
      ({==}, {==})
    case Nt.Wd.u32{_}:
      ({==}, {==})
    case Nt.Wd.fun{_}:
      ({==}, {==})
    case Nt.Wd.exp{_}:
      ({==}, {==})
    case Nt.Wd.none{}:
      ({==}, {==})
    case Nt.Wd.hdr{_, _}:
      ({==}, {==})
    case Nt.Wd.fwd{_}:
      ({==}, {==})
    case Nt.Wd.adr{_}:
      ({==}, {==})
    case Nt.Wd.num{_}:
      ({==}, {==})
    case Nt.Wd.arr{_, _, _, _}:
      ({==}, {==})
    case Nt.Wd.slot{_, _}:
      ({==}, {==})
    case Nt.Wd.raw{_}:
      ({==}, {==})

def same.mask(b: Bool, +w: Nt.Wd) -> Same(Mask(b, w), w):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      same.at(w)

# LEMMA: the word 1 says the same of the arrays
def arrays(+m: Words(), +ps: Spots()) -> Same(Nt.Mem.get(Masked(m, ps, 0n), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at())):
  %Equal.sym(Nt.Wd, Nt.Mem.get(Masked(m, ps, 0n), 1n), Mask(In(ps, 1n), Nt.Mem.get(m, 1n)), get(m, ps, 0n, 1n)) : Same(_, Nt.Mem.get(m, Nt.Flat.at()))
  same.mask(In(ps, 1n), Nt.Mem.get(m, 1n))

def flat.is(+v: Nt.Wd, +w: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, s: Same(v, w), h: A.Flat.is(w, ds, max)) -> A.Flat.is(v, ds, max):
  (+ew, +ep) = s
  %Equal.sym(Words(), Nt.Flat.ws(v), Nt.Flat.ws(w), ew) : Gc.And(A.Dir.in(ds, _), Gc.And(A.Marks.at(ds, _), Gc.And(Gc.Alt(Gc.And(A.Is(_, 1n, Nt.Wd.num{0n}), {Nt.Flat.pages(v) == 1n : Nat}), A.Is(_, 1n, Nt.Wd.num{A.Flat.end(v)})), Gc.And(Gc.Le(A.Dir.end(ds), A.Flat.end(v)), Gc.And(Gc.Le(1n, Nt.Flat.pages(v)), Gc.Le(Nt.Flat.pages(v), max))))))
  %Equal.sym(Nat, Nt.Flat.pages(v), Nt.Flat.pages(w), ep) : Gc.And(A.Dir.in(ds, Nt.Flat.ws(w)), Gc.And(A.Marks.at(ds, Nt.Flat.ws(w)), Gc.And(Gc.Alt(Gc.And(A.Is(Nt.Flat.ws(w), 1n, Nt.Wd.num{0n}), {_ == 1n : Nat}), A.Is(Nt.Flat.ws(w), 1n, Nt.Wd.num{Nat.mul(_, Nt.Page.words())})), Gc.And(Gc.Le(A.Dir.end(ds), Nat.mul(_, Nt.Page.words())), Gc.And(Gc.Le(1n, _), Gc.Le(_, max))))))
  h

# The buffer
# ----------

# the two words there
def Two(+v: Mm.Buffers, +i: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => W.Holds(v, 1, Ls.At(i), lo, hi)>>

def raw(+n: Lr.Nums, +v: Mm.Buffers, +i: Nat, h: Two(v, i)) -> Ls.Has(n, Nt.Wd.raw{Nil{}}, v, 1, i):
  (+lo, (+hi, w)) = h
  (lo, (hi, (Unit{}, w)))

def has.flat(w: Nt.Wd, +n: Lr.Nums, +v: Mm.Buffers, +i: Nat, e: Yes(Flat(w)), h: Two(v, i)) -> Ls.Has(n, w, v, 1, i):
  match w e:
    case Nt.Wd.flat{_, _} _:
      (+lo, (+hi, r)) = h
      (lo, (hi, (Unit{}, r)))
    case Nt.Wd.ptr{+a, +b, +c, +d} e:
      K.ff(Ls.Has(n, Nt.Wd.ptr{a, b, c, d}, v, 1, i), e)
    case Nt.Wd.ctor{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.ctor{a}, v, 1, i), e)
    case Nt.Wd.odd{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.odd{a}, v, 1, i), e)
    case Nt.Wd.lab{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.lab{a}, v, 1, i), e)
    case Nt.Wd.rfl{} e:
      K.ff(Ls.Has(n, Nt.Wd.rfl{}, v, 1, i), e)
    case Nt.Wd.opq{} e:
      K.ff(Ls.Has(n, Nt.Wd.opq{}, v, 1, i), e)
    case Nt.Wd.nil{} e:
      K.ff(Ls.Has(n, Nt.Wd.nil{}, v, 1, i), e)
    case Nt.Wd.nat{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.nat{a}, v, 1, i), e)
    case Nt.Wd.word{+a, +b} e:
      K.ff(Ls.Has(n, Nt.Wd.word{a, b}, v, 1, i), e)
    case Nt.Wd.u32{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.u32{a}, v, 1, i), e)
    case Nt.Wd.fun{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.fun{a}, v, 1, i), e)
    case Nt.Wd.exp{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.exp{a}, v, 1, i), e)
    case Nt.Wd.none{} e:
      K.ff(Ls.Has(n, Nt.Wd.none{}, v, 1, i), e)
    case Nt.Wd.hdr{+a, +b} e:
      K.ff(Ls.Has(n, Nt.Wd.hdr{a, b}, v, 1, i), e)
    case Nt.Wd.fwd{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.fwd{a}, v, 1, i), e)
    case Nt.Wd.adr{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.adr{a}, v, 1, i), e)
    case Nt.Wd.num{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.num{a}, v, 1, i), e)
    case Nt.Wd.arr{+a, +b, +c, +d} e:
      K.ff(Ls.Has(n, Nt.Wd.arr{a, b, c, d}, v, 1, i), e)
    case Nt.Wd.slot{+a, +b} e:
      K.ff(Ls.Has(n, Nt.Wd.slot{a, b}, v, 1, i), e)
    case Nt.Wd.raw{+a} e:
      K.ff(Ls.Has(n, Nt.Wd.raw{a}, v, 1, i), e)

# a word that is there stays there: no buffer grows or shrinks
def moved.of(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +ew: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Sigma<&2, &2, U32, n => K.P2({W.Size(u, 1) == Some{n} : Mu()}, {Bool.and(U32.is_lt(j, 1073741824), U32.is_lt(j, n)) == True{} : Bool})>) -> Sigma<&2, &2, U32, x => {Me.Read(w, 1, j) == Some{x} : Mu()}>:
  (+n, (+s, +l)) = h
  Ba.some.in(Mm.Buffers.at(w, 1), j, (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(u, 1), Some{n}, ew, s), l)))

def moved(+u: Mm.Buffers, +w: Mm.Buffers, +j: U32, +x: U32, +ew: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, e: {Me.Read(u, 1, j) == Some{x} : Mu()}) -> Sigma<&2, &2, U32, y => {Me.Read(w, 1, j) == Some{y} : Mu()}>:
  moved.of(u, w, j, ew, Ba.in.some(Mm.Buffers.at(u, 1), j, x, e))

def two.of(+w: Mm.Buffers, +i: Nat, a: Sigma<&2, &2, U32, y => {Me.Read(w, 1, Ls.At(i)) == Some{y} : Mu()}>, b: Sigma<&2, &2, U32, y => {Me.Read(w, 1, U32.add(Ls.At(i), 1)) == Some{y} : Mu()}>) -> Two(w, i):
  (+x, ex) = a
  (+y, ey) = b
  (x, (y, (ex, ey)))

def two(+n: Lr.Nums, +w0: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +ew: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Ls.Has(n, w0, u, 1, i)) -> Two(w, i):
  (+lo, (+hi, (_, (a, b)))) = h
  two.of(w, i, moved(u, w, Ls.At(i), lo, ew, a), moved(u, w, U32.add(Ls.At(i), 1), hi, ew, b))

def in.if(c: Bool, +a: Nat, +n: Nat, +rest: Spots(), +i: Nat, e: {Here(a, n, i) == c : Bool}, h: Yes(c || In(rest, i)), ih: Yes(In(rest, i)) -> S.In(rest, i, 1n)) -> S.In(Con{Gc.Spot{a, n}, rest}, i, 1n):
  match c e:
    case True{} +e0:
      Inl{(K.and.l(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)), e0), K.and.r(Nat.is_le(a, i), Nat.is_le(1n+i, Nat.add(n, a)), e0))}
    case False{} _:
      Inr{ih(h)}

def in.of(ps: Spots(), +i: Nat, h: Yes(In(ps, i))) -> S.In(ps, i, 1n):
  match ps:
    case Nil{}:
      K.ff(S.In(Nil{}, i, 1n), h)
    case Con{Gc.Spot{+a, +n}, +rest}:
      in.if(Here(a, n, i), a, n, rest, i, {==}, h, g => in.of(rest, i, g))

def kept.of(+n: Lr.Nums, +w0: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, b: S.Words.both(2n, u, 1, Nat.double(i), w, 1, Nat.double(i)), h: Ls.Has(n, w0, u, 1, i)) -> Ls.Has(n, w0, w, 1, i):
  (+e1, (+e0, _)) = b
  (+lo, (+hi, (r, (a, d)))) = h
  (lo, (hi, (r, (Equal.trans(Mu(), Me.Read(w, 1, Ls.At(i)), Me.Read(u, 1, Ls.At(i)), Some{lo}, (%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(w, 1, _) == Me.Read(u, 1, _) : Mu()}; %K.add.zero(Nat.double(i)) : {Me.Read(w, 1, Gr.U(_)) == Me.Read(u, 1, Gr.U(_)) : Mu()}; Equal.sym(Mu(), Me.Read(u, 1, Gr.U(Nat.add(Nat.double(i), 0n))), Me.Read(w, 1, Gr.U(Nat.add(Nat.double(i), 0n))), e0)), a),
    Equal.trans(Mu(), Me.Read(w, 1, U32.add(Ls.At(i), 1)), Me.Read(u, 1, U32.add(Ls.At(i), 1)), Some{hi}, (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), Ec.one(i)) : {Me.Read(w, 1, _) == Me.Read(u, 1, _) : Mu()}; %K.add.comm(Nat.double(i), 1n) : {Me.Read(w, 1, Gr.U(_)) == Me.Read(u, 1, Gr.U(_)) : Mu()}; Equal.sym(Mu(), Me.Read(u, 1, Gr.U(Nat.add(Nat.double(i), 1n))), Me.Read(w, 1, Gr.U(Nat.add(Nat.double(i), 1n))), e1)), d)))))

# a word in the places ps
def kept(+n: Lr.Nums, +w0: Nt.Wd, +ps: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +b: Se.Spots.both(ps, u, w), +e: Yes(In(ps, i)), h: Ls.Has(n, w0, u, 1, i)) -> Ls.Has(n, w0, w, 1, i):
  kept.of(n, w0, u, w, i, {Ol.in.both(ps, i, 1n, u, w, in.of(ps, i, e), b) : S.Words.both(2n, u, 1, Nat.double(i), w, 1, Nat.double(i))}, h)

def word.if(c: Bool, f: Bool, +n: Lr.Nums, +w0: Nt.Wd, +ps: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +b: Se.Spots.both(ps, u, w), +ew: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, ec: {In(ps, i) == c : Bool}, ef: {Flat(w0) == f : Bool}, +h: Ls.Has(n, w0, u, 1, i)) -> Ls.Has(n, Bool.pick(Nt.Wd, c || f, w0, Nt.Wd.raw{Nil{}}), w, 1, i):
  match c f ec ef:
    case True{} _ e _:
      kept(n, w0, ps, u, w, i, b, e, h)
    case False{} True{} _ e:
      has.flat(w0, n, w, i, e, two(n, w0, u, w, i, ew, h))
    case False{} False{} _ _:
      raw(n, w, i, two(n, w0, u, w, i, ew, h))

# LEMMA
def words(m: Words(), +n: Lr.Nums, +ps: Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +b: Se.Spots.both(ps, u, w), +ew: {W.Size(w, 1) == W.Size(u, 1) : Mu()}, h: Ls.Words(m, n, u, 1, i)) -> Ls.Words(Masked(m, ps, i), n, w, 1, i):
  match m h:
    case Nil{} _:
      Unit{}
    case Con{+w0, rest} Tuple{a, more}:
      (word.if(In(ps, i), Flat(w0), n, w0, ps, u, w, i, b, ew, {==}, {==}, a), words(rest, n, ps, u, w, 1n+i, b, ew, more))
