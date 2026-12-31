# The words that a step of the end of a lane leaves
# =================================================
#
# The code half of End.law (lanes_lane.bend). The end of a lane is a row of steps, and each one writes some words behind the machine of its own slice. But says it: xs are the numbers of the words that the step may write,
# and each other word of the 64 slices is as before. So the steps join, and at the end But is Near of ./lanes_still.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_still.bend as Q

# The text
# --------

def Nats() -> Data:
  List<&2, Nat>

def Word.but(+b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Q.Has(xs, Nat.sub(p, links))), {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>})

def Slice.but(n: Nat, +b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Word.but(b, xs, links, start, bs, cs, p), Slice.but(p, b, xs, links, start, bs, cs))

def Slices.but(k: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++i:
      Gc.And(Slice.but(Sl.Slice.size(two), Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs), Slices.but(i, l, xs, two, bs, cs))

# The lane l wrote only words of xs
def But(+l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Slices.but(64n, l, xs, two, bs, cs)

# Steps join
# ----------

def All.in(xs: Nats(), +ys: Nats()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Q.Has(ys, x) && All.in(rest, ys)

def has.if(q: Bool, +n: Nat, +x: Nat, +rest: Nats(), +ys: Nats(), +e: {Nat.is_eq(n, x) == q : Bool}, h: S.Yes(q || Q.Has(rest, n)), +a: S.Yes(Q.Has(ys, x) && All.in(rest, ys)), next: S.Yes(Q.Has(rest, n)) -> S.Yes(Q.Has(ys, n))) -> S.Yes(Q.Has(ys, n)):
  match q:
    case True{}:
      %Equal.sym(Nat, n, x, K.eq.nat(n, x, e)) : S.Yes(Q.Has(ys, _))
      K.and.l(Q.Has(ys, x), All.in(rest, ys), a)
    case False{}:
      next(h)

def has.in(xs: Nats(), +ys: Nats(), +n: Nat, h: S.Yes(Q.Has(xs, n)), +a: S.Yes(All.in(xs, ys))) -> S.Yes(Q.Has(ys, n)):
  match xs:
    case Nil{}:
      K.ff(S.Yes(Q.Has(ys, n)), h)
    case Con{+x, +rest}:
      has.if(Nat.is_eq(n, x), n, x, rest, ys, {==}, h, a, g => has.in(rest, ys, n, g, K.and.r(Q.Has(ys, x), All.in(rest, ys), a)))

def both.in(b: Bool, +xs: Nats(), +ys: Nats(), +n: Nat, h: S.Yes(b && Q.Has(xs, n)), +a: S.Yes(All.in(xs, ys))) -> S.Yes(b && Q.Has(ys, n)):
  match b:
    case True{}:
      has.in(xs, ys, n, h, a)
    case False{}:
      h

def word.join(+b: Bool, +xs: Nats(), +ys: Nats(), +zs: Nats(), +links: Nat, +start: U32, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hx: S.Yes(All.in(xs, zs)), +hy: S.Yes(All.in(ys, zs)), a: Word.but(b, xs, links, start, as, bs, p), c: Word.but(b, ys, links, start, bs, cs, p)) -> Word.but(b, zs, links, start, as, cs, p):
  match a c:
    case Inl{e} _:
      Inl{both.in(b, xs, zs, Nat.sub(p, links), e, hx)}
    case Inr{_} Inl{e}:
      Inl{both.in(b, ys, zs, Nat.sub(p, links), e, hy)}
    case Inr{e} Inr{f}:
      +j = {U32.add(start, Gr.U(p)) : U32}
      Inr{Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Me.Read(as, 0, j), f, e)}

def slice.join(n: Nat, +b: Bool, +xs: Nats(), +ys: Nats(), +zs: Nats(), +links: Nat, +start: U32, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hx: S.Yes(All.in(xs, zs)), +hy: S.Yes(All.in(ys, zs)), a: Slice.but(n, b, xs, links, start, as, bs), c: Slice.but(n, b, ys, links, start, bs, cs)) -> Slice.but(n, b, zs, links, start, as, cs):
  match n a c:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{a1, a2} Tuple{c1, c2}:
      (word.join(b, xs, ys, zs, links, start, as, bs, cs, p, hx, hy, a1, c1), slice.join(p, b, xs, ys, zs, links, start, as, bs, cs, hx, hy, a2, c2))

def slices.join(k: Nat, +l: Nat, +xs: Nats(), +ys: Nats(), +zs: Nats(), +two: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hx: S.Yes(All.in(xs, zs)), +hy: S.Yes(All.in(ys, zs)), a: Slices.but(k, l, xs, two, as, bs), c: Slices.but(k, l, ys, two, bs, cs)) -> Slices.but(k, l, zs, two, as, cs):
  match k a c:
    case 0n _ _:
      Unit{}
    case 1n++i Tuple{a1, a2} Tuple{c1, c2}:
      (slice.join(Sl.Slice.size(two), Nat.is_eq(i, l), xs, ys, zs, Sl.Slice.links(two), Sw.At(i, two), as, bs, cs, hx, hy, a1, c1), slices.join(i, l, xs, ys, zs, two, as, bs, cs, hx, hy, a2, c2))

# first the words xs, then the words ys
def join(+l: Nat, +xs: Nats(), +ys: Nats(), +zs: Nats(), +two: Nat, +as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +hx: S.Yes(All.in(xs, zs)), +hy: S.Yes(All.in(ys, zs)), a: But(l, xs, two, as, bs), c: But(l, ys, two, bs, cs)) -> But(l, zs, two, as, cs):
  slices.join(64n, l, xs, ys, zs, two, as, bs, cs, hx, hy, a, c)

# The other way
# -------------

def word.back(+b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, a: Word.but(b, xs, links, start, bs, cs, p)) -> Word.but(b, xs, links, start, cs, bs, p):
  match a:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      +j = {U32.add(start, Gr.U(p)) : U32}
      Inr{Equal.sym(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), e)}

def slice.back(n: Nat, +b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Slice.but(n, b, xs, links, start, bs, cs)) -> Slice.but(n, b, xs, links, start, cs, bs):
  match n a:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a1, a2}:
      (word.back(b, xs, links, start, bs, cs, p, a1), slice.back(p, b, xs, links, start, bs, cs, a2))

def slices.back(k: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, a: Slices.but(k, l, xs, two, bs, cs)) -> Slices.but(k, l, xs, two, cs, bs):
  match k a:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a1, a2}:
      (slice.back(Sl.Slice.size(two), Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs, a1), slices.back(i, l, xs, two, bs, cs, a2))

def back(+l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, a: But(l, xs, two, bs, cs)) -> But(l, xs, two, cs, bs):
  slices.back(64n, l, xs, two, bs, cs, a)

# One word
# --------

def slice.if(q: Bool, +n: Nat, +p: Nat, +b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Nat.is_eq(p, n) == q : Bool}, +h: {Nat.is_lt(p, 1n+n) == True{} : Bool}, +x: Word.but(b, xs, links, start, bs, cs, n), next: {Nat.is_lt(p, n) == True{} : Bool} -> Word.but(b, xs, links, start, bs, cs, p)) -> Word.but(b, xs, links, start, bs, cs, p):
  match q:
    case True{}:
      %Equal.sym(Nat, p, n, K.eq.nat(p, n, e)) : Word.but(b, xs, links, start, bs, cs, _)
      x
    case False{}:
      next(K.lt.before(p, n, h, e))

def slice.at(n: Nat, +p: Nat, +b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Nat.is_lt(p, n) == True{} : Bool}, w: Slice.but(n, b, xs, links, start, bs, cs)) -> Word.but(b, xs, links, start, bs, cs, p):
  match n w:
    case 0n _:
      K.lt.zero((Word.but(b, xs, links, start, bs, cs, p)), p, h)
    case 1n++n Tuple{+x, +rest}:
      slice.if(Nat.is_eq(p, n), n, p, b, xs, links, start, bs, cs, {==}, h, x, g => slice.at(n, p, b, xs, links, start, bs, cs, g, rest))

def Lane.but(+i: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Slice.but(Sl.Slice.size(two), Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs)

def slices.if(q: Bool, +k: Nat, +i: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: {Nat.is_eq(i, k) == q : Bool}, +h: {Nat.is_lt(i, 1n+k) == True{} : Bool}, +x: Lane.but(k, l, xs, two, bs, cs), next: {Nat.is_lt(i, k) == True{} : Bool} -> Lane.but(i, l, xs, two, bs, cs)) -> Lane.but(i, l, xs, two, bs, cs):
  match q:
    case True{}:
      %Equal.sym(Nat, i, k, K.eq.nat(i, k, e)) : Lane.but(_, l, xs, two, bs, cs)
      x
    case False{}:
      next(K.lt.before(i, k, h, e))

def slices.at(k: Nat, +i: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: {Nat.is_lt(i, k) == True{} : Bool}, w: Slices.but(k, l, xs, two, bs, cs)) -> Lane.but(i, l, xs, two, bs, cs):
  match k w:
    case 0n _:
      K.lt.zero((Lane.but(i, l, xs, two, bs, cs)), i, h)
    case 1n++k Tuple{+x, +rest}:
      slices.if(Nat.is_eq(i, k), k, i, l, xs, two, bs, cs, {==}, h, x, g => slices.at(k, i, l, xs, two, bs, cs, g, rest))

def word.same(+b: Bool, +xs: Nats(), +links: Nat, +start: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +nl: {b && Q.Has(xs, Nat.sub(p, links)) == False{} : Bool}, h: Word.but(b, xs, links, start, bs, cs, p)) -> {Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      K.ff(({Me.Read(cs, 0, U32.add(start, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>}), (%nl : {_ == True{} : Bool}; e))
    case Inr{e}:
      e

# the word p of the slice i is as before
def same(+i: Nat, +l: Nat, +xs: Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hp: {Nat.is_lt(p, Sl.Slice.size(two)) == True{} : Bool}, +nl: {Nat.is_eq(i, l) && Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))) == False{} : Bool}, h: But(l, xs, two, bs, cs)) -> {Me.Read(cs, 0, U32.add(Sw.At(i, two), Gr.U(p))) == Me.Read(bs, 0, U32.add(Sw.At(i, two), Gr.U(p))) : Maybe<&2, U32>}:
  word.same(Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs, p, nl, slice.at(Sl.Slice.size(two), p, Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs, hp, slices.at(64n, i, l, xs, two, bs, cs, hi, h)))

# Two words at one place are one word
# -----------------------------------

def never(a: Nat) -> {Nat.is_le(1n+a, a) == False{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+a:
      never(a)

def place.zero(+z: Nat, +i: Nat, +a: Nat, +p: Nat, +ha: Gc.Le(1n+a, z), e: {a == Nat.add(Nat.add(z, Nat.mul(i, z)), p) : Nat}) -> Empty:
  +m = Nat.add(Nat.mul(i, z), p)
  +le = {(%Equal.sym(Nat, a, Nat.add(z, m), Equal.trans(Nat, a, Nat.add(Nat.add(z, Nat.mul(i, z)), p), Nat.add(z, m), e, K.add.assoc(z, Nat.mul(i, z), p))) : Gc.Le(z, _); K.le.add(z, m)) : Gc.Le(z, a)}
  K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_le(1n+a, a), True{}, Equal.sym(Bool, Nat.is_le(1n+a, a), False{}, never(a)), K.le.trans(1n+a, z, a, ha, le)))

def left(+z: Nat, +a: Nat, +b: Nat, e: {Nat.add(z, a) == Nat.add(z, b) : Nat}) -> {a == b : Nat}:
  Li.cancel(z, a, b, Equal.trans(Nat, Nat.add(a, z), Nat.add(z, a), Nat.add(b, z), K.add.comm(a, z), Equal.trans(Nat, Nat.add(z, a), Nat.add(z, b), Nat.add(b, z), e, K.add.comm(z, b))))

def Placed(+l: Nat, +i: Nat, +a: Nat, +p: Nat) -> Data:
  Gc.And({l == i : Nat}, {a == p : Nat})

def placed.succ(+l: Nat, +i: Nat, +a: Nat, +p: Nat, h: Placed(l, i, a, p)) -> Placed(1n+l, 1n+i, a, p):
  match h:
    case Tuple{e, f}:
      (Equal.cong(Nat, Nat, x => 1n+x, l, i, e), f)

def place(l: Nat, i: Nat, +z: Nat, +a: Nat, +p: Nat, +ha: Gc.Le(1n+a, z), +hp: Gc.Le(1n+p, z), e: {Nat.add(Nat.mul(l, z), a) == Nat.add(Nat.mul(i, z), p) : Nat}) -> Placed(l, i, a, p):
  match l i:
    case 0n 0n:
      ({==}, e)
    case 0n 1n++i:
      Empty.absurd(Placed(0n, 1n+i, a, p), place.zero(z, i, a, p, ha, e))
    case 1n++l 0n:
      Empty.absurd(Placed(1n+l, 0n, a, p), place.zero(z, l, p, a, hp, Equal.sym(Nat, Nat.add(Nat.add(z, Nat.mul(l, z)), a), p, e)))
    case 1n++l 1n++i:
      +m = Nat.mul(l, z)
      +k = Nat.mul(i, z)
      placed.succ(l, i, a, p, place(l, i, z, a, p, ha, hp, left(z, Nat.add(m, a), Nat.add(k, p), Equal.trans(Nat, Nat.add(z, Nat.add(m, a)), Nat.add(Nat.add(z, m), a), Nat.add(z, Nat.add(k, p)), Equal.sym(Nat, Nat.add(Nat.add(z, m), a), Nat.add(z, Nat.add(m, a)), K.add.assoc(z, m, a)),
        Equal.trans(Nat, Nat.add(Nat.add(z, m), a), Nat.add(Nat.add(z, k), p), Nat.add(z, Nat.add(k, p)), e, K.add.assoc(z, k, p))))))

# 32 bits hold all words of the slices
def All.fits(+two: Nat) -> Data:
  S.Yes(Nu.fits(Nm.n32(), Nat.mul(64n, Sl.Slice.size(two))))

def mul.le(a: Nat, b: Nat, +z: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, z), Nat.mul(b, z)):
  match a b h:
    case 0n +b _:
      K.le.of_zero(Nat.mul(b, z))
    case 1n+a 0n h:
      K.ff((Gc.Le(Nat.mul(1n+a, z), Nat.mul(0n, z))), h)
    case 1n++a 1n++b h:
      K.le.mono(z, Nat.mul(a, z), Nat.mul(b, z), mul.le(a, b, z, h))

def below(+i: Nat, +z: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, z)) -> Gc.Le(Nat.add(Nat.mul(i, z), p), Nat.mul(64n, z)):
  +m = Nat.mul(i, z)
  K.le.trans(Nat.add(m, p), Nat.add(m, z), Nat.mul(64n, z), K.le.mono(m, p, z, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hp)), (%K.add.comm(z, m) : Gc.Le(_, Nat.mul(64n, z)); mul.le(1n+i, 64n, z, hi)))

def under(+i: Nat, +z: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, z)) -> Gc.Le(1n+Nat.add(Nat.mul(i, z), p), Nat.mul(64n, z)):
  +m = Nat.mul(i, z)
  %K.add.succ(m, p) : Gc.Le(_, Nat.mul(64n, z))
  K.le.trans(Nat.add(m, 1n+p), Nat.add(m, z), Nat.mul(64n, z), K.le.mono(m, 1n+p, z, hp), (%K.add.comm(z, m) : Gc.Le(_, Nat.mul(64n, z)); mul.le(1n+i, 64n, z, hi)))

def number(+i: Nat, +two: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: All.fits(two)) -> {U32.to_nat(U32.add(Sw.At(i, two), Gr.U(p))) == Nat.add(Nat.mul(i, Sl.Slice.size(two)), p) : Nat}:
  +z = Sl.Slice.size(two)
  +n = {Nat.add(Nat.mul(i, z), p) : Nat}
  %Gr.nat(Nat.mul(i, z), p) : {U32.to_nat(_) == n : Nat}
  Fn.to(n, Nu.fits.le(Nm.n32(), n, Nat.mul(64n, z), below(i, z, p, hi, hp), f))

# the word q behind the machine of the lane l is the word p of the slice i
def found(+l: Nat, +i: Nat, +two: Nat, +q: Nat, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 64n), +hq: Gc.Le(1n+q, 128n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: All.fits(two), e: {U32.add(Sw.At(i, two), Gr.U(p)) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), q))) : U32}) -> Placed(l, i, Nat.add(Sl.Slice.links(two), q), p):
  +z = Sl.Slice.size(two)
  +a = {Nat.add(Sl.Slice.links(two), q) : Nat}
  +ha = {Sl.link.word(two, q, hq) : Gc.Le(1n+a, z)}
  +j = {U32.add(Sw.At(i, two), Gr.U(p)) : U32}
  +k = {U32.add(Sw.At(l, two), Gr.U(a)) : U32}
  +e1 = {Equal.trans(U32, j, Gr.U(Nat.add(Nat.mul(l, z), a)), k, e, Gr.nat(Nat.mul(l, z), a)) : {j == k : U32}}
  place(l, i, z, a, p, ha, hp, Equal.trans(Nat, Nat.add(Nat.mul(l, z), a), U32.to_nat(k), Nat.add(Nat.mul(i, z), p), Equal.sym(Nat, U32.to_nat(k), Nat.add(Nat.mul(l, z), a), number(l, two, a, hl, ha, f)),
    Equal.trans(Nat, U32.to_nat(k), U32.to_nat(j), Nat.add(Nat.mul(i, z), p), Equal.cong(U32, Nat, x => U32.to_nat(x), k, j, Equal.sym(U32, j, k, e1)), number(i, two, p, hi, hp, f))))

# A word is one of a list, or none
# --------------------------------

# the words behind the machine, as cells of the areas; what they hold does not count
def Marks(xs: Nats()) -> V.Cells():
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{V.Cell{1n, Gr.U(x), Ar.Num{0}}, Marks(rest)}

def Low(xs: Nats()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Nat.is_le(1n+x, 128n) && Low(rest)

def Hit(+b: Bool, +xs: Nats(), +links: Nat, +rs: Ar.Areas(), +s: U32, +j: U32, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Q.Has(xs, Nat.sub(p, links))), R.Miss(Marks(xs), rs, s, 0, j))

def hit.one(+l: Nat, +i: Nat, +two: Nat, +q: Nat, +p: Nat, +rest: Nats(), h: Placed(l, i, Nat.add(Sl.Slice.links(two), q), p)) -> S.Yes(Nat.is_eq(i, l) && Q.Has(Con{q, rest}, Nat.sub(p, Sl.Slice.links(two)))):
  match h:
    case Tuple{e, f}:
      +z = Sl.Slice.links(two)
      %e : S.Yes(Nat.is_eq(_, l) && Q.Has(Con{q, rest}, Nat.sub(p, z)))
      %f : S.Yes(Nat.is_eq(l, l) && Q.Has(Con{q, rest}, Nat.sub(_, z)))
      %Equal.sym(Nat, Nat.sub(Nat.add(z, q), z), q, K.sub.add(z, q)) : S.Yes(Nat.is_eq(l, l) && Q.Has(Con{q, rest}, _))
      K.and.i(Nat.is_eq(l, l), Q.Has(Con{q, rest}, q), K.eq.refl(l), (%Equal.sym(Bool, Nat.is_eq(q, q), True{}, K.eq.refl(q)) : S.Yes(_ || Q.Has(rest, q)); {==}))

def hit.more(b: Bool, +q: Nat, +rest: Nats(), +n: Nat, h: S.Yes(b && Q.Has(rest, n))) -> S.Yes(b && Q.Has(Con{q, rest}, n)):
  match b:
    case True{}:
      %Equal.sym(Bool, Q.Has(rest, n), True{}, h) : S.Yes(Nat.is_eq(n, q) || _)
      K.or.t(Nat.is_eq(n, q))
    case False{}:
      h

def hit.if(z: Bool, +l: Nat, +i: Nat, +two: Nat, +q: Nat, +rest: Nats(), +rs: Ar.Areas(), +s: U32, +j: U32, +p: Nat, +a: U32, +ea: {Ar.Addr(rs, s, 1n, Gr.U(q)) == a : U32}, +c: {Ar.Buf(rs, 1n) == 0 : U32}, +e: {U32.is_eq(j, a) == z : Bool}, one: {j == a : U32} -> Placed(l, i, Nat.add(Sl.Slice.links(two), q), p), h: Hit(Nat.is_eq(i, l), rest, Sl.Slice.links(two), rs, s, j, p)) -> Hit(Nat.is_eq(i, l), Con{q, rest}, Sl.Slice.links(two), rs, s, j, p):
  match z h:
    case True{} _:
      Inl{hit.one(l, i, two, q, p, rest, one(No.eq.of(j, a, e)))}
    case False{} Inl{h}:
      Inl{hit.more(Nat.is_eq(i, l), q, rest, Nat.sub(p, Sl.Slice.links(two)), h)}
    case False{} Inr{h}:
      Inr{((%Equal.sym(U32, Ar.Buf(rs, 1n), 0, c) : {W.Apart(_, Ar.Addr(rs, s, 1n, Gr.U(q)), 0, j) == True{} : Bool}; %Equal.sym(U32, Ar.Addr(rs, s, 1n, Gr.U(q)), a, ea) : {W.Apart(0, _, 0, j) == True{} : Bool}; %Equal.sym(Bool, U32.is_eq(j, a), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}; {==}), h)}

# EACH WORD OF THE SLICES is one of the words xs of the lane l, or none of them
def hit(xs: Nats(), +l: Nat, +i: Nat, +two: Nat, +half: Nat, +p: Nat, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +f: All.fits(two), +lo: S.Yes(Low(xs))) -> Hit(Nat.is_eq(i, l), xs, Sl.Slice.links(two), Ln.Areas(half), Ln.Start(l, two), U32.add(Sw.At(i, two), Gr.U(p)), p):
  match xs:
    case Nil{}:
      Inr{Unit{}}
    case Con{+q, +rest}:
      +a = Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), q)))
      +j = {U32.add(Sw.At(i, two), Gr.U(p)) : U32}
      hit.if(U32.is_eq(j, a), l, i, two, q, rest, Ln.Areas(half), Ln.Start(l, two), j, p, a, Ln.place(two, l, half, q, eh), {==}, {==}, e => found(l, i, two, q, p, hl, hi, K.and.l(Nat.is_le(1n+q, 128n), Low(rest), lo), hp, f, e), hit(rest, l, i, two, half, p, eh, hl, hi, hp, f, K.and.r(Nat.is_le(1n+q, 128n), Low(rest), lo)))
