# What the words of a slice say after a step
# ==========================================
#
# A word of the lane that a step does not write (But of ./lanes_end_words.bend) holds what it held. And a word that two steps wrote, with the same number, counts as one that nobody wrote.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_still.bend as Q
import ./lanes_end_words.bend as Ew

# A word that holds the same
# --------------------------

# the word p of the slice of the lane l
def At.word(+l: Nat, +two: Nat, +p: Nat) -> U32:
  U32.add(Sw.At(l, two), Gr.U(p))

def Same(+l: Nat, +two: Nat, +p: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  {Me.Read(cs, 0, At.word(l, two, p)) == Me.Read(bs, 0, At.word(l, two, p)) : Maybe<&2, U32>}

def none(b: Bool, +q: Bool, +h: {q == False{} : Bool}) -> {b && q == False{} : Bool}:
  Q.loose.no(b, q, h)

def same(+l: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +nl: {Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))) == False{} : Bool}, h: Ew.But(l, xs, two, bs, cs)) -> Same(l, two, p, bs, cs):
  Ew.same(l, l, xs, two, bs, cs, p, K.le.lt(l, 64n, hl), K.le.lt(p, Sl.Slice.size(two), hp), none(Nat.is_eq(l, l), Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))), nl), h)

# the address of a link, as the cells of the areas have it
def place(+l: Nat, +two: Nat, +half: Nat, +q: Nat, +eh: Ln.Half(half, two)) -> {Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(q)) == At.word(l, two, Nat.add(Sl.Slice.links(two), q)) : U32}:
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  Equal.trans(U32, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(q)), Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), n)), At.word(l, two, n), Ln.place(two, l, half, q, eh), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), n))

def link.to(+l: Nat, +two: Nat, +half: Nat, +q: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), e: Same(l, two, Nat.add(Sl.Slice.links(two), q), bs, cs), h: V.Holds(1n, Gr.U(q), x, Ln.Areas(half), Ln.Start(l, two), bs)) -> V.Holds(1n, Gr.U(q), x, Ln.Areas(half), Ln.Start(l, two), cs):
  match h:
    case (a, b):
      +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
      +at = {Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(q)) : U32}
      +pl = {place(l, two, half, q, eh) : {at == At.word(l, two, n) : U32}}
      ((%Equal.sym(U32, at, At.word(l, two, n), pl) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, At.word(l, two, n)), Me.Read(bs, 0, At.word(l, two, n)), Some{x}, e, (%pl : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; a))), b)

def sub.link(+two: Nat, +q: Nat, +xs: Ew.Nats(), +nl: {Q.Has(xs, q) == False{} : Bool}) -> {Q.Has(xs, Nat.sub(Nat.add(Sl.Slice.links(two), q), Sl.Slice.links(two))) == False{} : Bool}:
  %Equal.sym(Nat, Nat.sub(Nat.add(Sl.Slice.links(two), q), Sl.Slice.links(two)), q, K.sub.add(Sl.Slice.links(two), q)) : {Q.Has(xs, _) == False{} : Bool}
  nl

# A LINK THAT THE STEP DOES NOT WRITE
def link(+l: Nat, +xs: Ew.Nats(), +two: Nat, +half: Nat, +q: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +hq: Gc.Le(1n+q, 128n), +nl: {Q.Has(xs, q) == False{} : Bool}, +b: Ew.But(l, xs, two, bs, cs), h: V.Holds(1n, Gr.U(q), x, Ln.Areas(half), Ln.Start(l, two), bs)) -> V.Holds(1n, Gr.U(q), x, Ln.Areas(half), Ln.Start(l, two), cs):
  +n = {Nat.add(Sl.Slice.links(two), q) : Nat}
  link.to(l, two, half, q, x, bs, cs, eh, same(l, xs, two, bs, cs, n, hl, Sl.link.word(two, q, hq), sub.link(two, q, xs, nl), b), h)

def sub.le(a: Nat, b: Nat, h: Gc.Le(a, b)) -> {Nat.sub(a, b) == 0n : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+a 0n h:
      K.ff({1n+a == 0n : Nat}, h)
    case 1n+a 1n+b h:
      sub.le(a, b, h)

# a word of the machine: no step but the last one writes any
def sub.word(+two: Nat, +p: Nat, +hp: Gc.Le(p, 128n)) -> {Nat.sub(p, Sl.Slice.links(two)) == 0n : Nat}:
  sub.le(p, Sl.Slice.links(two), K.le.trans(p, 128n, Sl.Slice.links(two), hp, K.le.add(128n, Nat.mul(32n, two))))

def word(+l: Nat, +xs: Ew.Nats(), +two: Nat, +half: Nat, +p: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +hp: Gc.Le(1n+p, 128n), +nl: {Q.Has(xs, 0n) == False{} : Bool}, +b: Ew.But(l, xs, two, bs, cs), h: V.Holds(0n, Gr.U(p), x, Ln.Areas(half), Ln.Start(l, two), bs)) -> V.Holds(0n, Gr.U(p), x, Ln.Areas(half), Ln.Start(l, two), cs):
  match h:
    case (a, c):
      +e = {same(l, xs, two, bs, cs, p, hl, K.le.trans(1n+p, 128n, Sl.Slice.size(two), hp, {==}), (%Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, sub.word(two, p, K.le.trans(p, 1n+p, 128n, K.le.succ(p, p, K.le.refl(p)), hp))) : {Q.Has(xs, _) == False{} : Bool}; nl), b) : Same(l, two, p, bs, cs)}
      ((%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : {Me.Read(cs, 0, U32.add(Ln.Start(l, two), _)) == Some{x} : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, At.word(l, two, p)), Me.Read(bs, 0, At.word(l, two, p)), Some{x}, e,
        (%Gr.zero.l(Gr.U(p)) : {Me.Read(bs, 0, U32.add(Ln.Start(l, two), _)) == Some{x} : Maybe<&2, U32>}; a))), c)

# A word fewer
# ------------

def back(p: Nat, z: Nat, +q: Nat, h: {Nat.sub(p, z) == 1n+q : Nat}) -> {p == Nat.add(z, 1n+q) : Nat}:
  match p z h:
    case 0n 0n h:
      h
    case 0n 1n+_ h:
      K.zero.succ({0n == Nat.add(z, 1n+q) : Nat}, q, h)
    case 1n+p 0n h:
      h
    case 1n+p 1n++z h:
      Equal.cong(Nat, Nat, x => 1n+x, p, Nat.add(z, 1n+q), back(p, z, q, h))

def drop.word.if(z: Bool, +i: Nat, +l: Nat, +q: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +ez: {Nat.is_eq(Nat.sub(p, Sl.Slice.links(two)), 1n+q) == z : Bool}, +il: {i == l : Nat}, +e: Same(l, two, Nat.add(Sl.Slice.links(two), 1n+q), bs, cs), h: S.Yes(z || Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))))) ->
    Ew.Word.but(Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs, p):
  match z:
    case True{}:
      Inr{(%Equal.sym(Nat, i, l, il) : Same(_, two, p, bs, cs); %Equal.sym(Nat, p, Nat.add(Sl.Slice.links(two), 1n+q), back(p, Sl.Slice.links(two), q, K.eq.nat(Nat.sub(p, Sl.Slice.links(two)), 1n+q, ez))) : Same(l, two, _, bs, cs); e)}
    case False{}:
      Inl{(%Equal.sym(Nat, i, l, il) : S.Yes(Nat.is_eq(_, l) && Q.Has(xs, Nat.sub(p, Sl.Slice.links(two)))); K.and.i(Nat.is_eq(l, l), Q.Has(xs, Nat.sub(p, Sl.Slice.links(two))), K.eq.refl(l), h))}

def drop.word(+i: Nat, +l: Nat, +q: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +e: Same(l, two, Nat.add(Sl.Slice.links(two), 1n+q), bs, cs), h: Ew.Word.but(Nat.is_eq(i, l), Con{1n+q, xs}, Sl.Slice.links(two), Sw.At(i, two), bs, cs, p)) -> Ew.Word.but(Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs, p):
  match h:
    case Inl{+h}:
      +n = {Nat.sub(p, Sl.Slice.links(two)) : Nat}
      drop.word.if(Nat.is_eq(n, 1n+q), i, l, q, xs, two, bs, cs, p, {==}, K.eq.nat(i, l, K.and.l(Nat.is_eq(i, l), Q.Has(Con{1n+q, xs}, n), h)), e, K.and.r(Nat.is_eq(i, l), Q.Has(Con{1n+q, xs}, n), h))
    case Inr{h}:
      Inr{h}

def drop.slice(m: Nat, +i: Nat, +l: Nat, +q: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: Same(l, two, Nat.add(Sl.Slice.links(two), 1n+q), bs, cs), h: Ew.Slice.but(m, Nat.is_eq(i, l), Con{1n+q, xs}, Sl.Slice.links(two), Sw.At(i, two), bs, cs)) -> Ew.Slice.but(m, Nat.is_eq(i, l), xs, Sl.Slice.links(two), Sw.At(i, two), bs, cs):
  match m h:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, b}:
      (drop.word(i, l, q, xs, two, bs, cs, p, e, a), drop.slice(p, i, l, q, xs, two, bs, cs, e, b))

def drop.slices(k: Nat, +l: Nat, +q: Nat, +xs: Ew.Nats(), +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: Same(l, two, Nat.add(Sl.Slice.links(two), 1n+q), bs, cs), h: Ew.Slices.but(k, l, Con{1n+q, xs}, two, bs, cs)) -> Ew.Slices.but(k, l, xs, two, bs, cs):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, b}:
      (drop.slice(Sl.Slice.size(two), i, l, q, xs, two, bs, cs, e, a), drop.slices(i, l, q, xs, two, bs, cs, e, b))

# THE WORD q HOLDS THE SAME AS BEFORE, so it does not count
def drop(+l: Nat, +q: Nat, +xs: Ew.Nats(), +two: Nat, +half: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), a: V.Holds(1n, Gr.U(1n+q), x, Ln.Areas(half), Ln.Start(l, two), bs), b: V.Holds(1n, Gr.U(1n+q), x, Ln.Areas(half), Ln.Start(l, two), cs), h: Ew.But(l, Con{1n+q, xs}, two, bs, cs)) -> Ew.But(l, xs, two, bs, cs):
  match a b:
    case Tuple{a, _} Tuple{b, _}:
      drop.slices(64n, l, q, xs, two, bs, cs, (%place(l, two, half, 1n+q, eh) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}; Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(1n+q))), Some{x}, Me.Read(bs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(1n+q))), b, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, Ar.Addr(Ln.Areas(half), Ln.Start(l, two), 1n, Gr.U(1n+q))), Some{x}, a))), h)

# Many words
# ----------

# the cell is a word of the machine, or a link that is none of xs
def Clear.one(r: Nat, +q: U32, +xs: Ew.Nats()) -> Bool:
  match r:
    case 0n:
      Nat.is_le(1n+U32.to_nat(q), 128n)
    case 1n:
      Nat.is_le(1n+U32.to_nat(q), 128n) && Bool.not(Q.Has(xs, U32.to_nat(q)))
    case 2n+_:
      False{}

def Clear(ps: V.Cells(), +xs: Ew.Nats()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{r, q, _}, rest}:
      Clear.one(r, q, xs) && Clear(rest, xs)

def one(r: Nat, +q: U32, +x: U32, +l: Nat, +xs: Ew.Nats(), +two: Nat, +half: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +z: {Q.Has(xs, 0n) == False{} : Bool}, +c: S.Yes(Clear.one(r, q, xs)), +b: Ew.But(l, xs, two, bs, cs), h: V.Holds(r, q, x, Ln.Areas(half), Ln.Start(l, two), bs)) -> V.Holds(r, q, x, Ln.Areas(half), Ln.Start(l, two), cs):
  match r:
    case 0n:
      +p = U32.to_nat(q)
      %Ar.as.nat(q) : V.Holds(0n, _, x, Ln.Areas(half), Ln.Start(l, two), cs)
      word(l, xs, two, half, p, x, bs, cs, hl, c, z, b, (%Equal.sym(U32, Gr.U(p), q, Ar.as.nat(q)) : V.Holds(0n, _, x, Ln.Areas(half), Ln.Start(l, two), bs); h))
    case 1n:
      +p = U32.to_nat(q)
      %Ar.as.nat(q) : V.Holds(1n, _, x, Ln.Areas(half), Ln.Start(l, two), cs)
      link(l, xs, two, half, p, x, bs, cs, eh, hl, K.and.l(Nat.is_le(1n+p, 128n), Bool.not(Q.Has(xs, p)), c), K.not.t(Q.Has(xs, p), K.and.r(Nat.is_le(1n+p, 128n), Bool.not(Q.Has(xs, p)), c)), b, (%Equal.sym(U32, Gr.U(p), q, Ar.as.nat(q)) : V.Holds(1n, _, x, Ln.Areas(half), Ln.Start(l, two), bs); h))
    case 2n+(+m):
      K.ff(V.Holds(2n+m, q, x, Ln.Areas(half), Ln.Start(l, two), cs), c)

# WHAT A LIST SAYS STAYS, when the step writes none of its words
def all(ps: V.Cells(), +l: Nat, +xs: Ew.Nats(), +two: Nat, +half: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +eh: Ln.Half(half, two), +hl: Gc.Le(1n+l, 64n), +z: {Q.Has(xs, 0n) == False{} : Bool}, +c: S.Yes(Clear(ps, xs)), +b: Ew.But(l, xs, two, bs, cs), h: V.All(ps, Ln.Areas(half), Ln.Start(l, two), bs)) -> V.All(ps, Ln.Areas(half), Ln.Start(l, two), cs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+r, +q, +v}, +rest} Tuple{a, more}:
      (one(r, q, Ar.Real(v, Ln.Areas(half)), l, xs, two, half, bs, cs, eh, hl, z, K.and.l(Clear.one(r, q, xs), Clear(rest, xs), c), b, a), all(rest, l, xs, two, half, bs, cs, eh, hl, z, K.and.r(Clear.one(r, q, xs), Clear(rest, xs), c), b, more))
