# roles: the table that the slots of a memory hold
# ================================================
#
# The memory has the states of the slots from a on, and their values from a + c on. A table is a list: none for a slot that is free.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../slots.bend as Ss

# a slot that is not free. t: the number of its state, less 1
type Full is Data:
  Full{t: Nat, v: Nt.Wd}

def Slot() -> Data:
  Maybe<&2, Full>

def Slots() -> Data:
  List<&2, Slot()>

def Mem() -> Data:
  List<&2, Nt.Wd>

def Slot.state(x: Slot()) -> Nat:
  match x:
    case None{}:
      0n
    case Some{Full{t, _}}:
      1n+t

def Len(xs: Slots()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Len(rest)

# the slot i, and the table with x there
def At(xs: Slots(), i: Nat) -> Slot():
  match xs i:
    case Nil{} _:
      None{}
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      At(rest, p)

def Put(xs: Slots(), i: Nat, x: Slot()) -> Slots():
  match xs i:
    case Nil{} 0n:
      [x]
    case Nil{} 1n+p:
      Con{None{}, Put(Nil{}, p, x)}
    case Con{_, rest} 0n:
      Con{x, rest}
    case Con{y, rest} 1n+p:
      Con{y, Put(rest, p, x)}

# In the memory
# -------------

def Slot.in(x: Slot(), +m: Mem(), +s: Nat, +v: Nat) -> Data:
  match x:
    case None{}:
      {Nt.Mem.get(m, s) == Nt.Wd.num{0n} : Nt.Wd}
    case Some{Full{t, w}}:
      Gc.And({Nt.Mem.get(m, s) == Nt.Wd.num{1n+t} : Nt.Wd}, {Nt.Mem.get(m, v) == w : Nt.Wd})

# s, v: where the first one is
def Has(xs: Slots(), +m: Mem(), +s: Nat, +v: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Slot.in(x, m, s, v), Has(rest, m, 1n+s, 1n+v))

def Used(+m: Mem(), +n: Nat) -> Data:
  {Nt.Mem.get(m, Ss.Used.at()) == Nt.Wd.num{n} : Nt.Wd}

def Table(+xs: Slots(), +m: Mem(), +a: Nat, +c: Nat) -> Data:
  Gc.And(Used(m, Len(xs)), Gc.And(Gc.Le(Len(xs), c), Has(xs, m, a, Nat.add(a, c))))

# b is not one of the n words from s on
def Apart(+b: Nat, +n: Nat, +s: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+b, s), Gc.Le(Nat.add(n, s), b))

def apart.first(+b: Nat, +n: Nat, +s: Nat, h: Apart(b, 1n+n, s)) -> {Nat.is_eq(b, s) == False{} : Bool}:
  match h:
    case Inl{h}:
      Me.ne.lt(b, s, h)
    case Inr{+h}:
      Me.ne.gt(b, s, L.lin([n, s, b], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==}))

def apart.next(+b: Nat, +n: Nat, +s: Nat, h: Apart(b, 1n+n, s)) -> Apart(b, n, 1n+s):
  match h:
    case Inl{+h}:
      Inl{L.lin([b, s], L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (h, Unit{}), {==})}
    case Inr{+h}:
      Inr{L.lin([n, s, b], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (h, Unit{}), {==})}

def slot.keep(x: Slot(), +m: Mem(), +b: Nat, +w: Nt.Wd, +s: Nat, +v: Nat, +ns: {Nat.is_eq(b, s) == False{} : Bool}, +nv: {Nat.is_eq(b, v) == False{} : Bool}, h: Slot.in(x, m, s, v)) -> Slot.in(x, Nt.Wds.set(m, b, w), s, v):
  match x h:
    case None{} h:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), s), Nt.Mem.get(m, s), Nt.Wd.num{0n}, Me.get.other(m, b, s, w, ns), h)
    case Some{Full{+t, +y}} Tuple{h, g}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), s), Nt.Mem.get(m, s), Nt.Wd.num{1n+t}, Me.get.other(m, b, s, w, ns), h),
        Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), v), Nt.Mem.get(m, v), y, Me.get.other(m, b, v, w, nv), g))

# LEMMA: a word that is none of theirs changes nothing
def has.keep(xs: Slots(), +m: Mem(), +b: Nat, +w: Nt.Wd, +s: Nat, +v: Nat, +hs: Apart(b, Len(xs), s), +hv: Apart(b, Len(xs), v), h: Has(xs, m, s, v)) -> Has(xs, Nt.Wds.set(m, b, w), s, v):
  match xs hs hv h:
    case Nil{} _ _ _:
      Unit{}
    case Con{+x, +rest} +hs +hv Tuple{h, g}:
      (slot.keep(x, m, b, w, s, v, apart.first(b, Len(rest), s, hs), apart.first(b, Len(rest), v, hv), h), has.keep(rest, m, b, w, 1n+s, 1n+v, apart.next(b, Len(rest), s, hs), apart.next(b, Len(rest), v, hv), g))

# LEMMA: what the slot i has
def has.at(xs: Slots(), i: Nat, +m: Mem(), +s: Nat, +v: Nat, +le: Gc.Le(1n+i, Len(xs)), h: Has(xs, m, s, v)) -> Slot.in(At(xs, i), m, Nat.add(i, s), Nat.add(i, v)):
  match xs i le h:
    case Nil{} 0n le _:
      K.ff(Slot.in(None{}, m, s, v), le)
    case Nil{} 1n+(+p) le _:
      K.ff(Slot.in(None{}, m, 1n+Nat.add(p, s), 1n+Nat.add(p, v)), le)
    case Con{_, _} 0n _ Tuple{h, _}:
      h
    case Con{_, +rest} 1n+(+p) +le Tuple{_, g}:
      %K.add.succ(p, s) : Slot.in(At(rest, p), m, _, 1n+Nat.add(p, v))
      %K.add.succ(p, v) : Slot.in(At(rest, p), m, Nat.add(p, 1n+s), _)
      has.at(rest, p, m, 1n+s, 1n+v, le, g)

# A slot is written
# -----------------

# the word of a state, and the memory with the slot i
def Slot.word(x: Slot()) -> Nt.Wd:
  Nt.Wd.num{Slot.state(x)}

def Slot.value(x: Slot()) -> Nt.Wd:
  match x:
    case None{}:
      Nt.Wd.nil{}
    case Some{Full{_, v}}:
      v

def Mem.slot(+m: Mem(), +s: Nat, +v: Nat, x: Slot()) -> Mem():
  +y = x
  Nt.Wds.set(Nt.Wds.set(m, s, Slot.word(y)), v, Slot.value(y))

def slot.new(x: Slot(), +m: Mem(), +s: Nat, +v: Nat, +ne: {Nat.is_eq(v, s) == False{} : Bool}) -> Slot.in(x, Mem.slot(m, s, v, x), s, v):
  match x:
    case None{}:
      Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(Nt.Wds.set(m, s, Nt.Wd.num{0n}), v, Nt.Wd.nil{}), s), Nt.Mem.get(Nt.Wds.set(m, s, Nt.Wd.num{0n}), s), Nt.Wd.num{0n},
        Me.get.other(Nt.Wds.set(m, s, Nt.Wd.num{0n}), v, s, Nt.Wd.nil{}, ne), Me.get.same(m, s, Nt.Wd.num{0n}))
    case Some{Full{+t, +w}}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(Nt.Wds.set(m, s, Nt.Wd.num{1n+t}), v, w), s), Nt.Mem.get(Nt.Wds.set(m, s, Nt.Wd.num{1n+t}), s), Nt.Wd.num{1n+t},
        Me.get.other(Nt.Wds.set(m, s, Nt.Wd.num{1n+t}), v, s, w, ne), Me.get.same(m, s, Nt.Wd.num{1n+t})), Me.get.same(Nt.Wds.set(m, s, Nt.Wd.num{1n+t}), v, w))

def slot.two(+y: Slot(), +m: Mem(), +b: Nat, +d: Nat, +x: Slot(), +s: Nat, +v: Nat, +bs: {Nat.is_eq(b, s) == False{} : Bool}, +bv: {Nat.is_eq(b, v) == False{} : Bool}, +ds: {Nat.is_eq(d, s) == False{} : Bool}, +dv: {Nat.is_eq(d, v) == False{} : Bool}, h: Slot.in(y, m, s, v)) ->
  Slot.in(y, Mem.slot(m, b, d, x), s, v):
  slot.keep(y, Nt.Wds.set(m, b, Slot.word(x)), d, Slot.value(x), s, v, ds, dv, slot.keep(y, m, b, Slot.word(x), s, v, bs, bv, h))

# those after the slot that is written
def has.after(+rest: Slots(), +m: Mem(), +x: Slot(), +s: Nat, +v: Nat, +le: Gc.Le(Nat.add(1n+Len(rest), s), v), h: Has(rest, m, 1n+s, 1n+v)) -> Has(rest, Mem.slot(m, s, v, x), 1n+s, 1n+v):
  +n = Len(rest)
  has.keep(rest, Nt.Wds.set(m, s, Slot.word(x)), v, Slot.value(x), 1n+s, 1n+v, Inr{L.lin([n, s, v], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})}, Inl{K.le.refl(v)},
    has.keep(rest, m, s, Slot.word(x), 1n+s, 1n+v, Inl{K.le.refl(s)}, Inl{L.lin([n, s, v], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})}, h))

# LEMMA: the slot i is written, one of the table or the next one. No state reaches the values
def has.set(xs: Slots(), i: Nat, +x: Slot(), +m: Mem(), +s: Nat, +v: Nat, +le: Gc.Le(i, Len(xs)), +sep: Gc.Le(Nat.add(Len(xs), s), v), +one: Gc.Le(1n+Nat.add(i, s), v), h: Has(xs, m, s, v)) ->
  Has(Put(xs, i, x), Mem.slot(m, Nat.add(i, s), Nat.add(i, v), x), s, v):
  match xs i le sep one h:
    case Nil{} 0n _ _ +one _:
      (slot.new(x, m, s, v, Me.ne.gt(v, s, one)), Unit{})
    case Nil{} 1n+(+p) le _ _ _:
      K.ff(Has(Put(Nil{}, 1n+p, x), Mem.slot(m, 1n+Nat.add(p, s), 1n+Nat.add(p, v), x), s, v), le)
    case Con{_, +rest} 0n _ +sep +one Tuple{_, g}:
      (slot.new(x, m, s, v, Me.ne.gt(v, s, one)), has.after(rest, m, x, s, v, sep, g))
    case Con{+y, +rest} 1n+(+p) +le +sep +one Tuple{h, g}:
      +n = Len(rest)
      +j = {1n+Nat.add(p, s) : Nat}
      +k = {1n+Nat.add(p, v) : Nat}
      (slot.two(y, m, j, k, x, s, v, Me.ne.gt(j, s, L.lin([p, s], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})), Me.ne.lt(j, v, one),
          Me.ne.gt(k, s, L.lin([p, s, v], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, L.V{2n}}], (one, Unit{}), {==})),
          Me.ne.gt(k, v, L.lin([p, v], L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, [], Unit{}, {==})), h),
        (%K.add.succ(p, s) : Has(Put(rest, p, x), Mem.slot(m, _, 1n+Nat.add(p, v), x), 1n+s, 1n+v); %K.add.succ(p, v) : Has(Put(rest, p, x), Mem.slot(m, Nat.add(p, 1n+s), _, x), 1n+s, 1n+v);
          has.set(rest, p, x, m, 1n+s, 1n+v, le, L.lin([n, s, v], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (sep, Unit{}), {==}),
            L.lin([p, s, v], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}}, L.P{L.C{1n}, L.V{2n}}, [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, L.V{2n}}], (one, Unit{}), {==}), g)))

# The list
# --------

def len.set(xs: Slots(), i: Nat, +x: Slot(), +le: Gc.Le(1n+i, Len(xs))) -> {Len(Put(xs, i, x)) == Len(xs) : Nat}:
  match xs i le:
    case Nil{} 0n le:
      K.ff({1n == 0n : Nat}, le)
    case Nil{} 1n+(+p) le:
      K.ff({Len(Put(Nil{}, 1n+p, x)) == 0n : Nat}, le)
    case Con{_, _} 0n _:
      {==}
    case Con{_, +rest} 1n+(+p) +le:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Put(rest, p, x)), Len(rest), len.set(rest, p, x, le))

def len.next(xs: Slots(), +x: Slot()) -> {Len(Put(xs, Len(xs), x)) == 1n+Len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(Put(rest, Len(rest), x)), 1n+Len(rest), len.next(rest, x))

# a free slot at the end is the same as none
def set.next(xs: Slots(), i: Nat, +x: Slot(), +le: Gc.Le(Len(xs), i)) -> {Put(Put(xs, Len(xs), None{}), i, x) == Put(xs, i, x) : Slots()}:
  match xs i le:
    case Nil{} 0n _:
      {==}
    case Nil{} 1n+_ _:
      {==}
    case Con{+y, +rest} 0n le:
      K.ff({Put(Put(Con{y, rest}, Len(Con{y, rest}), None{}), 0n, x) == Con{x, rest} : Slots()}, le)
    case Con{+y, +rest} 1n+(+p) +le:
      Equal.cong(Slots(), Slots(), r => Con{y, r}, Put(Put(rest, Len(rest), None{}), p, x), Put(rest, p, x), set.next(rest, p, x, le))

def at.past(xs: Slots(), i: Nat, +le: Gc.Le(Len(xs), i)) -> {At(xs, i) == None{} : Slot()}:
  match xs i le:
    case Nil{} _ _:
      {==}
    case Con{+y, _} 0n le:
      K.ff({y == None{} : Slot()}, le)
    case Con{_, +rest} 1n+(+p) +le:
      at.past(rest, p, le)

def Pick(b: Bool, x: Slot(), y: Slot()) -> Slot():
  match b:
    case True{}:
      x
    case False{}:
      y

# FACT: get after put. The slot i has x, any other one what it had
def at.set(xs: Slots(), i: Nat, +x: Slot(), j: Nat) -> {At(Put(xs, i, x), j) == Pick(Nat.is_eq(i, j), x, At(xs, j)) : Slot()}:
  match xs i j:
    case Nil{} 0n 0n:
      {==}
    case Nil{} 0n 1n+_:
      {==}
    case Nil{} 1n+_ 0n:
      {==}
    case Nil{} 1n+(+p) 1n+(+q):
      at.set(Nil{}, p, x, q)
    case Con{_, _} 0n 0n:
      {==}
    case Con{_, _} 0n 1n+_:
      {==}
    case Con{_, _} 1n+_ 0n:
      {==}
    case Con{_, +rest} 1n+(+p) 1n+(+q):
      at.set(rest, p, x, q)
