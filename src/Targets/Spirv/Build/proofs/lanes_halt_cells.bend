# The cells of a stop as one old space
# ====================================
#
# Outside of a stop, the cells that the program needs are in the nursery and the old space of the first lane, or they are shown: these lie in no order between the pieces, and marks may be in the
# list of the old ones. A stop collects one old space, whose cells come one after the other without marks, and it counts the words there that are no cells (Sd.Fits). Here: such a list is there for
# any cells that are apart, it has the same cells, and with the gaps beside them they have room in the old space.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk

def Spots() -> Data:
  List<&2, Gc.Spot>

# The list
# --------

def Ins(+a: Nat, +n: Nat, qs: Spots()) -> Spots():
  match qs:
    case Nil{}:
      [Gc.Spot{a, n}]
    case Con{Gc.Spot{+b, +k}, +rest}:
      Bool.pick(Spots(), Nat.is_le(b, a), Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, n, rest)})

# the cells ps, the last one first, without the marks
def Sort(ps: Spots()) -> Spots():
  match ps:
    case Nil{}:
      Nil{}
    case Con{Gc.Spot{_, 0n}, rest}:
      Sort(rest)
    case Con{Gc.Spot{+a, 1n+(+k)}, rest}:
      Ins(a, 1n+k, Sort(rest))

# the n words from a on are in none of ps. A mark has no words
def Miss(ps: Spots(), +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, 0n}, rest}:
      Miss(rest, a, n)
    case Con{Gc.Spot{+b, 1n+(+k)}, rest}:
      Gc.And(Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(1n+k, b), a)), Miss(rest, a, n))

# no two of ps have a word in common, and all are from lo to hi
def Apart(ps: Spots(), +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, 0n}, rest}:
      Apart(rest, lo, hi)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest}:
      Gc.And(Gc.And(Gc.Le(lo, a), Gc.Le(Nat.add(1n+k, a), hi)), Gc.And(Miss(rest, a, 1n+k), Apart(rest, lo, hi)))

# Bools
# -----

def zero(n: Nat) -> Gc.Le(0n, n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# b is before a, or behind it
def Side(c: Bool, +a: Nat, +b: Nat) -> Data:
  match c:
    case True{}:
      Gc.Le(b, a)
    case False{}:
      Gc.Le(1n+a, b)

def side.up(c: Bool, +a: Nat, +b: Nat, h: Side(c, a, b)) -> Side(c, 1n+a, 1n+b):
  match c h:
    case True{} e:
      e
    case False{} e:
      e

def side(b: Nat, a: Nat) -> Side(Nat.is_le(b, a), a, b):
  match b a:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      zero(p)
    case 1n+(+p) 1n+(+q):
      side.up(Nat.is_le(p, q), q, p, side(p, q))

# The list is in order
# --------------------

def Fit(+qs: Spots(), +lo: Nat, +hi: Nat) -> Data:
  Gc.Spots.fit(qs, lo, hi)

def no.before(-G: Type, +a: Nat, +b: Nat, +n: Nat, +one: Gc.Le(1n, n), +h: Gc.Le(Nat.add(n, a), b), +g: Gc.Le(b, a)) -> G:
  K.ff(G, L.lin([a, b, n], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}, L.F{L.C{1n}, L.V{2n}}], (h, (g, (one, Unit{}))), {==}))

def ins.pick(c: Bool, +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), +lo: Nat, +hi: Nat, +one: Gc.Le(1n, n), +end: Gc.Le(Nat.add(n, a), hi), +ko: Gc.Le(1n, k), +ke: Gc.Le(Nat.add(k, b), hi), +kr: Fit(rest, lo, b), s: Side(c, a, b), m: Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(k, b), a)),
  ih: Gc.Le(Nat.add(n, a), b) -> Fit(Ins(a, n, rest), lo, b)) -> Fit(Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, n, rest)}), lo, hi):
  match c s m:
    case True{} +s0 Inr{+g}:
      (one, (end, (ko, (g, kr))))
    case True{} +s0 Inl{+g}:
      no.before(Fit(Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, lo, hi), a, b, n, one, g, s0)
    case False{} +s0 Inl{+g}:
      (ko, (ke, ih(g)))
    case False{} +s0 Inr{+g}:
      no.before(Fit(Con{Gc.Spot{b, k}, Ins(a, n, rest)}, lo, hi), b, a, k, ko, g, K.le.trans(a, 1n+a, b, L.le.up(1n, a), s0))

def ins.fit(qs: Spots(), +a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +one: Gc.Le(1n, n), +low: Gc.Le(lo, a), +end: Gc.Le(Nat.add(n, a), hi), kq: Fit(qs, lo, hi), m: Miss(qs, a, n)) -> Fit(Ins(a, n, qs), lo, hi):
  match qs kq m:
    case Nil{} _ _:
      (one, (end, low))
    case Con{Gc.Spot{+b, 0n}, +rest} Tuple{ko, _} _:
      K.ff(Fit(Ins(a, n, Con{Gc.Spot{b, 0n}, rest}), lo, hi), ko)
    case Con{Gc.Spot{+b, 1n+(+k)}, +rest} Tuple{_, Tuple{+ke, +kr}} Tuple{s, +mr}:
      ins.pick(Nat.is_le(b, a), a, n, b, 1n+k, rest, lo, hi, one, end, zero(k), ke, kr, side(b, a), s, g => ins.fit(rest, a, n, lo, b, one, low, g, kr, mr))

def miss.pick(c: Bool, +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), +x: Nat, +j: Nat, +s: Gc.Alt(Gc.Le(Nat.add(j, x), a), Gc.Le(Nat.add(1n+n, a), x)), +m: Miss(Con{Gc.Spot{b, k}, rest}, x, j), +ih: Miss(Con{Gc.Spot{b, k}, Ins(a, 1n+n, rest)}, x, j)) ->
  Miss(Bool.pick(Spots(), c, Con{Gc.Spot{a, 1n+n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, 1n+n, rest)}), x, j):
  match c:
    case True{}:
      (s, m)
    case False{}:
      ih

def ins.miss(qs: Spots(), +a: Nat, +n: Nat, +x: Nat, +j: Nat, +s: Gc.Alt(Gc.Le(Nat.add(j, x), a), Gc.Le(Nat.add(1n+n, a), x)), m: Miss(qs, x, j)) -> Miss(Ins(a, 1n+n, qs), x, j):
  match qs m:
    case Nil{} _:
      (s, Unit{})
    case Con{Gc.Spot{+b, 0n}, +rest} +mr:
      miss.pick(Nat.is_le(b, a), a, n, b, 0n, rest, x, j, s, mr, ins.miss(rest, a, n, x, j, s, mr))
    case Con{Gc.Spot{+b, 1n+(+k)}, +rest} Tuple{+t, +mr}:
      miss.pick(Nat.is_le(b, a), a, n, b, 1n+k, rest, x, j, s, (t, mr), (t, ins.miss(rest, a, n, x, j, s, mr)))

def sort.miss(ps: Spots(), +x: Nat, +j: Nat, m: Miss(ps, x, j)) -> Miss(Sort(ps), x, j):
  match ps m:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} mr:
      sort.miss(rest, x, j, mr)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{+s, mr}:
      ins.miss(Sort(rest), a, k, x, j, s, sort.miss(rest, x, j, mr))

# LEMMA: cells that are apart are one list, one after the other
def sort.fit(ps: Spots(), +lo: Nat, +hi: Nat, +le: Gc.Le(lo, hi), h: Apart(ps, lo, hi)) -> Fit(Sort(ps), lo, hi):
  match ps h:
    case Nil{} _:
      le
    case Con{Gc.Spot{_, 0n}, +rest} hr:
      sort.fit(rest, lo, hi, le, hr)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{Tuple{+low, +end}, Tuple{+m, hr}}:
      ins.fit(Sort(rest), a, 1n+k, lo, hi, zero(k), low, end, sort.fit(rest, lo, hi, le, hr), sort.miss(rest, a, 1n+k, m))

# The same cells
# --------------

def has.pick(c: Bool, +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), +x: Nat, +j: Nat, h: Gc.Alt(Gc.And({a == x : Nat}, {n == j : Nat}), Gc.Alt(Gc.And({b == x : Nat}, {k == j : Nat}), Gc.And(Gc.Spots.has(rest, x, j), Gc.Spots.has(Ins(a, n, rest), x, j)))), +new: Gc.Spots.has(Ins(a, n, rest), x, j)) ->
  Gc.Spots.has(Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, n, rest)}), x, j):
  match c h:
    case True{} Inl{e}:
      Inl{e}
    case True{} Inr{Inl{e}}:
      Inr{Inl{e}}
    case True{} Inr{Inr{Tuple{g, _}}}:
      Inr{Inr{g}}
    case False{} _:
      Inr{new}

def ins.new(qs: Spots(), +a: Nat, +n: Nat) -> Gc.Spots.has(Ins(a, n, qs), a, n):
  match qs:
    case Nil{}:
      Inl{({==}, {==})}
    case Con{Gc.Spot{+b, +k}, +rest}:
      has.pick(Nat.is_le(b, a), a, n, b, k, rest, a, n, Inl{({==}, {==})}, ins.new(rest, a, n))

def first.pick(c: Bool, +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), +x: Nat, +j: Nat, e: Gc.And({b == x : Nat}, {k == j : Nat})) -> Gc.Spots.has(Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, n, rest)}), x, j):
  match c:
    case True{}:
      Inr{Inl{e}}
    case False{}:
      Inl{e}

def ins.old(qs: Spots(), +a: Nat, +n: Nat, +x: Nat, +j: Nat, h: Gc.Spots.has(qs, x, j)) -> Gc.Spots.has(Ins(a, n, qs), x, j):
  match qs h:
    case Nil{} g:
      match g:
    case Con{Gc.Spot{+b, +k}, +rest} Inl{e}:
      first.pick(Nat.is_le(b, a), a, n, b, k, rest, x, j, e)
    case Con{Gc.Spot{+b, +k}, +rest} Inr{+g}:
      +new = {ins.old(rest, a, n, x, j, g) : Gc.Spots.has(Ins(a, n, rest), x, j)}
      has.pick(Nat.is_le(b, a), a, n, b, k, rest, x, j, Inr{Inr{(g, new)}}, new)

# LEMMA: the list has each cell
def sort.has(ps: Spots(), +x: Nat, +j: Nat, +one: Gc.Le(1n, j), h: Gc.Spots.has(ps, x, j)) -> Gc.Spots.has(Sort(ps), x, j):
  match ps h:
    case Nil{} g:
      match g:
    case Con{Gc.Spot{+a, 0n}, +rest} Inl{Tuple{_, e}}:
      K.ff(Gc.Spots.has(Sort(Con{Gc.Spot{a, 0n}, rest}), x, j), (%Equal.sym(Nat, 0n, j, e) : Gc.Le(1n, _); one))
    case Con{Gc.Spot{_, 0n}, +rest} Inr{g}:
      sort.has(rest, x, j, one, g)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Inl{Tuple{e, f}}:
      %e : Gc.Spots.has(Ins(a, 1n+k, Sort(rest)), _, j)
      %f : Gc.Spots.has(Ins(a, 1n+k, Sort(rest)), a, _)
      ins.new(Sort(rest), a, 1n+k)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Inr{g}:
      ins.old(Sort(rest), a, 1n+k, x, j, sort.has(rest, x, j, one, g))

# How many words they have
# ------------------------

def swap(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(b, Nat.add(a, c)) == Nat.add(a, Nat.add(b, c)) : Nat}:
  L.le.anti(Nat.add(b, Nat.add(a, c)), Nat.add(a, Nat.add(b, c)),
    L.lin([a, b, c], L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, Nil{}, Unit{}, {==}), L.lin([a, b, c], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}, Nil{}, Unit{}, {==}))

def size.pick(c: Bool, +a: Nat, +n: Nat, +b: Nat, +k: Nat, +rest: Spots(), ih: {Mk.Size(Ins(a, n, rest)) == Nat.add(n, Mk.Size(rest)) : Nat}) ->
  {Mk.Size(Bool.pick(Spots(), c, Con{Gc.Spot{a, n}, Con{Gc.Spot{b, k}, rest}}, Con{Gc.Spot{b, k}, Ins(a, n, rest)})) == Nat.add(n, Nat.add(k, Mk.Size(rest))) : Nat}:
  match c:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Nat, Mk.Size(Ins(a, n, rest)), Nat.add(n, Mk.Size(rest)), ih) : {Nat.add(k, _) == Nat.add(n, Nat.add(k, Mk.Size(rest))) : Nat}
      swap(n, k, Mk.Size(rest))

def ins.size(qs: Spots(), +a: Nat, +n: Nat) -> {Mk.Size(Ins(a, n, qs)) == Nat.add(n, Mk.Size(qs)) : Nat}:
  match qs:
    case Nil{}:
      {==}
    case Con{Gc.Spot{+b, +k}, +rest}:
      size.pick(Nat.is_le(b, a), a, n, b, k, rest, ins.size(rest, a, n))

def sort.size(ps: Spots()) -> {Mk.Size(Sort(ps)) == Mk.Size(ps) : Nat}:
  match ps:
    case Nil{}:
      {==}
    case Con{Gc.Spot{_, 0n}, +rest}:
      sort.size(rest)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest}:
      Equal.trans(Nat, Mk.Size(Ins(a, 1n+k, Sort(rest))), Nat.add(1n+k, Mk.Size(Sort(rest))), Nat.add(1n+k, Mk.Size(rest)), ins.size(Sort(rest), a, 1n+k),
        Equal.cong(Nat, Nat, z => Nat.add(1n+k, z), Mk.Size(Sort(rest)), Mk.Size(rest), sort.size(rest)))

def fit.size(qs: Spots(), +lo: Nat, +hi: Nat, h: Fit(qs, lo, hi)) -> Gc.Le(Nat.add(Mk.Size(qs), lo), hi):
  match qs h:
    case Nil{} le:
      le
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, Tuple{+end, hr}}:
      +z = Mk.Size(rest)
      L.lin([a, n, z, lo, hi], L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}, L.V{4n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{4n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{0n}}], (end, (fit.size(rest, lo, a, hr), Unit{})), {==})

# LEMMA: cells and gaps that are apart have room
def room(+ps: Spots(), +lo: Nat, +hi: Nat, +le: Gc.Le(lo, hi), h: Apart(ps, lo, hi)) -> Gc.Le(Nat.add(Mk.Size(ps), lo), hi):
  %sort.size(ps) : Gc.Le(Nat.add(_, lo), hi)
  fit.size(Sort(ps), lo, hi, sort.fit(ps, lo, hi, le, h))
