# Drive: the entries of a table by their numbers
# ============================================
#
# Ix.get after Ix.set gives what was set at its number, and leaves the others.

import Base
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr

# Numbers
# -------

def nat.eq(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 1n+(+a1) 1n+(+b1):
      Equal.cong(Nat, Nat, z => 1n+z, a1, b1, nat.eq(a1, b1, h))
    case 0n 1n+(+b1):
      K.ff({0n == 1n+b1 : Nat}, h)
    case 1n+(+a1) 0n:
      K.ff({1n+a1 == 0n : Nat}, h)

def nat.refl(a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+a1:
      nat.refl(a1)

# a number is twice its half, and its last bit
def half(+p: Nat) -> {p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}:
  K.p2.fst({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, {Nat.is_le(Nat.mod(p, 2n), 1n) == True{} : Bool}, Dv.divmod.is(p, 1n))

# two numbers with the same half and the same last bit are the same
def half.same(+p: Nat, +q: Nat, h: {Nat.div(p, 2n) == Nat.div(q, 2n) : Nat}, b: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}) -> {p == q : Nat}:
  +aq = Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(q, 2n))
  +ap = Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n))
  +s1 = {(%Equal.sym(Nat, Nat.mod(p, 2n), Nat.mod(q, 2n), b) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), _) == aq : Nat}; {==}) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(p, 2n)) == aq : Nat}}
  +s2 = {(%Equal.sym(Nat, Nat.div(p, 2n), Nat.div(q, 2n), h) : {Nat.add(Nat.mul(_, 2n), Nat.mod(p, 2n)) == aq : Nat}; s1) : {ap == aq : Nat}}
  Equal.trans(Nat, p, ap, q, half(p), Equal.trans(Nat, ap, aq, q, s2, Equal.sym(Nat, q, aq, half(q))))

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# the half of p is at most n when p is
def half.le(+p: Nat, +n: Nat, h: Le(p, n)) -> Le(Nat.div(p, 2n), n):
  Wk.le.trans(Nat.div(p, 2n), p, n, Dv.div.le(p, 2n), h)

# Ix.get after Ix.set, at the same number
# ---------------------------------------

# the path of n steps holds e at i
def one.at(n: Nat, left: Bool, +i: Nat, -e: Dr.Ent, h: Le(i, n)) -> {Dr.Ix.get.in(Dr.Ix.one(n, left, i, e), left, i) == Some{e} : Maybe<&2, Dr.Ent>}:
  match n left i:
    case 0n True{} 0n:
      {==}
    case 0n False{} 0n:
      {==}
    case 1n+_ True{} 0n:
      {==}
    case 1n+_ False{} 0n:
      {==}
    case 0n _ 1n+_:
      K.ff({Dr.Ix.get.in(Dr.Ix.one(0n, left, i, e), left, i) == Some{e} : Maybe<&2, Dr.Ent>}, h)
    case 1n+(+m) True{} 1n+(+p):
      +k = Nat.div(p, 2n)
      one.at(m, Dr.Ix.side(k), k, e, half.le(p, m, h))
    case 1n+(+m) False{} 1n+(+p):
      +k = Nat.div(p, 2n)
      one.at(m, Dr.Ix.side(k), k, e, half.le(p, m, h))

def set.at.in(t: Dr.Ix, left: Bool, +i: Nat, -e: Dr.Ent) -> {Dr.Ix.get.in(Dr.Ix.set.in(t, left, i, e), left, i) == Some{e} : Maybe<&2, Dr.Ent>}:
  match t left i:
    case Dr.Ix.tip{} +l _:
      one.at(i, l, i, e, Wk.le.refl(i))
    case Dr.Ix.bin{_, _, _} True{} 0n:
      {==}
    case Dr.Ix.bin{_, _, _} False{} 0n:
      {==}
    case Dr.Ix.bin{_, l, _} True{} 1n+(+p):
      +k = Nat.div(p, 2n)
      set.at.in(l, Dr.Ix.side(k), k, e)
    case Dr.Ix.bin{_, _, r} False{} 1n+(+p):
      +k = Nat.div(p, 2n)
      set.at.in(r, Dr.Ix.side(k), k, e)

def set.at(t: Dr.Ix, +i: Nat, -e: Dr.Ent) -> {Dr.Ix.get(Dr.Ix.set(t, i, e), i) == Some{e} : Maybe<&2, Dr.Ent>}:
  set.at.in(t, Dr.Ix.side(i), i, e)

# Ix.get after Ix.set, at another number
# --------------------------------------

def bit.le(+p: Nat) -> Le(Nat.mod(p, 2n), 1n):
  K.p2.snd({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, {Nat.is_le(Nat.mod(p, 2n), 1n) == True{} : Bool}, Dv.divmod.is(p, 1n))

def bit.one(x: Nat, h: Le(x, 1n), ne: {Nat.is_eq(x, 0n) == False{} : Bool}) -> {x == 1n : Nat}:
  match x:
    case 0n:
      K.ft({0n == 1n : Nat}, ne)
    case 1n:
      {==}
    case 2n+(+y):
      K.ff({2n+y == 1n : Nat}, h)

def bit.zero(x: Nat, h: {Nat.is_eq(x, 0n) == True{} : Bool}) -> {x == 0n : Nat}:
  nat.eq(x, 0n, h)

# two numbers on the same side have the same last bit
def bits.same(l: Bool, +p: Nat, +q: Nat, hi: {l == Nat.is_eq(Nat.mod(p, 2n), 0n) : Bool}, hj: {l == Nat.is_eq(Nat.mod(q, 2n), 0n) : Bool}) -> {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}:
  match l:
    case True{}:
      Equal.trans(Nat, Nat.mod(p, 2n), 0n, Nat.mod(q, 2n), bit.zero(Nat.mod(p, 2n), Equal.sym(Bool, True{}, Nat.is_eq(Nat.mod(p, 2n), 0n), hi)),
        Equal.sym(Nat, Nat.mod(q, 2n), 0n, bit.zero(Nat.mod(q, 2n), Equal.sym(Bool, True{}, Nat.is_eq(Nat.mod(q, 2n), 0n), hj))))
    case False{}:
      Equal.trans(Nat, Nat.mod(p, 2n), 1n, Nat.mod(q, 2n), bit.one(Nat.mod(p, 2n), bit.le(p), Equal.sym(Bool, False{}, Nat.is_eq(Nat.mod(p, 2n), 0n), hi)),
        Equal.sym(Nat, Nat.mod(q, 2n), 1n, bit.one(Nat.mod(q, 2n), bit.le(q), Equal.sym(Bool, False{}, Nat.is_eq(Nat.mod(q, 2n), 0n), hj))))

def kids.ne.if(c: Bool, +p: Nat, +q: Nat, +b: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, ec: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == c : Bool}, ne: {Nat.is_eq(p, q) == False{} : Bool}) ->
  {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +e = half.same(p, q, nat.eq(Nat.div(p, 2n), Nat.div(q, 2n), ec), b)
      K.ft({Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_eq(p, q), False{}, (%e : {True{} == Nat.is_eq(p, _) : Bool}; Equal.sym(Bool, Nat.is_eq(p, p), True{}, nat.refl(p))), ne))

# two other numbers on the same side are other numbers on the next level
def kids.ne(l: Bool, +p: Nat, +q: Nat, hi: {l == Nat.is_eq(Nat.mod(p, 2n), 0n) : Bool}, hj: {l == Nat.is_eq(Nat.mod(q, 2n), 0n) : Bool}, ne: {Nat.is_eq(p, q) == False{} : Bool}) ->
  {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool}:
  kids.ne.if(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)), p, q, bits.same(l, p, q, hi, hj), {==}, ne)

def side.of(+p: Nat) -> {Dr.Ix.side(1n+p) == Nat.is_eq(Nat.mod(p, 2n), 0n) : Bool}:
  {==}

def side.is(-l: Bool, +p: Nat, h: {l == Dr.Ix.side(1n+p) : Bool}) -> {l == Nat.is_eq(Nat.mod(p, 2n), 0n) : Bool}:
  Equal.trans(Bool, l, Dr.Ix.side(1n+p), Nat.is_eq(Nat.mod(p, 2n), 0n), h, side.of(p))

# the path of n steps for i holds nothing at another number j
def one.other(n: Nat, li: Bool, +i: Nat, lj: Bool, +j: Nat, -e: Dr.Ent, hi: {li == Dr.Ix.side(i) : Bool}, hj: {lj == Dr.Ix.side(j) : Bool}, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}:
  match n li i lj j:
    case 0n True{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n True{} 0n True{} 1n+(+q):
      {==}
    case 0n True{} 1n+(+p) True{} +j0:
      {==}
    case 0n True{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n True{} 0n False{} 1n+(+q):
      {==}
    case 0n True{} 1n+(+p) False{} +j0:
      {==}
    case 0n False{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n False{} 0n True{} 1n+(+q):
      {==}
    case 0n False{} 1n+(+p) True{} +j0:
      {==}
    case 0n False{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n False{} 0n False{} 1n+(+q):
      {==}
    case 0n False{} 1n+(+p) False{} +j0:
      {==}
    case 1n+(+m) True{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(+m) True{} 0n True{} 1n+(+q):
      {==}
    case 1n+(+m) True{} 1n+(+p) True{} 0n:
      {==}
    case 1n+(+m) True{} 1n+(+p) True{} 1n+(+q):
      one.other(m, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(True{}, p, q, side.is(True{}, p, hi), side.is(True{}, q, hj), ne))
    case 1n+(+m) True{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(+m) True{} 0n False{} 1n+(+q):
      {==}
    case 1n+(+m) True{} 1n+(+p) False{} 0n:
      {==}
    case 1n+(+m) True{} 1n+(+p) False{} 1n+(+q):
      {==}
    case 1n+(+m) False{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(+m) False{} 0n True{} 1n+(+q):
      {==}
    case 1n+(+m) False{} 1n+(+p) True{} 0n:
      {==}
    case 1n+(+m) False{} 1n+(+p) True{} 1n+(+q):
      {==}
    case 1n+(+m) False{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(+m) False{} 0n False{} 1n+(+q):
      {==}
    case 1n+(+m) False{} 1n+(+p) False{} 0n:
      {==}
    case 1n+(+m) False{} 1n+(+p) False{} 1n+(+q):
      one.other(m, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(False{}, p, q, side.is(False{}, p, hi), side.is(False{}, q, hj), ne))

def set.other.in(t: Dr.Ix, li: Bool, +i: Nat, lj: Bool, +j: Nat, -e: Dr.Ent, hi: {li == Dr.Ix.side(i) : Bool}, hj: {lj == Dr.Ix.side(j) : Bool}, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}:
  match t li i lj j:
    case Dr.Ix.tip{} +l0 +i0 +l1 +j0:
      one.other(i0, l0, i0, l1, j0, e, hi, hj, ne)
    case Dr.Ix.bin{+e0, +l, +r} True{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{+e0, +l, +r} True{} 0n True{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} True{} 1n+(+p) True{} 0n:
      {==}
    case Dr.Ix.bin{+e0, +l, +r} True{} 1n+(+p) True{} 1n+(+q):
      set.other.in(l, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(True{}, p, q, side.is(True{}, p, hi), side.is(True{}, q, hj), ne))
    case Dr.Ix.bin{+e0, +l, +r} True{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{+e0, +l, +r} True{} 0n False{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} True{} 1n+(+p) False{} 0n:
      {==}
    case Dr.Ix.bin{+e0, +l, +r} True{} 1n+(+p) False{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 0n True{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{+e0, +l, +r} False{} 0n True{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 1n+(+p) True{} 0n:
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 1n+(+p) True{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 0n False{} 0n:
      K.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{+e0, +l, +r} False{} 0n False{} 1n+(+q):
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 1n+(+p) False{} 0n:
      {==}
    case Dr.Ix.bin{+e0, +l, +r} False{} 1n+(+p) False{} 1n+(+q):
      set.other.in(r, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(False{}, p, q, side.is(False{}, p, hi), side.is(False{}, q, hj), ne))

def set.other(t: Dr.Ix, +i: Nat, +j: Nat, -e: Dr.Ent, ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {Dr.Ix.get(Dr.Ix.set(t, i, e), j) == Dr.Ix.get(t, j) : Maybe<&2, Dr.Ent>}:
  set.other.in(t, Dr.Ix.side(i), i, Dr.Ix.side(j), j, e, {==}, {==}, ne)
