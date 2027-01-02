# Drive: the entries of a table by their numbers
# ============================================
#
# Ix.get after Ix.set gives what was set at its number, and leaves the others.

import Base
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Shared/proofs/kit.bend as Wk
import ../impl.bend as Dr
import ../../../Shared/proofs/split.bend as By

# Numbers
# -------

# a number is twice its half, and its last bit
def is_eq.of2(p: Nat) -> Bool:
  Cmp.is_eq(Nat.cmp(Nat.mod.go(Nat.divmod.go(p, 1n, 0n, 0n)), 0n))

def half(+p: Nat) -> {p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}:
  Wk.p2.fst({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, Wk.Yes(Nat.is_le(Nat.mod(p, 2n), 1n)), Dv.divmod.is(p, 1n))

def Le(-a: Nat, -b: Nat) -> Data:
  Wk.Yes(Nat.is_le(a, b))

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
      Wk.ff({Dr.Ix.get.in(Dr.Ix.one(0n, left, i, e), left, i) == Some{e} : Maybe<&2, Dr.Ent>}, h)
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
    case Dr.Ix.bin{_, _, _} _ 0n:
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
  Wk.p2.snd({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, Wk.Yes(Nat.is_le(Nat.mod(p, 2n), 1n)), Dv.divmod.is(p, 1n))

def bit.one(x: Nat, h: Le(x, 1n), ne: Wk.No(Nat.is_eq(x, 0n))) -> {x == 1n : Nat}:
  match x:
    case 0n:
      Wk.ft({0n == 1n : Nat}, ne)
    case 1n:
      {==}
    case 2n+(+y):
      Wk.ff({2n+y == 1n : Nat}, h)

# two other numbers on the same side are other numbers on the next level
def kids.ne(l: Bool, +p: Nat, +q: Nat, hi: {l == Nat.is_eq(Nat.mod(p, 2n), 0n) : Bool}, hj: {l == Nat.is_eq(Nat.mod(q, 2n), 0n) : Bool}, ne: Wk.No(Nat.is_eq(p, q))) ->
  Wk.No(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n))):
  -t3 = Wk.No(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)))
  -t2 = Nat.is_eq(Nat.mod(q, 2n), 0n)
  -t1 = Nat.is_eq(Nat.mod(p, 2n), 0n)
  By.bool.of(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)), c => t3, ec => (+e = {(+aq = Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(q, 2n)); +ap = Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)); +s1 = {(%Equal.sym(Nat, Nat.mod(p, 2n), Nat.mod(q, 2n), By.bool(l, l2 => @hi2: {l2 == t1 : Bool} -> @hj2: {l2 == t2 : Bool} -> {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, hi2 => hj2 => (%Equal.sym(Nat, Nat.mod(q, 2n), 0n, Wk.eq.nat(Nat.mod(q, 2n), 0n, Equal.sym(Bool, True{}, t2, hj2))) : {Nat.mod(p, 2n) == _ : Nat}; Wk.eq.nat(Nat.mod(p, 2n), 0n, Equal.sym(Bool, True{}, t1, hi2))), hi2 => hj2 => (%Equal.sym(Nat, Nat.mod(q, 2n), 1n, bit.one(Nat.mod(q, 2n), bit.le(q), Equal.sym(Bool, False{}, t2, hj2))) : {Nat.mod(p, 2n) == _ : Nat}; bit.one(Nat.mod(p, 2n), bit.le(p), Equal.sym(Bool, False{}, t1, hi2))))(hi)(hj)) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), _) == aq : Nat}; {==}) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(p, 2n)) == aq : Nat}}; +s2 = {(%Equal.sym(Nat, Nat.div(p, 2n), Nat.div(q, 2n), Wk.eq.nat(Nat.div(p, 2n), Nat.div(q, 2n), ec)) : {Nat.add(Nat.mul(_, 2n), Nat.mod(p, 2n)) == aq : Nat}; s1) : {ap == aq : Nat}}; (%Equal.sym(Nat, q, aq, half(q)) : {p == _ : Nat}; %s2 : {p == _ : Nat}; half(p))) : {p == q : Nat}}; Wk.ft(t3, (%ne : {True{} == _ : Bool}; (%e : {True{} == Nat.is_eq(p, _) : Bool}; Equal.sym(Bool, Nat.is_eq(p, p), True{}, Wk.eq.refl(p)))))), ec => ec)

# the path of n steps for i holds nothing at another number j
def one.other(n: Nat, li: Bool, +i: Nat, lj: Bool, +j: Nat, -e: Dr.Ent, hi: {li == Dr.Ix.side(i) : Bool}, hj: {lj == Dr.Ix.side(j) : Bool}, ne: Wk.No(Nat.is_eq(i, j))) ->
  {Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}:
  match n li i lj j:
    case 0n _ 0n True{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n _ 0n True{} 1n+(_):
      {==}
    case 0n _ 1n+(_) True{} +j0:
      {==}
    case 0n _ 0n False{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 0n _ 0n False{} 1n+(_):
      {==}
    case 0n _ 1n+(_) False{} +j0:
      {==}
    case 1n+(_) _ 0n True{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(_) _ 0n True{} 1n+(_):
      {==}
    case 1n+(_) _ 1n+(_) True{} 0n:
      {==}
    case 1n+(+m) True{} 1n+(+p) True{} 1n+(+q):
      one.other(m, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(li, p, q, Equal.sym(Bool, is_eq.of2(p), li, Equal.sym(Bool, li, is_eq.of2(p), hi)), Equal.sym(Bool, is_eq.of2(q), li, Equal.sym(Bool, li, is_eq.of2(q), hj)), ne))
    case 1n+(_) _ 0n False{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.one(n, li, i, e), lj, j) == None{} : Maybe<&2, Dr.Ent>}, ne)
    case 1n+(_) _ 0n False{} 1n+(_):
      {==}
    case 1n+(_) _ 1n+(_) False{} 0n:
      {==}
    case 1n+(_) True{} 1n+(_) False{} 1n+(_):
      {==}
    case 1n+(_) False{} 1n+(_) True{} 1n+(_):
      {==}
    case 1n+(+m) False{} 1n+(+p) False{} 1n+(+q):
      one.other(m, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(li, p, q, Equal.sym(Bool, is_eq.of2(p), li, Equal.sym(Bool, li, is_eq.of2(p), hi)), Equal.sym(Bool, is_eq.of2(q), li, Equal.sym(Bool, li, is_eq.of2(q), hj)), ne))

def set.other.in(t: Dr.Ix, li: Bool, +i: Nat, lj: Bool, +j: Nat, -e: Dr.Ent, hi: {li == Dr.Ix.side(i) : Bool}, hj: {lj == Dr.Ix.side(j) : Bool}, ne: Wk.No(Nat.is_eq(i, j))) ->
  {Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}:
  match t li i lj j:
    case Dr.Ix.tip{} +l0 +i0 +l1 +j0:
      one.other(i0, l0, i0, l1, j0, e, hi, hj, ne)
    case Dr.Ix.bin{_, _, _} _ 0n True{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{_, _, _} _ 0n True{} 1n+(_):
      {==}
    case Dr.Ix.bin{_, _, _} _ 1n+(_) True{} 0n:
      {==}
    case Dr.Ix.bin{_, +l, _} True{} 1n+(+p) True{} 1n+(+q):
      set.other.in(l, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(li, p, q, Equal.sym(Bool, is_eq.of2(p), li, Equal.sym(Bool, li, is_eq.of2(p), hi)), Equal.sym(Bool, is_eq.of2(q), li, Equal.sym(Bool, li, is_eq.of2(q), hj)), ne))
    case Dr.Ix.bin{_, _, _} _ 0n False{} 0n:
      Wk.ft({Dr.Ix.get.in(Dr.Ix.set.in(t, li, i, e), lj, j) == Dr.Ix.get.in(t, lj, j) : Maybe<&2, Dr.Ent>}, ne)
    case Dr.Ix.bin{_, _, _} _ 0n False{} 1n+(_):
      {==}
    case Dr.Ix.bin{_, _, _} _ 1n+(_) False{} 0n:
      {==}
    case Dr.Ix.bin{_, _, _} True{} 1n+(_) False{} 1n+(_):
      {==}
    case Dr.Ix.bin{_, _, _} False{} 1n+(_) True{} 1n+(_):
      {==}
    case Dr.Ix.bin{_, _, +r} False{} 1n+(+p) False{} 1n+(+q):
      set.other.in(r, Dr.Ix.side(Nat.div(p, 2n)), Nat.div(p, 2n), Dr.Ix.side(Nat.div(q, 2n)), Nat.div(q, 2n), e, {==}, {==}, kids.ne(li, p, q, Equal.sym(Bool, is_eq.of2(p), li, Equal.sym(Bool, li, is_eq.of2(p), hi)), Equal.sym(Bool, is_eq.of2(q), li, Equal.sym(Bool, li, is_eq.of2(q), hj)), ne))

def set.other(t: Dr.Ix, +i: Nat, +j: Nat, -e: Dr.Ent, ne: Wk.No(Nat.is_eq(i, j))) -> {Dr.Ix.get(Dr.Ix.set(t, i, e), j) == Dr.Ix.get(t, j) : Maybe<&2, Dr.Ent>}:
  set.other.in(t, Dr.Ix.side(i), i, Dr.Ix.side(j), j, e, {==}, {==}, ne)
