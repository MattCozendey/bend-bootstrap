# Link: the orders of the linker
# ==============================
#
# An order is a function that compares. It says EQ of a thing and itself; the other way
# round it says the opposite; and what is less than something less is less.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../shared/proofs/label_names.bend as Ln
import ../../../../Compiler/Native/proofs/same.bend as Same

# Numbers
# -------

def nat.eq(a: Nat, b: Nat, h: {Nat.cmp(a, b) == EQ{} : Cmp}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Ln.lt.eq({0n == 1n+q : Nat}, h)
    case 1n+p 0n:
      Ln.gt.eq({1n+p == 0n : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, n => 1n+n, p, q, nat.eq(p, q, h))

def nat.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == Ord1.flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nat.flip(p, q)

def nat.trans(a: Nat, b: Nat, c: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}, g: {Nat.cmp(b, c) == LT{} : Cmp}) -> {Nat.cmp(a, c) == LT{} : Cmp}:
  match a b c:
    case 0n _ 1n+r:
      {==}
    case 0n 0n 0n:
      h
    case 0n 1n+q 0n:
      Ord1.gt.lt({Nat.cmp(0n, 0n) == LT{} : Cmp}, g)
    case 1n+p 0n _:
      Ord1.gt.lt({Nat.cmp(1n+p, c) == LT{} : Cmp}, h)
    case 1n+p 1n+q 0n:
      Ord1.gt.lt({Nat.cmp(1n+p, 0n) == LT{} : Cmp}, g)
    case 1n+p 1n+q 1n+r:
      nat.trans(p, q, r, h, g)

# Names (forwarded to shared/proofs/label_names.bend for callers outside Wasm/Link)
# ---------------------------------------------------------------------------------

def Name() -> Data:
  Ln.Name()

def name.eq(j: Name(), k: Name(), h: {Lb.Name.cmp(j, k) == EQ{} : Cmp}) -> {j == k : Name()}:
  Ln.name.eq(j, k, h)

def name.refl(k: Name()) -> {Lb.Name.cmp(k, k) == EQ{} : Cmp}:
  Ln.name.refl(k)

# Homes
# -----

def side.eq(s: Nt.Side, t: Nt.Side, h: {Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)) == EQ{} : Cmp}) -> {s == t : Nt.Side}:
  match s t:
    case Nt.Side.call{} Nt.Side.call{}:
      {==}
    case Nt.Side.call{} Nt.Side.value{}:
      Ln.lt.eq({Nt.Side.call{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.call{} Nt.Side.tree{}:
      Ln.lt.eq({Nt.Side.call{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.call{}:
      Ln.gt.eq({Nt.Side.value{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.value{} Nt.Side.value{}:
      {==}
    case Nt.Side.value{} Nt.Side.tree{}:
      Ln.lt.eq({Nt.Side.value{} == Nt.Side.tree{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.call{}:
      Ln.gt.eq({Nt.Side.tree{} == Nt.Side.call{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.value{}:
      Ln.gt.eq({Nt.Side.tree{} == Nt.Side.value{} : Nt.Side}, h)
    case Nt.Side.tree{} Nt.Side.tree{}:
      {==}

def home.eq(h: Nt.Home, i: Nt.Home, e: {Lk.Home.cmp(h, i) == EQ{} : Cmp}) -> {h == i : Nt.Home}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      Ln.lt.eq({Nt.Home.rt{} == Nt.Home.def{t, k} : Nt.Home}, e)
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      Ln.gt.eq({Nt.Home.def{s, j} == Nt.Home.rt{} : Nt.Home}, e)
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      +g = {e : {Ord.Cmp.or(Lb.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t))) == EQ{} : Cmp}}
      %Ln.name.eq(j, k, Ln.or.eq.l(Lb.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{t, _} : Nt.Home}
      %side.eq(s, t, Ln.or.eq.r(Lb.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), g)) : {Nt.Home.def{s, j} == Nt.Home.def{_, j} : Nt.Home}
      {==}

def home.refl(h: Nt.Home) -> {Lk.Home.cmp(h, h) == EQ{} : Cmp}:
  match h:
    case Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, k), EQ{}, Ln.name.refl(k)) : {Ord.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(s))) == EQ{} : Cmp}
      K.cmp.refl(Lk.Side.rank(s))

def home.by.no(c: Cmp, +h: Nt.Home, +i: Nt.Home, ec: {Lk.Home.cmp(h, i) == c : Cmp}, e: {Nt.Home.is_eq(h, i) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nt.Home.is_eq(h, i), True{}, Equal.sym(Bool, Nt.Home.is_eq(h, i), False{}, e), (%home.eq(h, i, ec) : {Nt.Home.is_eq(h, _) == True{} : Bool}; Same.home.refl(h))))
    case GT{}:
      {==}

def home.by.if(b: Bool, +h: Nt.Home, +i: Nt.Home, e: {Nt.Home.is_eq(h, i) == b : Bool}) -> {Cmp.is_eq(Lk.Home.cmp(h, i)) == b : Bool}:
  match b:
    case True{}:
      %Same.home.eq(h, i, e) : {Cmp.is_eq(Lk.Home.cmp(h, _)) == True{} : Bool}
      %Equal.sym(Cmp, Lk.Home.cmp(h, h), EQ{}, home.refl(h)) : {Cmp.is_eq(_) == True{} : Bool}
      {==}
    case False{}:
      home.by.no(Lk.Home.cmp(h, i), h, i, {==}, e)

# the order and the equality of homes agree
def home.by(+h: Nt.Home, +i: Nt.Home) -> {Cmp.is_eq(Lk.Home.cmp(h, i)) == Nt.Home.is_eq(h, i) : Bool}:
  home.by.if(Nt.Home.is_eq(h, i), h, i, {==})

def home.flip(h: Nt.Home, i: Nt.Home) -> {Lk.Home.cmp(i, h) == Ord1.flip(Lk.Home.cmp(h, i)) : Cmp}:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      {==}
    case Nt.Home.rt{} Nt.Home.def{t, k}:
      {==}
    case Nt.Home.def{s, j} Nt.Home.rt{}:
      {==}
    case Nt.Home.def{+s, +j} Nt.Home.def{+t, +k}:
      %Equal.sym(Cmp, Lb.Name.cmp(k, j), Ord1.flip(Lb.Name.cmp(j, k)), Ln.name.flip(j, k)) :
        {Ord.Cmp.or(_, u => Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s))) == Ord1.flip(Ord.Cmp.or(Lb.Name.cmp(j, k), u => Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)))) : Cmp}
      Ord1.or.flip(Lb.Name.cmp(j, k), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(s)), nat.flip(Lk.Side.rank(s), Lk.Side.rank(t)))

def home.trans(h: Nt.Home, i: Nt.Home, j: Nt.Home, x: {Lk.Home.cmp(h, i) == LT{} : Cmp}, y: {Lk.Home.cmp(i, j) == LT{} : Cmp}) -> {Lk.Home.cmp(h, j) == LT{} : Cmp}:
  match h i j:
    case Nt.Home.rt{} _ Nt.Home.def{_, _}:
      {==}
    case Nt.Home.rt{} Nt.Home.rt{} Nt.Home.rt{}:
      x
    case Nt.Home.rt{} Nt.Home.def{_, _} Nt.Home.rt{}:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.rt{}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{s, a} Nt.Home.rt{} _:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, j) == LT{} : Cmp}, x)
    case Nt.Home.def{s, a} Nt.Home.def{_, _} Nt.Home.rt{}:
      Ord1.gt.lt({Lk.Home.cmp(Nt.Home.def{s, a}, Nt.Home.rt{}) == LT{} : Cmp}, y)
    case Nt.Home.def{+s, +a} Nt.Home.def{+t, +b} Nt.Home.def{+u, +c}:
      Ord1.or.trans(Lb.Name.cmp(a, b), Lb.Name.cmp(b, c), Lb.Name.cmp(a, c), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(t)), Nat.cmp(Lk.Side.rank(t), Lk.Side.rank(u)), Nat.cmp(Lk.Side.rank(s), Lk.Side.rank(u)),
        p => q => Ln.name.trans(a, b, c, p, q), p => Ln.name.same.l(a, b, c, p), p => Ln.name.same.r(b, c, a, p),
        p => q => nat.trans(Lk.Side.rank(s), Lk.Side.rank(t), Lk.Side.rank(u), p, q), x, y)
