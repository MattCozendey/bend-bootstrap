# A proof by cases that writes only the cases that can be
# =======================================================
#
# A proof about a value of a type with n constructors has an arm for each of them, and mostly the same few words in all
# but one or two. Here the constructors have numbers, and A(j) is what the arm of the constructor j proves. A proof names
# the constructors ks that matter and gives their arms; the arms of all others come in one value that is made once for
# the type (see a file cases_*.bend: no, same), which fits because Bend computes what those arms prove.

import Base
import ./kit.bend as K
import ./split.bend as By

# a premise that is no more than this one cannot be
type Off is Data:
  Off.no{}
  Off.ff{}
  Off.ft{}

def Off.type(o: Off) -> Data:
  match o:
    case Off.no{}:
      Empty
    case Off.ff{}:
      K.Yes(False{})
    case Off.ft{}:
      K.No(True{})

def Off.not(o: Off, h: Off.type(o)) -> Empty:
  match o:
    case Off.no{}:
      h
    case Off.ff{}:
      K.ff(Empty, h)
    case Off.ft{}:
      K.ft(Empty, h)

def has(ks: List<&2, Nat>, +j: Nat) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, r}:
      Bool.or(Nat.is_eq(k, j), has(r, j))

def Hole(b: Bool, A: Type) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      A

def hole(b: Bool, -A: Type, x: A) -> Hole(b, A):
  match b:
    case True{}:
      Unit{}
    case False{}:
      x

# the arms i, 1+i, .. of m constructors, but for those in ks
def But(-A: Nat -> Type, +ks: List<&2, Nat>, +i: Nat, m: Nat) -> Type:
  match m:
    case 0n:
      Unit
    case 1n+p:
      Sigma<&1, &1, Hole(has(ks, i), A(i)), _ => But(A, ks, 1n+i, p)>

# the arms of ks
def Arms(-A: Nat -> Type, ks: List<&2, Nat>) -> Type:
  match ks:
    case Nil{}:
      Unit
    case Con{k, r}:
      Sigma<&1, &1, A(k), _ => Arms(A, r)>

# the arm of the constructor j, where the others prove B, which gives A
def pick(-A: Nat -> Type, -B: Nat -> Type, ks: List<&2, Nat>, +j: Nat, f: B(j) -> A(j), h: Hole(has(ks, j), B(j)), as: Arms(A, ks)) -> A(j):
  match ks as:
    case Nil{} _:
      f(h)
    case Con{+k, +r} Tuple{a, bs}:
      By.bool.of(Nat.is_eq(k, j), z => @_: Hole(Bool.or(z, has(r, j)), B(j)) -> A(j), e => _ => (%K.eq.nat(k, j, e) : A(_); a), _ => h2 => pick(A, B, r, j, f, h2, bs))(h)

def Nth(m: Nat, j: Nat, A: Nat -> Type, +i: Nat) -> Type:
  match m j:
    case 0n _:
      Unit
    case 1n+_ 0n:
      A(i)
    case 1n+p 1n+q:
      Nth(p, q, A, 1n+i)

# the arm of the constructor i + j
def arm(m: Nat, j: Nat, -A: Nat -> Type, -B: Nat -> Type, +ks: List<&2, Nat>, f: @+j: Nat -> B(j) -> A(j), +i: Nat, b: But(B, ks, i, m), as: Arms(A, ks)) -> Nth(m, j, A, i):
  match m j b:
    case 0n _ _:
      Unit{}
    case 1n+_ 0n Tuple{h, _}:
      pick(A, B, ks, i, f(i), h, as)
    case 1n+p 1n+q Tuple{_, r}:
      arm(p, q, A, B, ks, f, 1n+i, r, as)
