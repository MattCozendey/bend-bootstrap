# To split a computed value
# =========================
#
# match needs a parameter, so a proof about f(x) needs a def of its own to split f(x). These are that def, once. P is
# the goal, with the value left out; what else is known of the value is a premise in P. The defs .of also give each
# case the equation of the value.

import Base

def bool(b: Bool, -P: @b: Bool -> Type, t: P(True{}), f: P(False{})) -> P(b):
  match b:
    case True{}:
      t
    case False{}:
      f

def bool.of(b: Bool, -P: @b: Bool -> Type, t: @e: {b == True{} : Bool} -> P(True{}), f: @e: {b == False{} : Bool} -> P(False{})) -> P(b):
  match b:
    case True{}:
      t({==})
    case False{}:
      f({==})

def nat(n: Nat, -P: @n: Nat -> Type, z: P(0n), s: @m: Nat -> P(1n+m)) -> P(n):
  match n:
    case 0n:
      z
    case 1n+m:
      s(m)

def nat.of(n: Nat, -P: @n: Nat -> Type, z: @e: {n == 0n : Nat} -> P(0n), s: @m: Nat -> @e: {n == 1n+m : Nat} -> P(1n+m)) -> P(n):
  match n:
    case 0n:
      z({==})
    case 1n+m:
      s(m)({==})

def cmp(c: Cmp, -P: @c: Cmp -> Type, l: P(LT{}), e: P(EQ{}), g: P(GT{})) -> P(c):
  match c:
    case LT{}:
      l
    case EQ{}:
      e
    case GT{}:
      g

def cmp.of(c: Cmp, -P: @c: Cmp -> Type, l: @e: {c == LT{} : Cmp} -> P(LT{}), e: @e: {c == EQ{} : Cmp} -> P(EQ{}), g: @e: {c == GT{} : Cmp} -> P(GT{})) -> P(c):
  match c:
    case LT{}:
      l({==})
    case EQ{}:
      e({==})
    case GT{}:
      g({==})

def maybe(-A: Data, m: Maybe<&2, A>, -P: @m: Maybe<&2, A> -> Type, n: P(None{}), s: @x: A -> P(Some{x})) -> P(m):
  match m:
    case None{}:
      n
    case Some{x}:
      s(x)

def maybe.of(-A: Data, m: Maybe<&2, A>, -P: @m: Maybe<&2, A> -> Type, n: @e: {m == None{} : Maybe<&2, A>} -> P(None{}), s: @x: A -> @e: {m == Some{x} : Maybe<&2, A>} -> P(Some{x})) -> P(m):
  match m:
    case None{}:
      n({==})
    case Some{x}:
      s(x)({==})
