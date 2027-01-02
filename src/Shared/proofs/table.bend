import Base
import ./kit.bend as K

# The entries of a table
# ======================
#
# A table is a function f of a number. To prove P of each number that f sends to j, it is enough to prove it of the
# ones below 24: the cases are a tuple of proofs, in order, one for each entry that is j. From 24 on, f must not be j.

# P of each of the n numbers from i on that f sends to j
def Each(~f: Nat -> Nat, n: Nat, +i: Nat, +j: Nat, -P: Nat -> Type) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      {\{True: P(i) & Each(~f, m, 1n+i, j, P); \{False: Each(~f, m, 1n+i, j, P); \{}}} : Bool -> Type}(Nat.is_eq(f(i), j))

def Each.head(y: Bool, -A: Type, -B: Type, e: K.Yes(y), c: {\{True: A & B; \{False: B; \{}}} : Bool -> Type}(y)) -> A:
  match y:
    case True{}:
      (a, _) = c
      a
    case False{}:
      K.ff(A, e)

def Each.tail(y: Bool, -A: Type, -B: Type, c: {\{True: A & B; \{False: B; \{}}} : Bool -> Type}(y)) -> B:
  match y:
    case True{}:
      (_, b) = c
      b
    case False{}:
      c

def is_eq_of(-a: Nat, +b: Nat, e: {a == b : Nat}) -> K.Yes(Nat.is_eq(a, b)):
  %Equal.sym(Nat, a, b, e) : K.Yes(Nat.is_eq(_, b))
  K.eq.refl(b)

# e: the first number after the entries
def pick(~f: Nat -> Nat, n: Nat, +i: Nat, +j: Nat, -P: Nat -> Type, k: Nat, -e: Nat, +ee: {Nat.add(n, i) == e : Nat}, no: @m: Nat -> K.No(Nat.is_eq(f(Nat.add(e, m)), j)), h: {f(Nat.add(i, k)) == j : Nat}, c: Each(~f, n, i, j, P)) -> P(Nat.add(i, k)):
  match n k:
    case 0n +k:
      K.ft(P(Nat.add(i, k)), (%is_eq_of(f(Nat.add(i, k)), j, h) : {_ == False{} : Bool}; (%Equal.sym(Nat, i, e, ee) : K.No(Nat.is_eq(f(Nat.add(_, k)), j)); no(k))))
    case 1n+m 0n:
      %Equal.sym(Nat, Nat.add(i, 0n), i, K.add.zero(i)) : P(_)
      Each.head(Nat.is_eq(f(i), j), P(i), Each(~f, m, 1n+i, j, P), is_eq_of(f(i), j, (%K.add.zero(i) : {f(_) == j : Nat}; h)), c)
    case 1n++m 1n++p:
      %Equal.sym(Nat, Nat.add(i, 1n+p), 1n+Nat.add(i, p), K.add.succ(i, p)) : P(_)
      pick(~f, m, 1n+i, j, P, p, e, (%ee : {Nat.add(m, 1n+i) == _ : Nat}; K.add.succ(m, i)), no, (%K.add.succ(i, p) : {f(_) == j : Nat}; h), Each.tail(Nat.is_eq(f(i), j), P(i), Each(~f, m, 1n+i, j, P), c))

def of(~f: Nat -> Nat, +j: Nat, -P: Nat -> Type, k: Nat, h: {f(k) == j : Nat}, no: @m: Nat -> K.No(Nat.is_eq(f(24n+m), j)), c: Each(~f, 24n, 0n, j, P)) -> P(k):
  pick(~f, 24n, 0n, j, P, k, 24n, {==}, no, h, c)

def bit(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

# the same for a test p
def yes(~p: Nat -> Bool, -P: Nat -> Type, k: Nat, h: K.Yes(p(k)), no: @m: Nat -> K.No(p(24n+m)), c: Each(~(k => bit(p(k))), 24n, 0n, 1n, P)) -> P(k):
  of(~(k => bit(p(k))), 1n, P, k, (%h : {bit(p(k)) == bit(_) : Nat}; {==}), m => Equal.cong(Bool, Bool, b => Nat.is_eq(bit(b), 1n), p(24n+m), False{}, no(m)), c)
