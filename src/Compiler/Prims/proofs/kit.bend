# Prims: the tools of the proofs
# ==============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as Sk
import ../../Names/proof.bend as Np
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sk.P2(A, B)

# the use of a pair that is computed
def both(-A: Data, -B: Data, -G: Type, p: P2(A, B), f: @+a: A -> @+b: B -> G) -> G:
  (+a, +b) = p
  f(a, b)

# Booleans
# --------

def is_t(b: Bool) -> Type:
  Sk.is_t(b)

def is_f(b: Bool) -> Type:
  Sk.is_f(b)

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Sk.ff(G, e)

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Sk.ft(G, e)

def and.l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  Sk.and.l(a, b, h)

def and.r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  Sk.and.r(a, b, h)

def and.i(a: Bool, -b: Bool, h: {a == True{} : Bool}, g: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  Sk.and.i(a, b, h, g)

# Maybe
# -----

def is_none(-A: Type, m: Maybe<A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def ns(-A: Type, -x: A, -G: Type, h: {None{} == Some{x} : Maybe<A>}) -> G:
  Empty.absurd(G, (%h : is_none(A, _); Unit{}))

def ns2(-A: Data, -x: A, -G: Type, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Sk.none.some(A, G, x, h)

def or_else(-A: Data, d: A, m: Maybe<A>) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => or_else(A, x, m), Some{x}, Some{y}, h)

def inj2(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Sk.some.inj(A, x, y, h)

# Words and names
# ---------------

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  Np.word.eq(n, a, b, h)

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: {Sd.Name.is_eq(a, b) == True{} : Bool}) -> {a == b : List<&2, Word(8n)>}:
  Np.name.eq(a, b, h)

# a word compares equal to itself
def word.refl(n: Nat, a: Word(n)) -> {Word.cmp(n, a, a) == EQ{} : Cmp}:
  Np.word.refl(n, a)

# a name compares equal to itself
def name.refl(a: List<&2, Word(8n)>) -> {Sd.Name.is_eq(a, a) == True{} : Bool}:
  Np.name.refl(a)

# Runs of Eval
# ------------

def run.none(m: Nat, +ds: List<&2, Bk.Def>) -> {El.Eval.run(m, ds, None{}) == None{} : Maybe<Bk.Term>}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def run.add(n: Nat, +m: Nat, +ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) ->
  {El.Eval.run(Nat.add(n, m), ds, r) == El.Eval.run(m, ds, El.Eval.run(n, ds, r)) : Maybe<Bk.Term>}:
  match n r:
    case 0n _:
      {==}
    case 1n+p None{}:
      Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, None{}), None{}, run.none(m, ds))
    case 1n+p Some{t}:
      run.add(p, m, ds, El.Eval.step(ds, t))

# t goes to v, in some number of steps
def Rn(-ds: List<&2, Bk.Def>, -t: Bk.Term, -v: Bk.Term) -> Data:
  Sigma<&2, &2, Nat, m => {El.Eval.run(m, ds, Some{t}) == Some{v} : Maybe<Bk.Term>}>

def rn.refl(-ds: List<&2, Bk.Def>, -t: Bk.Term) -> Rn(ds, t, t):
  (0n, {==})

# one step, then the rest
def rn.step(+ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, -v: Bk.Term, h: {El.Eval.step(ds, t) == Some{u} : Maybe<Bk.Term>}, r: Rn(ds, u, v)) -> Rn(ds, t, v):
  (+m, e) = r
  (1n+m, (%Equal.sym(Maybe<Bk.Term>, El.Eval.step(ds, t), Some{u}, h) : {El.Eval.run(m, ds, _) == Some{v} : Maybe<Bk.Term>}; e : {El.Eval.run(m, ds, El.Eval.step(ds, t)) == Some{v} : Maybe<Bk.Term>}))

def rn.trans(+ds: List<&2, Bk.Def>, +t: Bk.Term, -u: Bk.Term, -v: Bk.Term, p: Rn(ds, t, u), q: Rn(ds, u, v)) -> Rn(ds, t, v):
  (+n, e) = p
  (+m, g) = q
  (Nat.add(n, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(n, m), ds, Some{t}), El.Eval.run(m, ds, El.Eval.run(n, ds, Some{t})), Some{v},
    run.add(n, m, ds, Some{t}),
    (%Equal.sym(Maybe<Bk.Term>, El.Eval.run(n, ds, Some{t}), Some{u}, e) : {El.Eval.run(m, ds, _) == Some{v} : Maybe<Bk.Term>}; g : {El.Eval.run(m, ds, El.Eval.run(n, ds, Some{t})) == Some{v} : Maybe<Bk.Term>})))

def rn.eq(-ds: List<&2, Bk.Def>, -t: Bk.Term, -u: Bk.Term, -v: Bk.Term, e: {u == v : Bk.Term}, p: Rn(ds, t, u)) -> Rn(ds, t, v):
  %e : Rn(ds, t, _)
  p
