# Prims: the tools of the proofs
# ==============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/word.bend as W

# Pairs
# -----

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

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

def is_none2(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def ns2(-A: Data, -x: A, -G: Type, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%h : is_none2(A, _); Unit{}))

def inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<A>}) -> {x == y : A}:
  Equal.cong(Maybe<A>, A, m => {\{None: x; \{Some: x2 => x2; \{}}} : @m2: Maybe<A> -> A}(m), Some{x}, Some{y}, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: K.Yes(Cmp.is_eq(Word.cmp(n, a, b)))) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %{\{LT: x2 => y2 => h3 => K.ff({x2 == y2 : Bool}, h3); \{EQ: \{True: \{True: h3 => {==}; \{False: h3 => K.ff(K.No(True{}), h3); \{}}}; \{False: \{False: h3 => {==}; \{True: h3 => h3; \{}}}; \{}}}; \{GT: x2 => y2 => h3 => K.ff({x2 == y2 : Bool}, h3); \{}}}} : @c3: Cmp -> @x2: Bool -> @y2: Bool -> @h3: K.Yes(Cmp.is_eq(Word.cmp.fin(x2, y2, c3))) -> {x2 == y2 : Bool}}(c, x, y, h) : {a == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, By.cmp(c, c2 => @h2: K.Yes(Cmp.is_eq(Word.cmp.fin(x, y, c2))) -> K.Yes(Cmp.is_eq(c2)), h2 => h2, h2 => {==}, h2 => h2)(h)) : {a == WCon{x, _} : Word(1n+p)}
          {==}

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: K.Yes(Sd.Name.is_eq(a, b))) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +e1 = word.eq(8n, x, y, K.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +e2 = name.eq(xs, ys, K.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %e1 : {a == Con{_, ys} : List<&2, Word(8n)>}
      %e2 : {a == Con{x, _} : List<&2, Word(8n)>}
      {==}

# a name compares equal to itself
def name.refl(a: List<&2, Word(8n)>) -> K.Yes(Sd.Name.is_eq(a, a)):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      %Equal.sym(Cmp, Word.cmp(8n, x, x), EQ{}, W.cmp.same(8n, x)) : K.Yes(Bool.and(Cmp.is_eq(_), Sd.Name.is_eq(xs, xs)))
      name.refl(xs)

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
      Equal.sym(Maybe<Bk.Term>, El.Eval.run(m, ds, r), r, run.none(m, ds))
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
  -t1 = El.Eval.run(n, ds, Some{t})
  (Nat.add(n, m), Equal.trans(Maybe<Bk.Term>, El.Eval.run(Nat.add(n, m), ds, Some{t}), El.Eval.run(m, ds, t1), Some{v},
    run.add(n, m, ds, Some{t}),
    (%Equal.sym(Maybe<Bk.Term>, t1, Some{u}, e) : {El.Eval.run(m, ds, _) == Some{v} : Maybe<Bk.Term>}; g : {El.Eval.run(m, ds, t1) == Some{v} : Maybe<Bk.Term>})))
