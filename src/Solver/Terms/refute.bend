import Base
import ../../Book/impl.bend as Bk
import ./impl.bend as T
import ./subst.bend as S
import ./machine.bend as M
import ./check.bend as K

# Refute
# ======
#
# A search for a counterexample of a law ∀ variables. {a == b : T}: small values of the types of
# the variables, at which the two sides do not convert. What it gives is a hint: it is a fact
# only when a check of the counterexample accepts it.

# Types
# -----

# what is left of a list of the small values of a type. depth: how many pairs a value may
# have, one inside the other
type Vals is Data:
  # the values of the type A
  Vals.type{depth: Nat, A: T.Tm}
  Vals.head{depth: Nat, W: Maybe<&2, T.Tm>}
  # the pairs of each of the values xs with each value of B at it
  Vals.pairs{depth: Nat, q: Bk.Quan, xs: List<&2, T.Tm>, B: T.Tm}

# what is left of a search. args: the values of the variables so far, the last one first
type Search is Data:
  # the law A
  Search.law{A: T.Tm, args: List<&2, T.Tm>}
  Search.head{W: Maybe<&2, T.Tm>, args: List<&2, T.Tm>}
  # the law P at each of the values vs of its first variable
  Search.vals{vs: List<&2, T.Tm>, P: T.Tm, args: List<&2, T.Tm>}

# Small values
# ------------

def Tms.join(a: List<&2, T.Tm>, b: List<&2, T.Tm>) -> List<&2, T.Tm>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      Con{x, Tms.join(rest, b)}

def Tms.take(n: Nat, xs: List<&2, T.Tm>) -> List<&2, T.Tm>:
  match n xs:
    case 0n _:
      Nil{}
    case _ Nil{}:
      Nil{}
    case 1n+m Con{x, rest}:
      Con{x, Tms.take(m, rest)}

def Tms.labels(ks: List<&2, T.Label>) -> List<&2, T.Tm>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{T.Tm.Lab{k}, Tms.labels(rest)}

# the pairs of x with each of ys
def Tms.pairs(+q: Bk.Quan, +x: T.Tm, ys: List<&2, T.Tm>) -> List<&2, T.Tm>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      Con{T.Tm.Tup{q, x, y}, Tms.pairs(q, x, rest)}

# at most 4 small closed values of a type, the smallest first: the labels of an enum, and the
# pairs of a pair type, with at most depth pairs one inside the other. A type of another form
# has none here
def Vals.go(n: Nat, +tb: M.Table<T.Tm>, job: Vals) -> List<&2, T.Tm>:
  match n job:
    case 0n _:
      Nil{}
    case 1n+m Vals.type{depth, A}:
      Vals.go(m, tb, Vals.head{depth, K.Wnf.head(K.Check.wnf(tb, K.Ctx.nil(), A, Nil{}))})
    case 1n+_ Vals.head{_, Some{T.Tm.Enu{ks}}}:
      Tms.take(4n, Tms.labels(ks))
    case 1n++m Vals.head{1n++d, Some{T.Tm.Sig{q, A, B}}}:
      Tms.take(4n, Vals.go(m, tb, Vals.pairs{d, q, Vals.go(m, tb, Vals.type{d, A}), B}))
    case 1n++m Vals.pairs{+depth, +q, Con{+x, rest}, +B}:
      Tms.join(
        Tms.pairs(q, x, Vals.go(m, tb, Vals.type{depth, S.Tm.inst(B, x)})),
        Vals.go(m, tb, Vals.pairs{depth, q, rest, B})
      )
    case _ _:
      Nil{}

# The search
# ----------

def Res.is_no(r: K.Res) -> Bool:
  match r:
    case K.Res.no{}:
      True{}
    case _:
      False{}

def Found.if(differ: Bool, args: List<&2, T.Tm>) -> Maybe<&2, List<&2, T.Tm>>:
  match differ:
    case True{}:
      Some{args}
    case False{}:
      None{}

def Found.or(a: Maybe<&2, List<&2, T.Tm>>, b: Unit -> Maybe<&2, List<&2, T.Tm>>) -> Maybe<&2, List<&2, T.Tm>>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b(Unit{})

# values of the variables of the law at which its two sides do not convert, the last variable
# first: the first ones that the search finds
def Search.go(n: Nat, +tb: M.Table<T.Tm>, job: Search) -> Maybe<&2, List<&2, T.Tm>>:
  match n job:
    case 0n _:
      None{}
    case 1n+m Search.law{A, args}:
      Search.go(m, tb, Search.head{K.Wnf.head(K.Check.wnf(tb, K.Ctx.nil(), A, Nil{})), args})
    case 1n+m Search.head{Some{T.Tm.All{_, D, P}}, args}:
      Search.go(m, tb, Search.vals{Vals.go(400n, tb, Vals.type{7n, D}), P, args})
    case 1n+_ Search.head{Some{T.Tm.Eql{a, b, _}}, args}:
      Found.if(Res.is_no(K.Check.conv(tb, K.Ctx.nil(), a, b, Nil{})), args)
    case 1n++m Search.vals{Con{+v, rest}, +P, +args}:
      Found.or(
        Search.go(m, tb, Search.law{S.Tm.inst(P, v), Con{v, args}}),
        u => Search.go(m, tb, Search.vals{rest, P, args})
      )
    case _ _:
      None{}

# a counterexample of the law A, with each def unfolding by the table tb
def Refute.of(tb: M.Table<T.Tm>, A: T.Tm) -> Maybe<&2, List<&2, T.Tm>>:
  Search.go(4000n, tb, Search.law{A, Nil{}})
