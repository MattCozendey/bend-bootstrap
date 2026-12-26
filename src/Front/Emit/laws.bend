import Base
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S

# Laws
# ====
#
# What the solver cannot see in a book, since the emission puts a term in the place of each def with no body: a law
# that nothing fills, and a foreign def that returns no IO.

# Foreign defs
# ------------

def Is.io(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Def{_, _, _, _, _, _, _, True{}, _, _}}:
      True{}
    case _:
      False{}

def Foreign.head(t: T.Term, k: U32) -> S.C(Unit):
  match t:
    case T.Ref{+j}:
      do S.C<Unit>:
        d : Maybe<&2, T.Tld> <- S.C.tld(X.K.IO)
        S.C.need(Bool.and(U32.is_eq(j, X.K.IO), Is.io(d)), k, "a foreign def that returns IO(..)")
    case _:
      S.C.bad(Unit, k, "a foreign def that returns IO(..)")

# whether the type t of the foreign def k ends in Base's IO, written there
def Foreign.go(n: Nat, t: T.Term, +k: U32, +d: U32) -> S.C(Unit):
  match n t:
    case 1n+p T.All{_, i, _, e, B}:
      S.C.bind(T.Term, Unit, S.C.strip(T.Term.at(i, T.Var{d}, e, B)), u => Foreign.go(p, u, k, U32.add(d, 1)))
    case _ t:
      do S.C<Unit>:
        h : T.Term <- S.C.strip(T.Spine.head(T.Term.spine(t, T.End{})))
        Foreign.head(h, k)

# Declarations
# ------------

def Law.check(v: Maybe<&2, T.Term>, +k: U32, A: T.Term, b: Bool, +f: Bool) -> S.C(Unit):
  match v:
    case Some{_}:
      S.C.pure(Unit, Unit{})
    case None{}:
      do S.C<Unit>:
        S.C.need(Bool.or(b, f), k, "a def for this law (it is open)")
        S.C.if(Unit, f, u => S.C.bind(T.Term, Unit, S.C.strip(A), t => Foreign.go(1000000n, t, k, 0)), u => S.C.pure(Unit, Unit{}))

def Tld.check(t: Maybe<&2, T.Tld>, k: U32) -> S.C(Unit):
  match t:
    case Some{T.Def{_, _, _, A, v, _, f, b, _, _}}:
      Law.check(v, k, A, b, f)
    case _:
      S.C.pure(Unit, Unit{})

def Laws.go(ks: List<&2, U32>) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{+k, r}:
      do S.C<Unit>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        Tld.check(t, k)
        Laws.go(r)

# whether each law of the book has its def, and each foreign def returns IO
def Book.laws() -> S.C(Unit):
  S.C.bind(T.Book, Unit, S.C.book, b => Laws.go(T.Book.names(b)))
