import Base
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./state.bend as S
import ./items.bend as I

# Laws
# ====
#
# What the solver cannot see in a book, since the emission puts a term in the place of each def with no body: a law
# that nothing fills, and a foreign def.

def Tld.check(t: Maybe<&2, T.Tld>, k: U32) -> S.C(Unit):
  match t:
    case Some{T.Def{_, _, _, _, None{}, _, False{}, False{}, _, _}}:
      S.C.bad(Unit, k, "a def for this law (it is open)")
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

# whether each law of the book has its def
def Book.laws() -> S.C(Unit):
  S.C.bind(T.Book, Unit, S.C.book, b => Laws.go(T.Book.names(b)))

# Foreign defs
# ------------

def Tld.is_foreign(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Def{_, _, _, _, _, _, f, _, _, _}}:
      f
    case _:
      False{}

def Foreign.go(ks: List<&2, U32>) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{+k, r}:
      do S.C<Unit>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        m : S.Em <- I.Em.get
        S.C.need(Bool.not(Bool.and(Tld.is_foreign(t), Maybe.is_some(&2, U32, I.Em.name(m, k)))), k, "a body in Bend (a foreign def has none)")
        Foreign.go(r)

# whether no foreign def is in the book that went out
def Book.no_foreign() -> S.C(Unit):
  S.C.bind(T.Book, Unit, S.C.book, b => Foreign.go(T.Book.names(b)))
