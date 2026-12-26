import Base
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ./state.bend as S
import ./impl.bend as C

# The check of a book
# ===================
#
# book_valid of bend/bend2/bend.ts: the declarations one after the other. All types are known from the start,
# and the body of a def only after its own place.

def St.first(bk: T.Book, ns: X.Names) -> S.St:
  S.St{H.Heap.first, bk, ns, 0, False{}, S.Insts{Nm.Trie.empty{}, T.Tip{}, T.Tip{}, Nil{}},
    S.Em{Nil{}, T.Tip{}, T.Tip{}, Nil{}, T.Tip{}, T.Tip{}, Nil{}, False{}, T.Tip{}, T.Tip{}}}

def Type_.check(A: T.Term, G: T.Term, c: C.Place) -> S.C(C.Res):
  C.Check.go(H.Fuel, C.Job.check{A, T.Q0{}, G}, c)

# Datatypes
# ---------

# the parameters of the type A bound, the first one at the level of c; and what it ends in
type Tip_ is Data:
  Tip_{c: C.Place, A: T.Term}

def Params.open(n: Nat, A: T.Term, c: C.Place) -> S.C(Tip_):
  match n:
    case 0n:
      S.C.pure(Tip_, Tip_{c, A})
    case 1n+p:
      +e = c
      do S.C<Tip_>:
        +f : S.Fun <- S.C.head(A)
        Params.open(p, S.Fun.at(f, T.Var{C.Place.d(e)}), C.Place.bind(e, S.Fun.quan(f), S.Fun.dom(f)))

def Tip_.type(t: Tip_) -> T.Term:
  match t:
    case Tip_{_, A}:
      A

def Kind.need(t: T.Term, k: U32) -> S.C(T.Term):
  match t:
    case T.Typ{g}:
      S.C.pure(T.Term, T.Typ{g})
    case _:
      S.C.bad(T.Term, k, "a kind (type K<..> is Kind(g))")

# the kind that the domain of a binder of q must have. field: it is one of a constructor, of a type of the kind K
def Field.kind(field: Bool, q: T.Quan, K: T.Term) -> T.Term:
  match field q:
    case True{} T.Q1{}:
      K
    case _ q:
      T.Typ{T.Qan{q}}

# the parameters n, and then the fields m, of the constructor type A
def Con.check(l: Nat, n: Nat, m: Nat, A: T.Term, +K: T.Term, +c: C.Place) -> S.C(Unit):
  match l n m:
    case 1n+l 1n+n m:
      do S.C<Unit>:
        +f : S.Fun <- S.C.head(A)
        r : C.Res <- Type_.check(S.Fun.dom(f), Field.kind(False{}, S.Fun.quan(f), K), c)
        Con.check(l, n, m, S.Fun.at(f, T.Var{C.Place.d(c)}), K, C.Place.bind(c, S.Fun.quan(f), S.Fun.dom(f)))
    case 1n+l 0n 1n+m:
      do S.C<Unit>:
        +f : S.Fun <- S.C.head(A)
        r : C.Res <- Type_.check(S.Fun.dom(f), Field.kind(True{}, S.Fun.quan(f), K), c)
        Con.check(l, 0n, m, S.Fun.at(f, T.Var{C.Place.d(c)}), K, C.Place.bind(c, S.Fun.quan(f), S.Fun.dom(f)))
    case _ _ _:
      S.C.pure(Unit, Unit{})

def Cons.check(cs: List<&2, T.Con>, +n: Nat, +K: T.Term) -> S.C(Unit):
  match cs:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{T.Cst{k, +m, A}, r}:
      do S.C<Unit>:
        Con.check(1n+Nat.add(n, m), n, m, A, K, C.Place.of(k, False{}))
        Cons.check(r, n, K)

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

# the checked body of the def k
def Def.check(+k: U32, n: Nat, ks: List<&2, U32>, A: T.Term, v: T.Term, +u: Bool) -> S.C(T.Term):
  S.C.bind(C.Res, T.Term, C.Check.go(H.Fuel, C.Job.def{k, n, ks, A, v, u, 0n}, C.Place.of(k, u)), r => S.C.pure(T.Term, C.Res.tm(r)))

def Body.check(v: Maybe<&2, T.Term>, +k: U32, n: Nat, ks: List<&2, U32>, A: T.Term, u: Bool, b: Bool, +f: Bool) -> S.C(Unit):
  match v:
    case Some{v}:
      S.C.bind(T.Term, Unit, Def.check(k, n, ks, A, v, u), t => S.C.pure(Unit, Unit{}))
    case None{}:
      do S.C<Unit>:
        S.C.need(Bool.or(b, f), k, "a def for this law (it is open)")
        S.C.if(Unit, f, u => S.C.bind(T.Term, Unit, S.C.strip(A), t => Foreign.go(1000000n, t, k, 0)), u => S.C.pure(Unit, Unit{}))

# the declaration k at the place i. A name can be declared twice: a law, and then its def
def Tld.check(t: Maybe<&2, T.Tld>, +k: U32, +i: U32) -> S.C(Unit):
  match t:
    case Some{T.Dat{+n, _, +A, cs, _, _}}:
      do S.C<Unit>:
        r : C.Res <- Type_.check(A, C.Univ, C.Place.of(k, False{}))
        o : Tip_ <- Params.open(n, A, C.Place.of(k, False{}))
        t : T.Term <- S.C.wnf(Tip_.type(o))
        K : T.Term <- Kind.need(t, k)
        Cons.check(cs, n, K)
    case Some{T.Def{n, _, ks, +A, v, +u, b_f, b, at, _}}:
      do S.C<Unit>:
        r : C.Res <- Type_.check(A, C.Univ, C.Place.of(k, u))
        S.C.if(Unit, U32.is_eq(at, i), w => Body.check(v, k, n, ks, A, u, b, b_f), w => S.C.pure(Unit, Unit{}))
    case None{}:
      S.C.bad(Unit, k, "a declaration")

# the next declaration, with no cell left of the one before
def Event.start(i: U32) -> S.C(Unit):
  s => S.Got{S.St.at(S.St.with_heap(s, H.Heap.first), i, False{}), Unit{}}

def Book.go(ks: List<&2, U32>, +i: U32) -> S.C(Unit):
  match ks:
    case Nil{}:
      S.C.pure(Unit, Unit{})
    case Con{+k, r}:
      do S.C<Unit>:
        Event.start(i)
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        Tld.check(t, k, i)
        Book.go(r, U32.add(i, 1))

def Book.order(b: T.Book) -> List<&2, U32>:
  match b:
    case T.Book{_, _, o, _}:
      List.reverse(&2, U32, o)

# whether each declaration of the book is right
def Book.check() -> S.C(Unit):
  S.C.bind(T.Book, Unit, S.C.book, b => Book.go(Book.order(b), 0))
