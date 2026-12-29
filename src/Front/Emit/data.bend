import Base
import ../../Book/impl.bend as Bk
import ../../Shared/set.bend as Se
import ../Term/impl.bend as T
import ./state.bend as S

# Datatypes and telescopes
# ========================
#
# What a datatype, a constructor and a function type of the source say, for the emission. Nothing here judges a
# term: only the solver does.

# Datatypes
# ---------

def U32s.has(ks: List<&2, U32>, k: U32) -> Bool:
  Se.U32s.has(ks, k)

# a datatype at a type: how many parameters it has, and the constructors that are left
type Data_ is Data:
  Fam{n: Nat, cs: List<&2, T.Con>}

def Cons.keep(gone: Bool, c: T.Con, r: List<&2, T.Con>) -> List<&2, T.Con>:
  match gone:
    case True{}:
      r
    case False{}:
      Con{c, r}

# whether the constructor k is one of r, when it is not the next one of them (hit)
def Cons.gone(hit: Bool, +r: List<&2, U32>, k: U32) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      U32s.has(r, k)

# cs without the constructors of r. rest: those of r that cs did not meet yet. A match mostly takes its cases in the order
# of the constructors, so the next one of rest is most often the one at hand, and another looks in all of r
def Cons.left.go(cs: List<&2, T.Con>, rest: List<&2, U32>, +r: List<&2, U32>) -> List<&2, T.Con>:
  match cs rest:
    case Nil{} _:
      Nil{}
    case Con{T.Cst{+k, n, X}, cs} Con{+j, +more}:
      +hit = U32.is_eq(j, k)
      Cons.keep(Cons.gone(hit, r, k), T.Cst{k, n, X}, Cons.left.go(cs, Bool.pick(List<&2, U32>, hit, more, Con{j, more}), r))
    case left Nil{}:
      left

def Cons.left(cs: List<&2, T.Con>, +r: List<&2, U32>) -> List<&2, T.Con>:
  Cons.left.go(cs, r, r)

def Tld.is_data(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Dat{_, _, _, _, _, _}}:
      True{}
    case _:
      False{}

# whether t is a datatype with parameters
def Tld.is_family(t: Maybe<&2, T.Tld>) -> Bool:
  match t:
    case Some{T.Dat{1n+_, _, _, _, _, _}}:
      True{}
    case _:
      False{}

def Fam.of(t: Maybe<&2, T.Tld>, r: List<&2, U32>, k: U32) -> S.C(Data_):
  match t:
    case Some{T.Dat{n, _, _, cs, _, _}}:
      S.C.pure(Data_, Fam{n, Cons.left(cs, r)})
    case _:
      S.C.bad(Data_, k, "a declared datatype")

def C.fam(j: U32, r: List<&2, U32>, k: U32) -> S.C(Data_):
  S.C.bind(Maybe<&2, T.Tld>, Data_, S.C.tld(j), t => Fam.of(t, r, k))

def Fam.cs(f: Data_) -> List<&2, T.Con>:
  match f:
    case Fam{_, cs}:
      cs

def Fam.n(f: Data_) -> Nat:
  match f:
    case Fam{n, _}:
      n

def Cons.find.if(hit: Bool, c: T.Con, rest: Unit -> Maybe<&2, T.Con>) -> Maybe<&2, T.Con>:
  match hit:
    case True{}:
      Some{c}
    case False{}:
      rest(Unit{})

def Cons.find(cs: List<&2, T.Con>, +k: U32) -> Maybe<&2, T.Con>:
  match cs:
    case Nil{}:
      None{}
    case Con{T.Cst{+j, n, X}, r}:
      Cons.find.if(U32.is_eq(j, k), T.Cst{j, n, X}, u => Cons.find(r, k))

def Cst.n(c: T.Con) -> Nat:
  match c:
    case T.Cst{_, n, _}:
      n

def Cst.type(c: T.Con) -> T.Term:
  match c:
    case T.Cst{_, _, X}:
      X

# a datatype that a type is, with its arguments and without the constructors r
type Inst_ is Data:
  At{k: U32, xs: T.Term, r: List<&2, U32>}

# The goal of an arm
# ------------------

# the environment of the parameters xs of the constructor type A, before e; and what follows the parameters
type Opened is Data:
  Opened{e: T.Term, A: T.Term}

def Con.open(xs: T.Term, A: T.Term, e: T.Term) -> Opened:
  match xs A:
    case T.Arg{x, r} T.All{_, i, _, _, B}:
      Con.open(r, B, T.Env.bind(i, x, e))
    case _ A:
      Opened{e, A}

# a field of q, of what is matched at s
def Quan.field(q: Bk.Quan, +s: Bk.Quan) -> Bk.Quan:
  match q:
    case Bk.Quan.Q0{}:
      Bk.Quan.Q0{}
    case Bk.Quan.Q1{}:
      s
    case Bk.Quan.Q2{}:
      T.Quan.add(s, s)

# the function type from the fields A of the constructor k to its goal, which the variable B.f gives. xs: the
# fields so far, the last one first; s: the quantity of what is matched
def Goal.fields(A: T.Term, +k: U32, +s: Bk.Quan, xs: T.Term) -> T.Term:
  match A:
    case T.All{+q, +i, A, _, B}:
      T.All{Quan.field(q, s), i, A, T.Nul{},
        Goal.fields(B, k, s, T.Arg{T.Var{i}, xs})}
    case _:
      T.Ap{T.Var{S.B.f}, T.Ctr{k, T.Term.rev(xs, T.End{})}}

def Goal.opened(o: Opened, k: U32, s: Bk.Quan, f: T.Term) -> T.Term:
  match o:
    case Opened{e, A}:
      T.Sus{T.Bnd{S.B.f, f, e}, Goal.fields(A, k, s, T.End{})}

# the type of the arm of the constructor c: from its fields, at the parameters ps, to the result of f at it
def Goal.arm(c: T.Con, ps: T.Term, s: Bk.Quan, f: S.Fun) -> T.Term:
  match c:
    case T.Cst{k, _, A}:
      Goal.opened(Con.open(ps, A, T.Nul{}), k, s, S.Fun.lam(f))

# f, from the datatype a without one more constructor
def Goal.rest(f: S.Fun, a: Inst_, k: U32) -> T.Term:
  match f a:
    case S.Fun{q, i, _, e, B} At{j, xs, r}:
      T.All{q, i, T.Adt{j, xs, List.append(&2, U32, r, [k])}, e, B}

# Types
# -----

def Tele.quans.if(m: Maybe<&2, S.Fun>, f: S.Fun -> S.C(List<&2, Bk.Quan>)) -> S.C(List<&2, Bk.Quan>):
  match m:
    case Some{g}:
      f(g)
    case None{}:
      S.C.pure(List<&2, Bk.Quan>, Nil{})

# the quantities of the parameters of the type A
def Tele.quans(n: Nat, A: T.Term, +d: U32) -> S.C(List<&2, Bk.Quan>):
  match n:
    case 0n:
      S.C.pure(List<&2, Bk.Quan>, Nil{})
    case 1n+p:
      S.C.bind(Maybe<&2, S.Fun>, List<&2, Bk.Quan>, S.C.fun(A), m => Tele.quans.if(m, f => do S.C<List<&2, Bk.Quan>>:
        +g : S.Fun = f
        qs : List<&2, Bk.Quan> <- Tele.quans(p, S.Fun.at(g, T.Var{d}), U32.add(d, 1))
        return Con{S.Fun.quan(g), qs}))

def Term.is_mat(t: T.Term) -> Bool:
  match t:
    case T.Mat{_, _, _}:
      True{}
    case _:
      False{}

# an equation, with its sides and their type
type Equ is Data:
  Equ{a: T.Term, b: T.Term, X: T.Term}
