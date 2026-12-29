import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ./state.bend as S
import ./data.bend as C
import ./items.bend as I
import ../../Shared/tree.bend as Tr

# The first instances
# ===================
#
# The ~ arguments of each instance of a template, in the order in which bend/bend2/bend.ts makes them: it checks the defs
# in the order of the book, and the body of an instance at the first call of it. Only a call that runs makes one, and
# none in the text of a template does. safe.ts (inst_pick) takes the models of a template's constants from the first one
# that fits, so the names of the copies depend on this order.

# a call of the template k at the ~ arguments xs
type Call is Data:
  Call{k: U32, xs: T.Term}

# ins: the arguments of each template's instances, the last one first; seen: the keys of the instances
type Firsts is Data:
  Firsts{ins: Tr.Tree<Maybe<&2, List<&2, T.Term>>>, seen: Tr.Tree<Maybe<&2, Bool>>}

def Firsts.of(f: Firsts, k: U32) -> List<&2, T.Term>:
  match f:
    case Firsts{ins, _}:
      List.reverse(&2, T.Term, Maybe.default(&2, List<&2, T.Term>, Tr.Tree.get(~List<&2, T.Term>, ins, k), Nil{}))

def Firsts.add(f: Firsts, +k: U32, xs: T.Term, key: U32) -> Firsts:
  match f:
    case Firsts{+ins, seen}:
      Firsts{Tr.Tree.add(~List<&2, T.Term>, ins, k, Con{xs, Maybe.default(&2, List<&2, T.Term>, Tr.Tree.get(~List<&2, T.Term>, ins, k), Nil{})}),
        Tr.Tree.add(~Bool, seen, key, True{})}

def Firsts.has(f: Firsts, key: U32) -> Bool:
  match f:
    case Firsts{_, seen}:
      Maybe.is_some(&2, Bool, Tr.Tree.get(~Bool, seen, key))

# The calls that run
# ------------------

def Term.look(t: T.Term) -> T.Term:
  H.Term.seen(H.Heap.first, t)

# the type A past n parameters
def Type.drop(n: Nat, A: T.Term) -> T.Term:
  match n A:
    case 1n+p T.All{_, _, _, _, B}:
      Type.drop(p, Term.look(B))
    case _ A:
      A

# the type of the fields of the constructor k
def Fields.type(t: Maybe<&2, T.Tld>, k: U32) -> T.Term:
  match t:
    case Some{T.Dat{n, _, _, cs, _, _}}:
      Type.drop(n, Term.look(Maybe.default(&2, T.Term, Maybe.map(&2, T.Con, T.Term, c => C.Cst.type(c), C.Cons.find(cs, k)), T.Hol{})))
    case _:
      T.Hol{}

def Own.data(o: Maybe<&2, T.Own>) -> U32:
  match o:
    case Some{T.Own{_, d}}:
      d
    case None{}:
      0

type Job is Data:
  # a term, and one with its first node in sight
  Job.term{t: T.Term}
  Job.node{t: T.Term}
  # the head t of a call, on xs
  Job.call{t: T.Term, xs: T.Term}
  # the arguments xs along the type A. What A does not say runs
  Job.args{xs: T.Term, A: T.Term}
  Job.lets{bs: T.Term}

# the calls of templates that run in j, the first one first, and then cs
def Calls.go(n: Nat, j: Job, +bk: T.Book, cs: List<&2, Call>) -> List<&2, Call>:
  match n j:
    case 1n+p Job.term{t}:
      Calls.go(p, Job.node{Term.look(t)}, bk, cs)
    case 1n+p Job.node{T.Ref{k}}:
      Calls.go(p, Job.call{T.Ref{k}, T.End{}}, bk, cs)
    case 1n+p Job.node{T.Ap{f, x}}:
      Calls.go(p, Job.call{Term.look(f), T.Term.args1(x)}, bk, cs)
    case 1n+p Job.node{T.Lam{_, i, e, f}}:
      Calls.go(p, Job.term{T.Term.at(i, T.Var{0}, e, f)}, bk, cs)
    case 1n++p Job.node{T.Let{+bs, e, f}}:
      Calls.go(p, Job.lets{bs}, bk, Calls.go(p, Job.term{T.Term.with(H.Lets.env(bs, 0, e), f)}, bk, cs))
    case 1n++p Job.node{T.Min{a, b}}:
      Calls.go(p, Job.term{a}, bk, Calls.go(p, Job.term{b}, bk, cs))
    case 1n+p Job.node{T.Adt{k, xs, _}}:
      Calls.go(p, Job.args{xs, I.Tld.type(T.Book.tld(bk, k))}, bk, cs)
    case 1n+p Job.node{T.Ctr{+k, xs}}:
      Calls.go(p, Job.args{xs, Fields.type(T.Book.tld(bk, Own.data(T.Book.own(bk, k))), k)}, bk, cs)
    case 1n++p Job.node{T.Mat{_, h, m}}:
      Calls.go(p, Job.term{h}, bk, Calls.go(p, Job.term{m}, bk, cs))
    case 1n++p Job.node{T.Rwt{e, _, f}}:
      Calls.go(p, Job.term{e}, bk, Calls.go(p, Job.term{f}, bk, cs))
    case 1n+p Job.node{T.Ann{x, _}}:
      Calls.go(p, Job.term{x}, bk, cs)
    case 1n+p Job.node{T.At{x, _}}:
      Calls.go(p, Job.term{x}, bk, cs)
    case 1n+p Job.call{T.Ap{f, x}, xs}:
      Calls.go(p, Job.call{Term.look(f), T.Arg{x, xs}}, bk, cs)
    case 1n++p Job.call{T.Ref{+k}, +xs}:
      +d = T.Book.tld(bk, k)
      +x = I.Tld.x(d)
      +r = Calls.go(p, Job.args{T.Term.drop(x, xs), Type.drop(x, Term.look(I.Tld.type(d)))}, bk, cs)
      Bool.pick(List<&2, Call>, Nat.is_eq(x, 0n), r, Con{Call{k, T.Term.take(x, xs)}, r})
    case 1n++p Job.call{f, xs}:
      Calls.go(p, Job.node{f}, bk, Calls.go(p, Job.args{xs, T.Hol{}}, bk, cs))
    case 1n+p Job.args{T.Arg{_, xs}, T.All{Bk.Quan.Q0{}, _, _, _, B}}:
      Calls.go(p, Job.args{xs, Term.look(B)}, bk, cs)
    case 1n++p Job.args{T.Arg{x, xs}, T.All{_, _, _, _, B}}:
      Calls.go(p, Job.term{x}, bk, Calls.go(p, Job.args{xs, Term.look(B)}, bk, cs))
    case 1n++p Job.args{T.Arg{x, xs}, _}:
      Calls.go(p, Job.term{x}, bk, Calls.go(p, Job.args{xs, T.Hol{}}, bk, cs))
    case 1n+p Job.lets{T.Bind{Bk.Quan.Q0{}, _, _, bs}}:
      Calls.go(p, Job.lets{bs}, bk, cs)
    case 1n++p Job.lets{T.Bind{_, _, v, bs}}:
      Calls.go(p, Job.term{v}, bk, Calls.go(p, Job.lets{bs}, bk, cs))
    case _ _:
      cs

def Calls.of(t: T.Term, bk: T.Book) -> List<&2, Call>:
  Calls.go(H.Fuel, Job.term{t}, bk, Nil{})

# The instances
# -------------

# the body of the template t at the ~ arguments xs
def Body.at(t: Maybe<&2, T.Tld>, xs: T.Term) -> T.Term:
  T.Term.apps(xs, I.Tld.body(t))

# the calls cs make their instances, each of them with those in its body. depth: how many more may stand in each other: the
# emission refuses the program that has more
def Firsts.calls(n: Nat, depth: Nat, cs: List<&2, Call>, +bk: T.Book, +f: Firsts) -> S.C(Firsts):
  match n depth cs:
    case 1n++p 1n++d Con{Call{+k, xs}, r}:
      do S.C<Firsts>:
        +ys : T.Term = H.Term.lower(~False{}, H.Fuel, H.Heap.first, T.Nul{}, xs, 0)
        +key : U32 <- S.C.key(K.tag(9, K.num(k, K.Term.key(ys, Nil{}))))
        g : Firsts <- S.C.if(Firsts, Firsts.has(f, key), u => S.C.pure(Firsts, f),
          u => Firsts.calls(p, d, Calls.of(Body.at(T.Book.tld(bk, k), ys), bk), bk, Firsts.add(f, k, ys, key)))
        Firsts.calls(p, 1n+d, r, bk, g)
    case _ _ _:
      S.C.pure(Firsts, f)

# the body of a def whose text makes instances: it is no template, and the source wrote it. Base's defs name no template
# of the source
def Tld.runs(t: Maybe<&2, T.Tld>, +i: U32) -> T.Term:
  match t:
    case Some{T.Def{_, 0n, _, _, Some{v}, _, _, False{}, at, _}}:
      Bool.pick(T.Term, U32.is_eq(at, i), v, T.Hol{})
    case _:
      T.Hol{}

# the instances that the defs ks make. i: the place of the first one
def Firsts.go(ks: List<&2, U32>, +i: U32, +bk: T.Book, +f: Firsts) -> S.C(Firsts):
  match ks:
    case Nil{}:
      S.C.pure(Firsts, f)
    case Con{k, r}:
      do S.C<Firsts>:
        g : Firsts <- Firsts.calls(H.Fuel, 64n, Calls.of(Tld.runs(T.Book.tld(bk, k), i), bk), bk, f)
        Firsts.go(r, U32.add(i, 1), bk, g)

def Firsts.of_book(+bk: T.Book) -> S.C(Firsts):
  Firsts.go(T.Book.names(bk), 0, bk, Firsts{Tr.Tree.none{}, Tr.Tree.none{}})

# Arguments that fit
# ------------------
#
# An instance's arguments were checked where they do not run, but a model runs: there each variable has its quantity.
# A λ that uses each of its variables once at most, and binds no other one, fits with no look at its types.

# how often t names the variable i
def Uses.of(t: T.Term, +i: U32) -> Nat:
  match t:
    case T.Var{j}:
      Bool.pick(Nat, U32.is_eq(i, j), 1n, 0n)
    case T.Ap{f, x}:
      Nat.add(Uses.of(f, i), Uses.of(x, i))
    case T.Arg{x, r}:
      Nat.add(Uses.of(x, i), Uses.of(r, i))
    case T.Ctr{_, xs}:
      Uses.of(xs, i)
    case T.Adt{_, xs, _}:
      Uses.of(xs, i)
    case T.Lam{_, _, _, f}:
      Uses.of(f, i)
    case _:
      0n

# whether t has only calls, constructors and datatypes, and does not name k
def Term.is_simple(t: T.Term, +k: U32) -> Bool:
  match t:
    case T.Ref{j}:
      U32.is_ne(j, k)
    case T.Ap{f, x}:
      Bool.and(Term.is_simple(f, k), Term.is_simple(x, k))
    case T.Arg{x, r}:
      Bool.and(Term.is_simple(x, k), Term.is_simple(r, k))
    case T.Ctr{_, xs}:
      Term.is_simple(xs, k)
    case T.Adt{_, xs, _}:
      Term.is_simple(xs, k)
    case T.Var{_}:
      True{}
    case T.Qan{_}:
      True{}
    case T.Num{_}:
      True{}
    case T.Wrd{_, _}:
      True{}
    case T.Rfl{}:
      True{}
    case T.End{}:
      True{}
    case _:
      False{}

def Fun.is_live(m: Maybe<&2, S.Fun>) -> Bool:
  match m:
    case Some{f}:
      Bool.not(T.Quan.is_none(S.Fun.quan(f)))
    case None{}:
      False{}

def Fun.after(m: Maybe<&2, S.Fun>, x: T.Term) -> T.Term:
  match m:
    case Some{f}:
      S.Fun.at(f, x)
    case None{}:
      T.Hol{}

# whether the ~ argument t of the template k, of the type A, fits with no question
def Arg.is_plain(t: T.Term, A: T.Term, +k: U32) -> S.C(Bool):
  match t:
    case T.Lam{_, +i, _, +f}:
      do S.C<Bool>:
        m : Maybe<&2, S.Fun> <- S.C.fun(A)
        +m : Maybe<&2, S.Fun> = m
        S.C.if(Bool, Bool.and(Fun.is_live(m), Nat.is_lt(Uses.of(f, i), 2n)), u => Arg.is_plain(f, Fun.after(m, T.Var{i}), k), u => S.C.pure(Bool, False{}))
    case t:
      S.C.pure(Bool, Term.is_simple(t, k))
