import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/wnf.bend as W
import ./kernel.bend as Kr
import ./solve.bend as Q

# The state of the emission
# =========================

# defs that call each other, as one def: k, the members (k first), and the quantities of the parameters that
# all of them start with
type Group is Data:
  Group{k: U32, ms: List<&2, U32>, qs: List<&2, T.Quan>}

# a def, or the group of the def k if g, at its specialized arguments: an Arg list with Nul for each other one.
# Such a column is the normal form of the argument. With an At in place of the list, it is no def, but what the source has as
# a ~ argument of k, which the solver judges (Arg.ask)
type Item is Data:
  Item{key: U32, k: U32, g: Bool, cols: T.Term}

# What the emission knows (Emit/impl.bend).
# out: the defs that are out, the last one first; nm: the kernel's name of each item; seen: the
# items that are out or going out; todo: the items that are named, but not out; taken: the kernel's names that
# are taken; gs: the group of a def; st: the items that are going out, the inner one first; grew: a group that
# was out already has a new member; cs: the constants of templates, by place and type; fin: whether a type has
# a finite long form
type Em is Data:
  Em{out: List<&2, Kr.Def>, nm: T.Tab<U32>, seen: T.Tab<Bool>, todo: List<&2, Item>, taken: T.Tab<Bool>,
    gs: T.Tab<Group>, st: List<&2, Item>, grew: Bool, cs: T.Tab<U32>, fin: T.Tab<Bool>}

# now, model: what of the book shows (Eval/wnf.bend); said: whether each type that the source wrote goes out, so that the solver
# judges it. Without it, those go out that the kernel needs, as in a book of `bend -o`
type St is Data:
  St{h: H.Heap, bk: T.Book, ns: X.Names, now: U32, model: Bool, said: Bool, em: Em, tt: T.Tab<U32>}

type Exn is Data:
  # the def k is refused
  Exn.bad{k: U32, why: String}
  # the kernel cannot say it. open: a ~ argument depends on a value of the run
  Exn.out{open: Bool, why: String}
  # the item key and what goes out in it call each other
  Exn.group{key: U32}
  # no term was found for the type of the def k, which has no body
  Exn.model{k: U32}
  # the call goes again, through its group
  Exn.again{}

# the state, and the solver's store (solve.bend), which has one owner. Each step hands them on as one value: two
# cost every step
type Run is Type:
  Run{s: St, v: Q.Ses}

type Out<-A: Data> is Type:
  Got{w: Run, a: A}
  Exc{w: Run, x: Exn}

def C(A: Data) -> Type:
  Run -> Out<A>

def C.pure(-A: Data, x: A) -> C(A):
  w => Got{w, x}

def C.bind.go(-A: Data, -B: Data, r: Out<A>, f: A -> C(B)) -> Out<B>:
  match r:
    case Got{w, a}:
      f(a)(w)
    case Exc{w, x}:
      Exc{w, x}

def C.bind(-A: Data, -B: Data, m: C(A), f: A -> C(B)) -> C(B):
  w => C.bind.go(A, B, m(w), f)

def C.if(-A: Data, c: Bool, yes: Unit -> C(A), no: Unit -> C(A)) -> C(A):
  match c:
    case True{}:
      yes(Unit{})
    case False{}:
      no(Unit{})

def C.catch.go(-A: Data, r: Out<A>, f: Exn -> C(A)) -> Out<A>:
  match r:
    case Got{w, a}:
      Got{w, a}
    case Exc{w, x}:
      f(x)(w)

# m, or f when it fails
def C.catch(-A: Data, m: C(A), f: Exn -> C(A)) -> C(A):
  w => C.catch.go(A, m(w), f)

def C.throw(-A: Data, x: Exn) -> C(A):
  w => Exc{w, x}

def C.bad(-A: Data, k: U32, why: String) -> C(A):
  C.throw(A, Exn.bad{k, why})

def C.out(-A: Data, why: String) -> C(A):
  C.throw(A, Exn.out{False{}, why})

def C.need(c: Bool, k: U32, why: String) -> C(Unit):
  match c:
    case True{}:
      C.pure(Unit, Unit{})
    case False{}:
      C.bad(Unit, k, why)

# m, and then k if it holds
def C.and(m: C(Bool), k: Unit -> C(Bool)) -> C(Bool):
  C.bind(Bool, Bool, m, b => C.if(Bool, b, k, u => C.pure(Bool, False{})))

def C.or(m: C(Bool), k: Unit -> C(Bool)) -> C(Bool):
  C.bind(Bool, Bool, m, b => C.if(Bool, b, u => C.pure(Bool, True{}), k))

# The parts
# ---------

def Run.read(-A: Data, w: Run, f: St -> A) -> Out<A>:
  Run{+s, v} = w
  Got{Run{s, v}, f(s)}

def Run.step(w: Run, f: St -> St) -> Out<Unit>:
  Run{s, v} = w
  Got{Run{f(s), v}, Unit{}}

# what f reads of the state
def C.read(-A: Data, f: St -> A) -> C(A):
  w => Run.read(A, w, f)

def C.step(f: St -> St) -> C(Unit):
  w => Run.step(w, f)

def C.get() -> C(St):
  C.read(St, s => s)

def C.set(s: St) -> C(Unit):
  C.step(_ => s)

def St.heap(s: St) -> H.Heap:
  match s:
    case St{h, _, _, _, _, _, _, _}:
      h

def St.book(s: St) -> T.Book:
  match s:
    case St{_, bk, _, _, _, _, _, _}:
      bk

def St.names(s: St) -> X.Names:
  match s:
    case St{_, _, ns, _, _, _, _, _}:
      ns

def St.em(s: St) -> Em:
  match s:
    case St{_, _, _, _, _, _, em, _}:
      em

def St.said(s: St) -> Bool:
  match s:
    case St{_, _, _, _, _, said, _, _}:
      said

# the kernel's names that ../items.bend's Name.tt gave, by the names of the source
def St.tt(s: St) -> T.Tab<U32>:
  match s:
    case St{_, _, _, _, _, _, _, tt}:
      tt

def St.with_tt(s: St, k: U32, j: U32) -> St:
  match s:
    case St{h, bk, ns, now, model, said, em, tt}:
      St{h, bk, ns, now, model, said, em, T.Tab.put(U32, tt, k, j)}

def St.with_heap(s: St, h: H.Heap) -> St:
  match s:
    case St{_, bk, ns, now, model, said, em, tt}:
      St{h, bk, ns, now, model, said, em, tt}

def St.with_book(s: St, bk: T.Book) -> St:
  match s:
    case St{h, _, ns, now, model, said, em, tt}:
      St{h, bk, ns, now, model, said, em, tt}

def St.with_names(s: St, ns: X.Names) -> St:
  match s:
    case St{h, bk, _, now, model, said, em, tt}:
      St{h, bk, ns, now, model, said, em, tt}

def St.with_em(s: St, em: Em) -> St:
  match s:
    case St{h, bk, ns, now, model, said, _, tt}:
      St{h, bk, ns, now, model, said, em, tt}

def St.at(s: St, now: U32, model: Bool) -> St:
  match s:
    case St{h, bk, ns, _, _, said, em, tt}:
      St{h, bk, ns, now, model, said, em, tt}

def St.view(s: St, rigid: Bool) -> W.View:
  match s:
    case St{_, bk, _, now, model, _, _, _}:
      W.View{bk, rigid, now, model}

def C.said() -> C(Bool):
  C.read(Bool, s => St.said(s))

def C.heap() -> C(H.Heap):
  C.read(H.Heap, s => St.heap(s))

def C.set_heap(h: H.Heap) -> C(Unit):
  C.step(s => St.with_heap(s, h))

def C.book() -> C(T.Book):
  C.read(T.Book, s => St.book(s))

def C.tld(k: U32) -> C(Maybe<&2, T.Tld>):
  C.read(Maybe<&2, T.Tld>, s => T.Book.tld(St.book(s), k))

def C.put_tld(k: U32, t: T.Tld) -> C(Unit):
  C.step(+s => St.with_book(s, T.Book.put(St.book(s), k, t)))

def C.text(k: U32) -> C(X.Bytes):
  C.read(X.Bytes, s => X.Names.text(St.names(s), k))

def Named.got(r: X.Names & U32, s: St, v: Q.Ses) -> Out<U32>:
  (ns, k) = r
  Got{Run{St.with_names(s, ns), v}, k}

def Run.name(w: Run, k: X.Bytes) -> Out<U32>:
  Run{+s, v} = w
  Named.got(X.Names.add(St.names(s), k), s, v)

# the number of the name k
def C.name(k: X.Bytes) -> C(U32):
  w => Run.name(w, k)

def Run.key(w: Run, k: X.Bytes) -> Out<U32>:
  Run{+s, v} = w
  Named.got(X.Names.key(St.names(s), k), s, v)

# the number of the key k (Eval/key.bend)
def C.key(k: X.Bytes) -> C(U32):
  w => Run.key(w, k)

# The solver
# ----------

def Run.ses(w: Run, f: Q.Ses -> Q.Ses) -> Out<Unit>:
  Run{s, v} = w
  Got{Run{s, f(v)}, Unit{}}

def C.ses(f: Q.Ses -> Q.Ses) -> C(Unit):
  w => Run.ses(w, f)

def Ses.got(-A: Data, r: Q.Ses & A, s: St) -> Out<A>:
  (v, a) = r
  Got{Run{s, v}, a}

def Run.owned(w: Run, k: U32) -> Out<Maybe<&2, Q.Own>>:
  Run{s, v} = w
  Ses.got(Maybe<&2, Q.Own>, Q.Ses.owned(k, v), s)

def C.owned(k: U32) -> C(Maybe<&2, Q.Own>):
  w => Run.owned(w, k)

def Run.ask(w: Run, h: Q.Hd, xs: List<&2, Kr.Ker.Arg>, l: U32) -> Out<Maybe<&2, Kr.Ker>>:
  Run{s, v} = w
  Ses.got(Maybe<&2, Kr.Ker>, Q.Ses.ask(h, xs, l, v), s)

def C.ask(h: Q.Hd, xs: List<&2, Kr.Ker.Arg>, l: U32) -> C(Maybe<&2, Kr.Ker>):
  w => Run.ask(w, h, xs, l)

# Terms
# -----

def Hv.got(r: H.Hv, s: St, v: Q.Ses) -> Out<T.Term>:
  match r:
    case H.Hv{h, t}:
      Got{Run{St.with_heap(s, h), v}, t}

def Run.wnf(w: Run, rigid: Bool, t: T.Term) -> Out<T.Term>:
  Run{+s, v} = w
  Hv.got(W.Term.wnf(St.view(s, rigid), St.heap(s), t), s, v)

def Run.share(w: Run, t: T.Term) -> Out<T.Term>:
  Run{+s, v} = w
  Hv.got(H.Heap.share(St.heap(s), t), s, v)

# the weak head normal form of t. rigid: no def unfolds
def C.wnf_as(rigid: Bool, t: T.Term) -> C(T.Term):
  w => Run.wnf(w, rigid, t)

def C.wnf(t: T.Term) -> C(T.Term):
  C.wnf_as(False{}, t)

# t as a cell
def C.share(t: T.Term) -> C(T.Term):
  w => Run.share(w, t)

# t with its first node in sight
def C.seen(t: T.Term) -> C(T.Term):
  C.read(T.Term, s => H.Term.seen(St.heap(s), t))

# the same, through cells
def C.look(t: T.Term) -> C(T.Term):
  C.read(T.Term, s => H.Term.view(St.heap(s), t))

# the same, without its type
def C.strip(t: T.Term) -> C(T.Term):
  C.read(T.Term, s => H.Term.strip(St.heap(s), t))

def C.apply(f: T.Term, x: T.Term) -> C(T.Term):
  C.read(T.Term, s => H.Term.apply(St.heap(s), f, x))

# t written out, where d binders are around it
def C.lower(t: T.Term, d: U32) -> C(T.Term):
  C.read(T.Term, s => H.Term.lower(~False{}, H.Fuel, St.heap(s), T.Nul{}, t, d))

# a function type, with its parts
type Fun is Data:
  Fun{q: T.Quan, i: U32, A: T.Term, e: T.Term, B: T.Term}

def Term.fun(t: T.Term) -> Maybe<&2, Fun>:
  match t:
    case T.All{q, i, A, e, B}:
      Some{Fun{q, i, A, e, B}}
    case _:
      None{}

def Fun.quan(f: Fun) -> T.Quan:
  match f:
    case Fun{q, _, _, _, _}:
      q

def Fun.dom(f: Fun) -> T.Term:
  match f:
    case Fun{_, _, A, _, _}:
      A

# the type of the result, at the argument x
def Fun.at(f: Fun, x: T.Term) -> T.Term:
  match f:
    case Fun{_, i, _, e, B}:
      T.Term.at(i, x, e, B)

# the result of the type as a function
def Fun.lam(f: Fun) -> T.Term:
  match f:
    case Fun{_, i, _, e, B}:
      T.Lam{T.Q1{}, i, e, B}

def Fun.term(f: Fun) -> T.Term:
  match f:
    case Fun{q, i, A, e, B}:
      T.All{q, i, A, e, B}

# the function type that t is, if it is one
def C.fun(t: T.Term) -> C(Maybe<&2, Fun>):
  do C<Maybe<&2, Fun>>:
    u : T.Term <- C.wnf(t)
    return Term.fun(u)

# the parts of t, where only a function type can be
def Head.of(m: Maybe<&2, Fun>) -> C(Fun):
  match m:
    case Some{f}:
      C.pure(Fun, f)
    case None{}:
      C.bad(Fun, X.K.none, "a function type")

def C.head(t: T.Term) -> C(Fun):
  C.bind(Maybe<&2, Fun>, Fun, C.fun(t), m => Head.of(m))

# the type t at the arguments xs
def C.fill(xs: T.Term, t: T.Term) -> C(T.Term):
  match xs:
    case T.Arg{x, r}:
      do C<T.Term>:
        f : Fun <- C.head(t)
        C.fill(r, Fun.at(f, x))
    case _:
      C.pure(T.Term, t)

# numbers of binders that no source has: for terms that are built around values
def B.f() -> U32: 4294967280
def B.g() -> U32: 4294967281
def B.x() -> U32: 4294967282
def B.y() -> U32: 4294967283
def B.t() -> U32: 4294967284

# the state that the emission of the book bk begins with
def St.first(bk: T.Book, ns: X.Names, said: Bool) -> St:
  St{H.Heap.first, bk, ns, 4294967295, False{}, said, Em{Nil{}, T.Tip{}, T.Tip{}, Nil{}, T.Tip{}, T.Tip{}, Nil{}, False{}, T.Tip{}, T.Tip{}}, T.Tip{}}
