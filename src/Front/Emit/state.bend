import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/wnf.bend as W
import ./kernel.bend as Kr
import ./pack.bend as Pk
import ./solve.bend as Q
import ../../Shared/tree.bend as Tr
import ../../Shared/set.bend as Se
import ../../Shared/queue.bend as Qu

# The state of the emission
# =========================

# defs that call each other, as one def: k, the members (k first), and the quantities of the parameters that
# all of them start with
type Group is Data:
  Group{k: U32, ms: List<&2, U32>, qs: List<&2, Bk.Quan>}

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
  Em{out: List<&2, Pk.Def>, nm: Tr.Tree<Maybe<&2, U32>>, seen: Se.Keys(), todo: Qu.Queue<Item>, taken: Se.Keys(),
    gs: Tr.Tree<Maybe<&2, Group>>, st: List<&2, Item>, grew: Bool, cs: Tr.Tree<Maybe<&2, U32>>, fin: Tr.Tree<Maybe<&2, Bool>>}

# now, model: what of the book shows (Eval/wnf.bend); said: whether each type that the source wrote goes out, so that the solver
# judges it. Without it, those go out that the kernel needs, as in a book of `bend -o`. ag: the ~ arguments of the items, each once,
# by the number of its key
type St is Data:
  St{h: H.Heap, bk: T.Book, ns: X.Names, now: U32, model: Bool, said: Bool, em: Em, tt: Tr.Tree<Maybe<&2, U32>>, ag: Tr.Tree<Maybe<&2, T.Term>>}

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
    case St{h, _, _, _, _, _, _, _, _}:
      h

def St.book(s: St) -> T.Book:
  match s:
    case St{_, bk, _, _, _, _, _, _, _}:
      bk

def St.names(s: St) -> X.Names:
  match s:
    case St{_, _, ns, _, _, _, _, _, _}:
      ns

def St.em(s: St) -> Em:
  match s:
    case St{_, _, _, _, _, _, em, _, _}:
      em

def St.said(s: St) -> Bool:
  match s:
    case St{_, _, _, _, _, said, _, _, _}:
      said

# the kernel's names that ../items.bend's Name.tt gave, by the names of the source
def St.tt(s: St) -> Tr.Tree<Maybe<&2, U32>>:
  match s:
    case St{_, _, _, _, _, _, _, tt, _}:
      tt

def St.args(s: St) -> Tr.Tree<Maybe<&2, T.Term>>:
  match s:
    case St{_, _, _, _, _, _, _, _, ag}:
      ag

def St.with_tt(s: St, k: U32, j: U32) -> St:
  match s:
    case St{h, bk, ns, now, model, said, em, tt, ag}:
      St{h, bk, ns, now, model, said, em, Tr.Tree.add(~U32, tt, k, j), ag}

def St.with_heap(s: St, h: H.Heap) -> St:
  match s:
    case St{_, bk, ns, now, model, said, em, tt, ag}:
      St{h, bk, ns, now, model, said, em, tt, ag}

def St.with_book(s: St, bk: T.Book) -> St:
  match s:
    case St{h, _, ns, now, model, said, em, tt, ag}:
      St{h, bk, ns, now, model, said, em, tt, ag}

def St.with_names(s: St, ns: X.Names) -> St:
  match s:
    case St{h, bk, _, now, model, said, em, tt, ag}:
      St{h, bk, ns, now, model, said, em, tt, ag}

def St.with_em(s: St, em: Em) -> St:
  match s:
    case St{h, bk, ns, now, model, said, _, tt, ag}:
      St{h, bk, ns, now, model, said, em, tt, ag}

def St.at(s: St, now: U32, model: Bool) -> St:
  match s:
    case St{h, bk, ns, _, _, said, em, tt, ag}:
      St{h, bk, ns, now, model, said, em, tt, ag}

def St.view(s: St, rigid: Bool) -> W.View:
  match s:
    case St{_, bk, _, now, model, _, _, _, _}:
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

def Args.got(m: Maybe<&2, T.Term>, a: U32, x: T.Term, +s: St, v: Q.Ses) -> Out<T.Term>:
  match m s:
    case Some{y} s:
      Got{Run{s, v}, y}
    case None{} St{h, bk, ns, now, model, said, em, tt, ag}:
      +x = x
      Got{Run{St{h, bk, ns, now, model, said, em, tt, Tr.Tree.add(~T.Term, ag, a, x)}, v}, x}

def Run.arg(w: Run, +a: U32, x: T.Term) -> Out<T.Term>:
  Run{+s, v} = w
  Args.got(Tr.Tree.get(~T.Term, St.args(s), a), a, x, s, v)

# the ~ argument x, whose key has the number a, as the first item that had it has it
def C.arg(a: U32, x: T.Term) -> C(T.Term):
  w => Run.arg(w, a, x)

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
  Fun{q: Bk.Quan, i: U32, A: T.Term, e: T.Term, B: T.Term}

def Term.fun(t: T.Term) -> Maybe<&2, Fun>:
  match t:
    case T.All{q, i, A, e, B}:
      Some{Fun{q, i, A, e, B}}
    case _:
      None{}

def Fun.quan(f: Fun) -> Bk.Quan:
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
      T.Lam{Bk.Quan.Q1{}, i, e, B}

def Fun.term(f: Fun) -> T.Term:
  match f:
    case Fun{q, i, A, e, B}:
      T.All{q, i, A, e, B}

# Static check that W.Term.wnf(w, h, t) applied to args and rem extra args can never reduce to T.All.
# Sound co-inductive check: a def checked for arbitrary args (rem = m, empty env) is added to seen;
# a def called with a lambda arg (like Lane.After) binds its syntactic args without adding to seen.

def Spine.args(t: T.Term, xs: T.Term) -> Sigma<&2, &2, T.Term, _ => T.Term>:
  match t:
    case T.Ann{x, _}:
      Spine.args(x, xs)
    case T.At{x, _}:
      Spine.args(x, xs)
    case T.Ap{f, x}:
      Spine.args(f, T.Arg{x, xs})
    case x:
      (x, xs)

def View.book(w: W.View) -> T.Book:
  match w:
    case W.View{bk, _, _, _}:
      bk

def Term.is_lam_bare(t: T.Term) -> Bool:
  match t:
    case T.Ann{x, _}: Term.is_lam_bare(x)
    case T.At{x, _}: Term.is_lam_bare(x)
    case T.Lam{_, _, _, _}: True{}
    case _: False{}

def Args.has_lam(xs: T.Term) -> Bool:
  match xs:
    case T.Arg{x, r}:
      Bool.or(Term.is_lam_bare(x), Args.has_lam(r))
    case _:
      False{}

def Env.get.go(e: T.Term, hit: Bool, v0: T.Term, +i: U32) -> Maybe<&2, T.Term>:
  match e hit:
    case _ True{}:
      Some{v0}
    case T.Bnd{j, v, r} False{}:
      Env.get.go(r, U32.is_eq(i, j), v, i)
    case _ False{}:
      None{}

def Env.get(e: T.Term, i: U32) -> Maybe<&2, T.Term>:
  Env.get.go(e, False{}, T.Nul{}, i)

def Args.hols(n: Nat, xs: T.Term) -> T.Term:
  match n:
    case 0n: xs
    case 1n+p: T.Arg{T.Hol{}, Args.hols(p, xs)}

type Never.Step is Data:
  Never.yes{}
  Never.no{}
  Never.go{depth: Nat, seen: List<&2, U32>, env: T.Term, args: T.Term, rem: Nat, t: T.Term}

def Never.body.if(has_lam: Bool, p: Nat, seen: List<&2, U32>, k: U32, m: Nat, xs: T.Term, rem: Nat, body: T.Term) -> Never.Step:
  match has_lam:
    case True{}:
      Never.go{p, seen, T.Nul{}, xs, rem, body}
    case False{}:
      Never.go{p, Con{k, seen}, T.Nul{}, T.End{}, m, body}

def Never.body(depth: Nat, seen: List<&2, U32>, k: U32, m: Nat, +xs: T.Term, rem: Nat, b: Maybe<&2, T.Term>) -> Never.Step:
  match depth b:
    case _ None{}:
      Never.yes{}
    case 0n Some{_}:
      Never.no{}
    case 1n+p Some{body}:
      Never.body.if(Args.has_lam(xs), p, seen, k, m, xs, rem, body)

def Never.def.seen(hit: Bool, depth: Nat, seen: List<&2, U32>, k: U32, m: Nat, xs: T.Term, rem: Nat, d: T.Tld, w: W.View) -> Never.Step:
  match hit:
    case True{}:
      Never.yes{}
    case False{}:
      Never.body(depth, seen, k, m, xs, rem, W.View.body(w, d))

def Never.def.eq(eq: Bool, depth: Nat, +seen: List<&2, U32>, +k: U32, m: Nat, xs: T.Term, rem: Nat, d: T.Tld, w: W.View) -> Never.Step:
  match eq:
    case True{}:
      Never.def.seen(Se.U32s.has(seen, k), depth, seen, k, m, xs, rem, d, w)
    case False{}:
      Never.no{}

def Never.def.lt(lt: Bool, total: Nat, depth: Nat, seen: List<&2, U32>, k: U32, +m: Nat, xs: T.Term, rem: Nat, d: T.Tld, w: W.View) -> Never.Step:
  match lt:
    case True{}:
      Never.yes{}
    case False{}:
      Never.def.eq(Nat.is_eq(total, m), depth, seen, k, m, xs, rem, d, w)

def Never.def(depth: Nat, seen: List<&2, U32>, k: U32, +xs: T.Term, +rem: Nat, d: T.Tld, w: W.View) -> Never.Step:
  match d:
    case T.Dat{_, _, _, _, _, _}:
      Never.yes{}
    case T.Def{+m, x, ks, X, v, u, f, b, at, mod}:
      +total = Nat.add(T.Term.len(xs), rem)
      Never.def.lt(Nat.is_lt(total, m), total, depth, seen, k, m, xs, rem, T.Def{m, x, ks, X, v, u, f, b, at, mod}, w)

def Never.tld(depth: Nat, seen: List<&2, U32>, +k: U32, xs: T.Term, rem: Nat, t: Maybe<&2, T.Tld>, +w: W.View) -> Never.Step:
  match t:
    case None{}:
      Never.yes{}
    case Some{d}:
      Never.def(depth, seen, k, xs, rem, d, w)

def Never.var(depth: Nat, seen: List<&2, U32>, xs: T.Term, rem: Nat, m: Maybe<&2, T.Term>) -> Never.Step:
  match m:
    case Some{v}:
      Never.go{depth, seen, T.Nul{}, xs, rem, v}
    case None{}:
      Never.no{}

def Never.call(depth: Nat, seen: List<&2, U32>, env: T.Term, args: T.Term, rem: Nat, sp: Sigma<&2, &2, T.Term, _ => T.Term>, +w: W.View) -> Never.Step:
  match sp:
    case (T.Ref{+k}, xs):
      Never.tld(depth, seen, k, T.Term.cat(xs, args), rem, W.View.tld(w, k), w)
    case (T.Var{i}, xs):
      Never.var(depth, seen, T.Term.cat(xs, args), rem, Env.get(env, i))
    case (T.Mat{k, a, m}, xs):
      Never.go{depth, seen, env, T.Term.cat(xs, args), rem, T.Mat{k, a, m}}
    case (T.Lam{q, i, e2, f}, xs):
      Never.go{depth, seen, env, T.Term.cat(xs, args), rem, T.Lam{q, i, e2, f}}
    case (T.Efq{}, _):
      Never.yes{}
    case (T.Adt{_, _, _}, _):
      Never.yes{}
    case (T.Eql{_, _, _}, _):
      Never.yes{}
    case (T.Ctr{_, _}, _):
      Never.yes{}
    case _:
      Never.no{}

type Never.Run is Data:
  Never.term{depth: Nat, seen: List<&2, U32>, env: T.Term, args: T.Term, rem: Nat, t: T.Term}
  Never.step{s: Never.Step}
  Never.mat{depth: Nat, seen: List<&2, U32>, env: T.Term, args: T.Term, rem: Nat, a: T.Term, m: T.Term, o: Maybe<&2, T.Own>}

def Never.fun.go(fuel: Nat, js: List<&2, Never.Run>, +w: W.View) -> Bool:
  match fuel js:
    case _ Nil{}:
      True{}
    case 0n Con{_, _}:
      False{}
    case 1n+p Con{Never.step{Never.yes{}}, more}:
      Never.fun.go(p, more, w)
    case 1n+_ Con{Never.step{Never.no{}}, _}:
      False{}
    case 1n+p Con{Never.step{Never.go{d, sn, e, xs, r, t}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, xs, r, t}, more}, w)
    case 1n+p Con{Never.mat{+d, +sn, +e, T.Arg{+x, +xs}, +r, a, m, Some{T.Own{c, _}}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, Args.hols(c, xs), r, a}, Con{Never.term{d, sn, e, T.Arg{x, xs}, r, m}, more}}, w)
    case 1n+p Con{Never.mat{+d, +sn, +e, T.End{}, 1n++r, a, m, Some{T.Own{c, _}}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, T.End{}, Nat.add(c, r), a}, Con{Never.term{d, sn, e, T.End{}, 1n+r, m}, more}}, w)
    case 1n+_ Con{Never.mat{_, _, _, _, _, _, _, _}, _}:
      False{}
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Ann{x, _}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, xs, r, x}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.At{x, _}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, xs, r, x}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Let{_, _, f}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, xs, r, f}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Rwt{_, _, f}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, e, xs, r, f}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, T.Arg{x, xs}, r, T.Lam{_, i, T.Nul{}, f}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, T.Bnd{i, x, e}, xs, r, f}, more}, w)
    case 1n+p Con{Never.term{_, _, _, T.End{}, 0n, T.Lam{_, _, _, _}}, more}:
      Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{d, sn, e, T.End{}, 1n+r, T.Lam{_, i, T.Nul{}, f}}, more}:
      Never.fun.go(p, Con{Never.term{d, sn, T.Bnd{i, T.Hol{}, e}, T.End{}, r, f}, more}, w)
    case 1n+p Con{Never.term{_, _, _, T.End{}, 0n, T.Mat{_, _, _}}, more}:
      Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Mat{k, a, m}}, more}:
      Never.fun.go(p, Con{Never.mat{d, sn, e, xs, r, a, m, T.Book.own(View.book(w), k)}, more}, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Efq{}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Adt{_, _, _}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Eql{_, _, _}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Qnt{}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Typ{_}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Ctr{_, _}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Num{_}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Wrd{_, _}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Str{_}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Rfl{}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{_, _, _, _, _, T.Qan{_}}, more}: Never.fun.go(p, more, w)
    case 1n+p Con{Never.term{d, sn, _, xs, r, T.Ref{+k}}, more}:
      Never.fun.go(p, Con{Never.step{Never.tld(d, sn, k, xs, r, W.View.tld(w, k), w)}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Var{i}}, more}:
      Never.fun.go(p, Con{Never.step{Never.var(d, sn, xs, r, Env.get(e, i))}, more}, w)
    case 1n+p Con{Never.term{d, sn, e, xs, r, T.Ap{f, x}}, more}:
      Never.fun.go(p, Con{Never.step{Never.call(d, sn, e, xs, r, Spine.args(T.Ap{f, x}, T.End{}), w)}, more}, w)
    case _ Con{_, _}:
      False{}

def Term.head_ref(t: T.Term) -> U32:
  match t:
    case T.Ann{x, _}: Term.head_ref(x)
    case T.At{x, _}: Term.head_ref(x)
    case T.Ap{f, _}: Term.head_ref(f)
    case T.Ref{k}: k
    case _: X.K.none

def Ref.diff(+a: U32, +b: U32) -> Bool:
  Bool.or(U32.is_eq(a, X.K.none), U32.is_ne(a, b))

def Flat.part.if(ok: Bool, t: T.Term, w: W.View) -> Bool:
  match ok:
    case True{}:
      Never.fun.go(64n, [Never.term{6n, Nil{}, T.Nul{}, T.End{}, 0n, t}], w)
    case False{}:
      False{}

def Flat.part(ka: U32, +t: T.Term, w: W.View) -> Bool:
  Flat.part.if(Ref.diff(ka, Term.head_ref(t)), t, w)

def Flat.cod.go(fuel: Nat, ok: Bool, +ka: U32, +h: H.Heap, +w: W.View, +t: T.Term, +d: U32) -> Bool:
  match fuel ok t:
    case _ False{} _:
      False{}
    case 0n True{} _:
      False{}
    case 1n+p True{} T.All{_, i, A, e, B}:
      Flat.cod.go(p, Flat.part(ka, H.Term.strip(h, A), w), ka, h, w, H.Term.strip(h, T.Term.at(i, T.Var{d}, e, B)), U32.add(d, 1))
    case 1n+_ True{} t:
      Flat.part(ka, t, w)

def Flat.cod(fuel: Nat, ka: U32, h: H.Heap, w: W.View, t: T.Term, d: U32) -> Bool:
  Flat.cod.go(fuel, True{}, ka, h, w, t, d)

# whether A (already reduced to f) has a flat finite arrow spine whose domains and final codomain
# never reduce to T.All and never share A's head Ref, so Et.C.finite(A, d) is guaranteed True
def St.is_flat_fun.if(ok: Bool, ka: U32, +h: H.Heap, w: W.View, f: Fun, +d: U32) -> Bool:
  match ok:
    case True{}:
      Flat.cod(16n, ka, h, w, H.Term.strip(h, Fun.at(f, T.Var{d})), U32.add(d, 1))
    case False{}:
      False{}

def St.is_flat_fun(+s: St, A: T.Term, +f: Fun, d: U32) -> Bool:
  +h = St.heap(s)
  +w = St.view(s, False{})
  +ka = Term.head_ref(H.Term.strip(h, A))
  St.is_flat_fun.if(Flat.part(ka, H.Term.strip(h, Fun.dom(f)), w), ka, h, w, f, d)

def C.is_flat_fun(A: T.Term, f: Fun, d: U32) -> C(Bool):
  C.read(Bool, s => St.is_flat_fun(s, A, f, d))

def C.fun.if(skip: Bool, t: T.Term) -> C(Maybe<&2, Fun>):
  match skip:
    case True{}:
      C.pure(Maybe<&2, Fun>, None{})
    case False{}:
      do C<Maybe<&2, Fun>>:
        u : T.Term <- C.wnf(t)
        return Term.fun(u)

# the function type that t is, if it is one
def C.fun(+t: T.Term) -> C(Maybe<&2, Fun>):
  C.bind(Bool, Maybe<&2, Fun>, C.read(Bool, +s => Never.fun.go(64n, Con{Never.term{6n, Nil{}, T.Nul{}, T.End{}, 0n, H.Term.strip(St.heap(s), t)}, Nil{}}, St.view(s, False{}))),
    skip => C.fun.if(skip, t))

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
def B.t() -> U32: 4294967284

def Em.empty() -> Em:
  Em{Nil{}, Tr.Tree.none{}, Se.Keys.empty(), Qu.Queue.empty(~Item), Se.Keys.empty(), Tr.Tree.none{}, Nil{}, False{}, Tr.Tree.none{}, Tr.Tree.none{}}

# drop book and emission tables once only names are needed (commands U, C, R)
def St.only_names(s: St) -> St:
  match s:
    case St{_, _, ns, _, _, said, _, _, _}:
      St{H.Heap.first, T.Book{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, 0}, ns, 0, False{}, said, Em.empty, Tr.Tree.none{}, Tr.Tree.none{}}

# keep book and names, drop emission tables and heap (commands M, S, B)
def St.clean(s: St) -> St:
  match s:
    case St{_, bk, ns, now, model, said, _, _, _}:
      St{H.Heap.first, bk, ns, now, model, said, Em.empty, Tr.Tree.none{}, Tr.Tree.none{}}

# the state that the emission of the book bk begins with
def St.first(bk: T.Book, ns: X.Names, said: Bool) -> St:
  St{H.Heap.first, bk, ns, 4294967295, False{}, said, Em.empty, Tr.Tree.none{}, Tr.Tree.none{}}
