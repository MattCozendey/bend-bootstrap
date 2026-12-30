import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ./state.bend as S
import ./data.bend as D
import ./kernel.bend as Kr
import ../../Shared/tree.bend as Tr
import ../../Shared/set.bend as Se

# Scopes
# ======
#
# Where the emission is, and what it asks of a term there (bend/bend2/safe.ts).

# a variable of the source: the kernel's term for it, its type, and the term that it stands for when the kernel
# has no variable for it (o then only says whether it is free: Ker.as). w: the value of a let whose type nobody
# wrote: the solver finds it when something asks (types.bend)
type Known is Data:
  Known{o: Kr.Ker, A: Maybe<&2, T.Term>, v: Maybe<&2, T.Term>, w: Maybe<&2, Kr.Ker>}

# c: the variables by level; d: how many; D: how many binders the kernel has; cols: the arguments of the tree's
# next columns, Nul for one that is not specialized; self: the kernel's name of the def; empty: refutations at
# hand; sub: this is an argument of a self-call; kq: the quantity of each binder of the kernel; tags: the levels of
# the tags of default arms; dry: the tree is only built to count uses; again: it is built again;
# dead: nothing here runs
type Scope is Data:
  Scope{c: Tr.Tree<Maybe<&2, Known>>, d: U32, D: U32, cols: T.Term, self: U32, empty: List<&2, Kr.Ker>, sub: Bool, kq: Tr.Tree<Maybe<&2, Bk.Quan>>,
    tags: List<&2, U32>, dry: Bool, again: Bool, dead: Bool}

def Scope.first() -> Scope:
  Scope{Tr.Tree.none{}, 0, 0, T.End{}, X.K.none, Nil{}, False{}, Tr.Tree.none{}, Nil{}, False{}, False{}, False{}}

def Scope.known(s: Scope, i: U32) -> Maybe<&2, Known>:
  match s:
    case Scope{c, _, _, _, _, _, _, _, _, _, _, _}:
      Tr.Tree.get(~Known, c, i)

def Scope.d(s: Scope) -> U32:
  match s:
    case Scope{_, d, _, _, _, _, _, _, _, _, _, _}:
      d

def Scope.D(s: Scope) -> U32:
  match s:
    case Scope{_, _, D, _, _, _, _, _, _, _, _, _}:
      D

def Scope.cols(s: Scope) -> T.Term:
  match s:
    case Scope{_, _, _, cols, _, _, _, _, _, _, _, _}:
      cols

def Scope.self(s: Scope) -> U32:
  match s:
    case Scope{_, _, _, _, self, _, _, _, _, _, _, _}:
      self

def Scope.empty(s: Scope) -> List<&2, Kr.Ker>:
  match s:
    case Scope{_, _, _, _, _, empty, _, _, _, _, _, _}:
      empty

def Scope.sub(s: Scope) -> Bool:
  match s:
    case Scope{_, _, _, _, _, _, sub, _, _, _, _, _}:
      sub

def Scope.quan(s: Scope, l: U32) -> Maybe<&2, Bk.Quan>:
  match s:
    case Scope{_, _, _, _, _, _, _, kq, _, _, _, _}:
      Tr.Tree.get(~Bk.Quan, kq, l)

def Scope.tags(s: Scope) -> List<&2, U32>:
  match s:
    case Scope{_, _, _, _, _, _, _, _, tags, _, _, _}:
      tags

def Scope.dry(s: Scope) -> Bool:
  match s:
    case Scope{_, _, _, _, _, _, _, _, _, dry, _, _}:
      dry

def Scope.again(s: Scope) -> Bool:
  match s:
    case Scope{_, _, _, _, _, _, _, _, _, _, again, _}:
      again

def Scope.dead(s: Scope) -> Bool:
  match s:
    case Scope{_, _, _, _, _, _, _, _, _, _, _, dead}:
      dead

def Scope.with_dead(s: Scope, more: Bool) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, Bool.or(dead, more)}

def Scope.with_cols(s: Scope, cols: T.Term) -> Scope:
  match s:
    case Scope{c, d, D, _, self, empty, sub, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

def Scope.with_self(s: Scope, self: U32) -> Scope:
  match s:
    case Scope{c, d, D, cols, _, empty, sub, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

def Scope.with_sub(s: Scope, sub: Bool) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, empty, _, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

def Scope.with_empty(s: Scope, empty: List<&2, Kr.Ker>) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, _, sub, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

def Scope.with_run(s: Scope, dry: Bool, again: Bool) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, empty, sub, kq, tags, _, _, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

def Scope.with_tag(s: Scope, l: U32) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}:
      Scope{c, d, D, cols, self, empty, sub, kq, Con{l, tags}, dry, again, dead}

# s, with the kernel's binders of r
def Scope.below(s: Scope, r: Scope) -> Scope:
  match s r:
    case Scope{c, d, _, cols, self, empty, sub, _, tags, dry, again, dead} Scope{_, _, D, _, _, _, _, kq, _, _, _, _}:
      Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}

# s with no variable of the source, for the tree of a def with the arguments cols
def Scope.blank(s: Scope, cols: T.Term) -> Scope:
  match s:
    case Scope{_, _, D, _, self, empty, _, kq, tags, dry, again, dead}:
      Scope{Tr.Tree.none{}, 0, D, cols, self, empty, False{}, kq, tags, dry, again, dead}

# the next variable of the source is k
def Scope.add(s: Scope, k: Known) -> Scope:
  match s:
    case Scope{c, +d, D, cols, self, empty, sub, kq, tags, dry, again, dead}:
      Scope{Tr.Tree.add(~Known, c, d, k), U32.add(d, 1), D, cols, self, empty, sub, kq, tags, dry, again, dead}

# the next variable of the source is o
def Scope.bind(s: Scope, o: Kr.Ker, A: Maybe<&2, T.Term>, v: Maybe<&2, T.Term>) -> Scope:
  Scope.add(s, Known{o, A, v, None{}})

# a binder of the kernel that no variable of the source has
def Scope.hide(s: Scope, q: Maybe<&2, Bk.Quan>) -> Scope:
  match s q:
    case Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead} None{}:
      Scope{c, d, U32.add(D, 1), cols, self, empty, sub, kq, tags, dry, again, dead}
    case Scope{c, d, +D, cols, self, empty, sub, kq, tags, dry, again, dead} Some{q}:
      Scope{c, d, U32.add(D, 1), cols, self, empty, sub, Tr.Tree.add(~Bk.Quan, kq, D, q), tags, dry, again, dead}

# a binder of both
def Scope.var(+s: Scope, A: Maybe<&2, T.Term>, q: Maybe<&2, Bk.Quan>) -> Scope:
  Scope.bind(Scope.hide(s, q), Kr.Ker.var{Scope.D(s)}, A, None{})

# the same for the let of the value w
def Scope.let(+s: Scope, A: Maybe<&2, T.Term>, q: Bk.Quan, w: Kr.Ker) -> Scope:
  Scope.add(Scope.hide(s, Some{q}), Known{Kr.Ker.var{Scope.D(s)}, A, None{}, Some{w}})

# the same for a variable that is free if two (Ker.free)
def Scope.var_as(+s: Scope, two: Bool, A: Maybe<&2, T.Term>, q: Maybe<&2, Bk.Quan>) -> Scope:
  Scope.bind(Scope.hide(s, q), Bool.pick(Kr.Ker, two, Kr.Ker.free(Kr.Ker.var{Scope.D(s)}), Kr.Ker.var{Scope.D(s)}), A, None{})

# Moves
# -----

def Ker.move.raw(o: Kr.Ker, +a: U32, +b: U32) -> Kr.Ker:
  match o:
    case Kr.Ker.var{+l}:
      Kr.Ker.var{Bool.pick(U32, U32.is_eq(l, a), b, l)}
    case Kr.Ker.app{q, f, x}:
      Kr.Ker.app{q, Ker.move.raw(f, a, b), Ker.move.raw(x, a, b)}
    case Kr.Ker.tup{q, x, y}:
      Kr.Ker.tup{q, Ker.move.raw(x, a, b), Ker.move.raw(y, a, b)}
    case Kr.Ker.prj{h}:
      Kr.Ker.prj{Ker.move.raw(h, a, b)}
    case Kr.Ker.ann{x, X}:
      Kr.Ker.ann{Ker.move.raw(x, a, b), Ker.move.raw(X, a, b)}
    case Kr.Ker.use{_, x}:
      Ker.move.raw(x, a, b)
    case o:
      o

def Ker.move(o: Kr.Ker, +a: U32, +b: U32) -> Kr.Ker:
  match o:
    case Kr.Ker.var{+l}:
      Kr.Ker.var{Bool.pick(U32, U32.is_eq(l, a), b, l)}
    case Kr.Ker.app{q, f, x}:
      Kr.Ker.app{q, Ker.move(f, a, b), Ker.move(x, a, b)}
    case Kr.Ker.tup{q, x, y}:
      Kr.Ker.tup{q, Ker.move(x, a, b), Ker.move(y, a, b)}
    case Kr.Ker.prj{h}:
      Kr.Ker.prj{Ker.move(h, a, b)}
    case Kr.Ker.ann{x, X}:
      Kr.Ker.ann{Ker.move(x, a, b), Ker.move(X, a, b)}
    case Kr.Ker.use{_, x}:
      Kr.Ker.free(Ker.move.raw(x, a, b))
    case o:
      o

def Kers.move(os: List<&2, Kr.Ker>, +a: U32, +b: U32) -> List<&2, Kr.Ker>:
  match os:
    case Nil{}:
      Nil{}
    case Con{o, r}:
      Con{Ker.move(o, a, b), Kers.move(r, a, b)}

def Known.move(m: Maybe<&2, Known>, a: U32, b: U32) -> Maybe<&2, Known>:
  match m:
    case Some{Known{o, A, v, w}}:
      Some{Known{Ker.move(o, a, b), A, v, w}}
    case None{}:
      None{}

def Known.move.pair(ab: Sigma<&2, &2, U32, _ => U32>, m: Maybe<&2, Known>) -> Maybe<&2, Known>:
  match ab:
    case Tuple{a, b}:
      Known.move(m, a, b)

def Knowns.move(c: Tr.Tree<Maybe<&2, Known>>, a: U32, b: U32) -> Tr.Tree<Maybe<&2, Known>>:
  Tr.Tree.map(~Maybe<&2, Known>, ~Maybe<&2, Known>, ~Sigma<&2, &2, U32, _ => U32>, ~Known.move.pair, Tuple{a, b}, c)

def Tags.move(ts: List<&2, U32>, +a: U32, +b: U32) -> List<&2, U32>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, r}:
      +tail = Tags.move(r, a, b)
      Con{t, Bool.pick(List<&2, U32>, U32.is_eq(t, a), Con{b, tail}, tail)}

# the variable of the kernel at the level a is at b from here on
def Scope.move(s: Scope, +a: U32, +b: U32) -> Scope:
  match s:
    case Scope{c, d, D, cols, self, empty, sub, kq, tags, dry, again, dead}:
      Scope{Knowns.move(c, a, b), d, D, cols, self, Kers.move(empty, a, b), sub, kq, Tags.move(tags, a, b), dry, again, dead}

# λs that bind the variables cv again, then f
def Convoy.bind(cv: List<&2, U32>, +s: Scope, f: Scope -> S.C(Kr.Ker)) -> S.C(Kr.Ker):
  match cv:
    case Nil{}:
      f(s)
    case Con{+l, r}:
      +q = Maybe.default(&2, Bk.Quan, Scope.quan(s, l), Bk.Quan.Q1{})
      +b = Scope.D(s)
      do S.C<Kr.Ker>:
        o : Kr.Ker <- Convoy.bind(r, Scope.move(Scope.hide(s, Some{q}), l, b), f)
        return Kr.Ker.lam(q, b, o)

# Terms of the source
# -------------------

# a term, and the type that it has: the one that the source wrote (w), or that of its place
type Typed is Data:
  Typed{x: T.Term, A: Maybe<&2, T.Term>, w: Bool}

def Typed.x(t: Typed) -> T.Term:
  match t:
    case Typed{x, _, _}:
      x

def Typed.A(t: Typed) -> Maybe<&2, T.Term>:
  match t:
    case Typed{_, A, _}:
      A

def Typed.w(t: Typed) -> Bool:
  match t:
    case Typed{_, _, w}:
      w

# the type that the source wrote
def Typed.written(t: Typed) -> Maybe<&2, T.Term>:
  match t:
    case Typed{_, A, True{}}:
      A
    case _:
      None{}

# the first node of t. The variable of a let stays a variable, though a type sees its value
def Term.source(t: T.Term, +h: H.Heap) -> T.Term:
  match t:
    case T.Lvr{i, _}:
      T.Var{i}
    case T.Adr{a}:
      H.Term.view(h, T.Adr{a})
    case t:
      t

def Term.look(+h: H.Heap, t: T.Term) -> T.Term:
  Term.source(H.Term.seen(h, t), h)

# t without the types of its places
def Term.placed(n: Nat, t: T.Term, +h: H.Heap) -> T.Term:
  match n t:
    case 1n+p T.At{x, _}:
      Term.placed(p, Term.look(h, x), h)
    case _ t:
      t

def Maybe.first(a: Maybe<&2, T.Term>, b: Maybe<&2, T.Term>) -> Maybe<&2, T.Term>:
  match a b:
    case Some{t} _:
      Some{t}
    case None{} b:
      b

def Term.open(n: Nat, t: T.Term, A: Maybe<&2, T.Term>, +h: H.Heap) -> Typed:
  match n t:
    case 1n+p T.At{x, B}:
      Term.open(p, Term.look(h, x), Maybe.first(A, Some{B}), h)
    case _ T.Ann{x, B}:
      Typed{Term.placed(H.Fuel, Term.look(h, x), h), Some{H.Term.view(h, B)}, True{}}
    case _ t:
      Typed{t, A, False{}}

def C.open(t: T.Term) -> S.C(Typed):
  S.C.read(Typed, +s => Term.open(H.Fuel, Term.look(S.St.heap(s), t), None{}, S.St.heap(s)))

def Term.typed_as(old: Maybe<&2, T.Term>, t: T.Term, A: Maybe<&2, T.Term>) -> T.Term:
  match old A:
    case None{} Some{A}:
      T.At{t, A}
    case _ _:
      t

# t at the type A, unless it has one
def C.typed(+t: T.Term, A: Maybe<&2, T.Term>) -> S.C(T.Term):
  do S.C<T.Term>:
    o : Typed <- C.open(t)
    return Term.typed_as(Typed.A(o), t, A)

# the function type that A is
def C.all_of(A: Maybe<&2, T.Term>) -> S.C(Maybe<&2, S.Fun>):
  match A:
    case None{}:
      S.C.pure(Maybe<&2, S.Fun>, None{})
    case Some{A}:
      S.C.fun(A)

# whether t is a λ or a match
def Term.is_node(t: T.Term) -> Bool:
  match t:
    case T.Lam{_, _, _, _}:
      True{}
    case T.Mat{_, _, _}:
      True{}
    case T.Efq{}:
      True{}
    case _:
      False{}

# λy => t(y), at the function type f
def Term.eta(t: T.Term, +f: S.Fun) -> T.Term:
  T.At{T.Lam{Bk.Quan.Q1{}, S.B.x, T.Bnd{S.B.f, t, T.Bnd{S.B.g, S.Fun.lam(f), T.Nul{}}},
    T.At{T.Ap{T.Var{S.B.f}, T.Var{S.B.x}}, T.Ap{T.Var{S.B.g}, T.Var{S.B.x}}}}, S.Fun.term(f)}

# the head of a call, with its type, and its arguments. A head whose type is written stays as it is
def Spine.go(n: Nat, h: T.Term, t: T.Term, xs: T.Term, +m: H.Heap) -> T.Spine:
  match n t:
    case 1n+p T.Ap{+f, x}:
      Spine.go(p, f, Term.placed(H.Fuel, Term.look(m, f), m), T.Arg{x, xs}, m)
    case _ _:
      T.Spine{h, xs}

def C.spine(+t: T.Term) -> S.C(T.Spine):
  S.C.read(T.Spine, +s => Spine.go(H.Fuel, t, Term.placed(H.Fuel, Term.look(S.St.heap(s), t), S.St.heap(s)), T.End{}, S.St.heap(s)))

def Adt.gone.set(cs: List<&2, T.Con>, +rs: Se.Keys()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{T.Cst{k, _, _}, cs}:
      Bool.and(Se.Keys.has(rs, k), Adt.gone.set(cs, rs))

def Adt.gone(cs: List<&2, T.Con>, r: List<&2, U32>) -> Bool:
  match r:
    case Nil{}:
      List.is_empty(&2, T.Con, cs)
    case Con{k, more}:
      Adt.gone.set(cs, Se.Keys.of_list(Con{k, more}))

def Tld.gone(t: Maybe<&2, T.Tld>, r: List<&2, U32>) -> Bool:
  match t:
    case Some{T.Dat{_, _, _, cs, _, _}}:
      Adt.gone(cs, r)
    case _:
      False{}

def No_ctr.of(t: T.Term) -> S.C(Bool):
  match t:
    case T.Adt{k, _, r}:
      S.C.bind(Maybe<&2, T.Tld>, Bool, S.C.tld(k), d => S.C.pure(Bool, Tld.gone(d, r)))
    case _:
      S.C.pure(Bool, False{})

# whether A is a datatype with no constructor left
def C.no_ctr_left(A: T.Term) -> S.C(Bool):
  S.C.bind(T.Term, Bool, S.C.wnf(A), t => No_ctr.of(t))

# Variables
# ---------

# which levels: those below hi, or some
type Which is Data:
  Which.below{hi: U32}
  Which.some{ls: List<&2, U32>}

def Which.has(w: Which, l: U32) -> Bool:
  match w:
    case Which.below{hi}:
      U32.is_lt(l, hi)
    case Which.some{ls}:
      D.U32s.has(ls, l)

# whether the term t, which is written out, names one of the levels w
def Term.mentions(t: T.Term, +w: Which) -> Bool:
  match t:
    case T.Var{i}:
      Which.has(w, i)
    case T.Let{bs, _, f}:
      Bool.or(Term.mentions(bs, w), Term.mentions(f, w))
    case T.Typ{g}:
      Term.mentions(g, w)
    case T.Min{a, b}:
      Bool.or(Term.mentions(a, w), Term.mentions(b, w))
    case T.All{_, _, A, _, B}:
      Bool.or(Term.mentions(A, w), Term.mentions(B, w))
    case T.Lam{_, _, _, f}:
      Term.mentions(f, w)
    case T.Ap{f, x}:
      Bool.or(Term.mentions(f, w), Term.mentions(x, w))
    case T.Adt{_, xs, _}:
      Term.mentions(xs, w)
    case T.Ctr{_, xs}:
      Term.mentions(xs, w)
    case T.Mat{_, h, m}:
      Bool.or(Term.mentions(h, w), Term.mentions(m, w))
    case T.Eql{a, b, X}:
      Bool.or(Term.mentions(a, w), Bool.or(Term.mentions(b, w), Term.mentions(X, w)))
    case T.Rwt{e, P, f}:
      Bool.or(Term.mentions(e, w), Bool.or(Term.mentions(P, w), Term.mentions(f, w)))
    case T.Ann{x, X}:
      Bool.or(Term.mentions(x, w), Term.mentions(X, w))
    case T.At{x, X}:
      Bool.or(Term.mentions(x, w), Term.mentions(X, w))
    case T.Arg{x, r}:
      Bool.or(Term.mentions(x, w), Term.mentions(r, w))
    case T.Bind{_, _, v, r}:
      Bool.or(Term.mentions(v, w), Term.mentions(r, w))
    case _:
      False{}

# Normal forms
# ------------

type Nj is Data:
  Nj.term{t: T.Term}
  Nj.of{t: T.Term}
  Nj.args{xs: T.Term}
  # what a match does after the constructors ks
  Nj.rest{m: T.Term, ks: List<&2, U32>}

def Own.gone(m: Maybe<&2, T.Own>, ks: List<&2, U32>) -> S.C(Bool):
  match m:
    case Some{T.Own{_, d}}:
      S.C.bind(Maybe<&2, T.Tld>, Bool, S.C.tld(d), t => S.C.pure(Bool, Tld.gone(t, ks)))
    case None{}:
      S.C.pure(Bool, False{})

# whether ks are all the constructors of their datatype
def Ctrs.all(ks: List<&2, U32>) -> S.C(Bool):
  match ks:
    case Nil{}:
      S.C.pure(Bool, False{})
    case Con{+k, r}:
      S.C.bind(T.Book, Bool, S.C.book, b => Own.gone(T.Book.own(b, k), Con{k, r}))

# the normal form of t, written out, where d binders are around it
def Snf.go(n: Nat, j: Nj, +d: U32) -> S.C(T.Term):
  match n j:
    case 0n _:
      S.C.out(T.Term, "a term with no normal form")
    case 1n+p Nj.term{t}:
      S.C.bind(T.Term, T.Term, S.C.wnf(t), u => Snf.go(p, Nj.of{u}, d))
    case 1n+p Nj.of{T.Typ{g}}:
      S.C.bind(T.Term, T.Term, Snf.go(p, Nj.term{g}, d), g => S.C.pure(T.Term, T.Typ{g}))
    case 1n++p Nj.of{T.Min{a, b}}:
      do S.C<T.Term>:
        x : T.Term <- Snf.go(p, Nj.term{a}, d)
        y : T.Term <- Snf.go(p, Nj.term{b}, d)
        return T.Min{x, y}
    case 1n++p Nj.of{T.All{q, i, A, e, B}}:
      do S.C<T.Term>:
        X : T.Term <- Snf.go(p, Nj.term{A}, d)
        Y : T.Term <- Snf.go(p, Nj.term{T.Term.at(i, T.Var{d}, e, B)}, U32.add(d, 1))
        return T.All{q, d, X, T.Nul{}, Y}
    case 1n+p Nj.of{T.Lam{q, i, e, f}}:
      do S.C<T.Term>:
        g : T.Term <- Snf.go(p, Nj.term{T.Term.at(i, T.Var{d}, e, f)}, U32.add(d, 1))
        # the source uses the variable as often as it may: what is written out here can use it more often
        return T.Lam{Bk.Quan.Q2{}, d, T.Nul{}, g}
    case 1n+p Nj.of{T.Ap{T.Ref{k}, x}}:
      S.C.bind(T.Term, T.Term, Snf.go(p, Nj.term{x}, d), y => S.C.pure(T.Term, T.Ap{T.Ref{k}, y}))
    case 1n++p Nj.of{T.Ap{f, x}}:
      do S.C<T.Term>:
        g : T.Term <- Snf.go(p, Nj.term{f}, d)
        y : T.Term <- Snf.go(p, Nj.term{x}, d)
        return T.Ap{g, y}
    case 1n+p Nj.of{T.Adt{k, xs, r}}:
      S.C.bind(T.Term, T.Term, Snf.go(p, Nj.args{xs}, d), ys => S.C.pure(T.Term, T.Adt{k, ys, r}))
    case 1n+p Nj.of{T.Ctr{k, xs}}:
      S.C.bind(T.Term, T.Term, Snf.go(p, Nj.args{xs}, d), ys => S.C.pure(T.Term, T.Ctr{k, ys}))
    case 1n+p Nj.of{T.Mat{k, h, m}}:
      Snf.go(p, Nj.rest{T.Mat{k, h, m}, Nil{}}, d)
    case 1n++p Nj.rest{T.Mat{+k, h, +m}, ks}:
      +js = {Con{k, ks} : List<&2, U32>}
      do S.C<T.Term>:
        g : T.Term <- Snf.go(p, Nj.term{h}, d)
        # an arm after the last constructor never runs
        dead : Bool <- Ctrs.all(js)
        l : T.Term <- S.C.if(T.Term, dead, u => S.C.pure(T.Term, T.Efq{}), u => S.C.bind(T.Term, T.Term, S.C.wnf(m), n => Snf.go(p, Nj.rest{n, js}, d)))
        return T.Mat{k, g, l}
    case 1n+p Nj.rest{t, _}:
      Snf.go(p, Nj.of{t}, d)
    case 1n++p Nj.of{T.Eql{a, b, X}}:
      do S.C<T.Term>:
        x : T.Term <- Snf.go(p, Nj.term{a}, d)
        y : T.Term <- Snf.go(p, Nj.term{b}, d)
        Y : T.Term <- Snf.go(p, Nj.term{X}, d)
        return T.Eql{x, y, Y}
    case 1n++p Nj.of{T.Rwt{a, b, X}}:
      do S.C<T.Term>:
        x : T.Term <- Snf.go(p, Nj.term{a}, d)
        y : T.Term <- Snf.go(p, Nj.term{b}, d)
        Y : T.Term <- Snf.go(p, Nj.term{X}, d)
        return T.Rwt{x, y, Y}
    case 1n+_ Nj.of{t}:
      S.C.pure(T.Term, t)
    case 1n++p Nj.args{T.Arg{x, r}}:
      do S.C<T.Term>:
        y : T.Term <- Snf.go(p, Nj.term{x}, d)
        s : T.Term <- Snf.go(p, Nj.args{r}, d)
        return T.Arg{y, s}
    case 1n+_ Nj.args{_}:
      S.C.pure(T.Term, T.End{})

def Known.value(m: Maybe<&2, Known>, i: U32, r: T.Term) -> T.Term:
  match m:
    case Some{Known{_, _, Some{v}, _}}:
      T.Bnd{i, v, r}
    case _:
      r

# the environment of the first n variables that stand for a term
def Scope.values(n: Nat, +s: Scope, e: T.Term) -> T.Term:
  match n:
    case 0n:
      e
    case 1n++p:
      +i = U32.from_nat(p)
      Scope.values(p, s, Known.value(Scope.known(s, i), i, e))

def Closed.of(open_: Bool, v: T.Term) -> Maybe<&2, T.Term>:
  match open_:
    case True{}:
      None{}
    case False{}:
      Some{v}

# x with the terms that its variables stand for, and its normal form v
type Norm is Data:
  Norm{x: T.Term, v: T.Term}

def C.norm(x: T.Term, +s: Scope) -> S.C(Norm):
  +d = Scope.d(s)
  do S.C<Norm>:
    y : T.Term <- S.C.lower(x, d)
    +z : T.Term = T.Term.with(Scope.values(U32.to_nat(d), s, T.Nul{}), y)
    v : T.Term <- Snf.go(H.Fuel, Nj.term{z}, d)
    return Norm{z, v}

# x as a column (Item), when it depends on no value of the run
def Norm.col(n: Norm, +d: U32) -> S.C(Maybe<&2, T.Term>):
  match n:
    case Norm{x, +v}:
      do S.C<Maybe<&2, T.Term>>:
        y : T.Term <- S.C.lower(x, d)
        +y : T.Term = y
        +raw : T.Term = Bool.pick(T.Term, Term.mentions(y, Which.below{d}), v, y)
        c : T.Term <- S.C.lower(T.Ann{raw, v}, 0)
        return Closed.of(Term.mentions(v, Which.below{d}), c)

def C.col(x: T.Term, +s: Scope) -> S.C(Maybe<&2, T.Term>):
  S.C.bind(Norm, Maybe<&2, T.Term>, C.norm(x, s), n => Norm.col(n, Scope.d(s)))

def Norm.v(n: Norm) -> T.Term:
  match n:
    case Norm{_, v}:
      v

# the normal form of x, when it depends on no value of the run
def C.closed(x: T.Term, +s: Scope) -> S.C(Maybe<&2, T.Term>):
  +d = Scope.d(s)
  do S.C<Maybe<&2, T.Term>>:
    n : Norm <- C.norm(x, s)
    +v : T.Term = Norm.v(n)
    w : T.Term <- S.C.lower(v, 0)
    return Closed.of(Term.mentions(v, Which.below{d}), w)

# whether t names the variable of a let
def C.has_let(t: T.Term, d: U32) -> S.C(Bool):
  S.C.read(Bool, s => Term.mentions(H.Term.lower(~True{}, H.Fuel, S.St.heap(s), T.Nul{}, t, d), Which.some{[T.Var.none]}))

# Two terms with the same normal form
# -----------------------------------
#
# The two are computed side by side, and the walk stops at the first node that differs: the whole normal forms can be
# far larger than what tells them apart.

# what is left to compare, below d binders
type Sub is Data:
  Sub.term{a: T.Term, b: T.Term, d: U32}
  # two weak head normal forms
  Sub.of{a: T.Term, b: T.Term, d: U32}
  # the heads of two calls that do not go on
  Sub.head{a: T.Term, b: T.Term, d: U32}
  Sub.args{xs: T.Term, ys: T.Term, d: U32}
  # what two matches do after the constructors ks
  Sub.rest{a: T.Term, b: T.Term, ks: List<&2, U32>, d: U32}

def Subs() -> Data:
  List<&2, Sub>

def Quan.num(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

def Nums.same(xs: List<&2, U32>, same: Bool, ys: List<&2, U32>) -> Bool:
  match xs same ys:
    case Nil{} True{} Nil{}:
      True{}
    case Con{x, r} True{} Con{y, s}:
      Nums.same(r, U32.is_eq(x, y), s)
    case _ _ _:
      False{}

# the parts js, unless ok is false: then the terms differ
def Subs.when(ok: Bool, js: Subs) -> Maybe<&2, Subs>:
  match ok:
    case True{}:
      Some{js}
    case False{}:
      None{}

# whether both are one cell
def Terms.are_one(a: T.Term, b: T.Term) -> Bool:
  match a b:
    case T.Adr{a} T.Adr{b}:
      U32.is_eq(a, b)
    case _ _:
      False{}

# what makes two weak head normal forms the same, but for two matches
def Subs.of(a: T.Term, b: T.Term, +d: U32) -> Maybe<&2, Subs>:
  match a b:
    case T.Typ{g} T.Typ{h}:
      Some{[Sub.term{g, h, d}]}
    case T.Min{a, x} T.Min{b, y}:
      Some{[Sub.term{a, b, d}, Sub.term{x, y, d}]}
    case T.All{q, i, A, e, B} T.All{r, j, C, f, D}:
      Subs.when(U32.is_eq(Quan.num(q), Quan.num(r)), [Sub.term{A, C, d}, Sub.term{T.Term.at(i, T.Var{d}, e, B), T.Term.at(j, T.Var{d}, f, D), U32.add(d, 1)}])
    case T.Lam{_, i, e, f} T.Lam{_, j, h, g}:
      Some{[Sub.term{T.Term.at(i, T.Var{d}, e, f), T.Term.at(j, T.Var{d}, h, g), U32.add(d, 1)}]}
    case T.Ap{f, x} T.Ap{g, y}:
      Some{[Sub.head{f, g, d}, Sub.term{x, y, d}]}
    case T.Adt{k, xs, r} T.Adt{j, ys, s}:
      Subs.when(Nums.same(r, U32.is_eq(k, j), s), [Sub.args{xs, ys, d}])
    case T.Ctr{k, xs} T.Ctr{j, ys}:
      Subs.when(U32.is_eq(k, j), [Sub.args{xs, ys, d}])
    case T.Eql{a, x, X} T.Eql{b, y, Y}:
      Some{[Sub.term{a, b, d}, Sub.term{x, y, d}, Sub.term{X, Y, d}]}
    case T.Rwt{a, x, X} T.Rwt{b, y, Y}:
      Some{[Sub.term{a, b, d}, Sub.term{x, y, d}, Sub.term{X, Y, d}]}
    case T.Var{i} T.Var{j}:
      Subs.when(U32.is_eq(i, j), Nil{})
    case T.Ref{k} T.Ref{j}:
      Subs.when(U32.is_eq(k, j), Nil{})
    case T.Qan{q} T.Qan{r}:
      Subs.when(U32.is_eq(Quan.num(q), Quan.num(r)), Nil{})
    case T.Num{v} T.Num{w}:
      Subs.when(U32.is_eq(v, w), Nil{})
    case T.Wrd{k, v} T.Wrd{j, w}:
      Subs.when(Bool.and(U32.is_eq(k, j), U32.is_eq(v, w)), Nil{})
    case T.Str{x} T.Str{y}:
      Subs.when(Nums.same(x, True{}, y), Nil{})
    case T.Qnt{} T.Qnt{}:
      Some{Nil{}}
    case T.Efq{} T.Efq{}:
      Some{Nil{}}
    case T.Rfl{} T.Rfl{}:
      Some{Nil{}}
    case _ _:
      None{}

def Subs.args(xs: T.Term, ys: T.Term, +d: U32) -> Maybe<&2, Subs>:
  match xs ys:
    case T.Arg{x, r} T.Arg{y, s}:
      Some{[Sub.term{x, y, d}, Sub.args{r, s, d}]}
    case T.Arg{_, _} _:
      None{}
    case _ T.Arg{_, _}:
      None{}
    case _ _:
      Some{Nil{}}

def C.sub(j: Sub) -> S.C(Maybe<&2, Subs>):
  S.C.pure(Maybe<&2, Subs>, Some{[j]})

# the parts of j, or none when its two terms differ
def Sub.step(j: Sub) -> S.C(Maybe<&2, Subs>):
  match j:
    case Sub.term{+a, +b, +d}:
      S.C.if(Maybe<&2, Subs>, Terms.are_one(a, b), u => S.C.pure(Maybe<&2, Subs>, Some{Nil{}}), u => do S.C<Maybe<&2, Subs>>:
        x : T.Term <- S.C.wnf(a)
        y : T.Term <- S.C.wnf(b)
        C.sub(Sub.of{x, y, d}))
    case Sub.of{T.Mat{k, h, m}, T.Mat{j, g, l}, d}:
      C.sub(Sub.rest{T.Mat{k, h, m}, T.Mat{j, g, l}, Nil{}, d})
    case Sub.of{a, b, d}:
      S.C.pure(Maybe<&2, Subs>, Subs.of(a, b, d))
    case Sub.head{T.Ref{k}, T.Ref{j}, _}:
      S.C.pure(Maybe<&2, Subs>, Subs.when(U32.is_eq(k, j), Nil{}))
    case Sub.head{T.Ref{k}, b, d}:
      S.C.bind(T.Term, Maybe<&2, Subs>, S.C.wnf(b), y => C.sub(Sub.of{T.Ref{k}, y, d}))
    case Sub.head{a, T.Ref{j}, d}:
      S.C.bind(T.Term, Maybe<&2, Subs>, S.C.wnf(a), x => C.sub(Sub.of{x, T.Ref{j}, d}))
    case Sub.head{a, b, d}:
      C.sub(Sub.term{a, b, d})
    case Sub.args{xs, ys, d}:
      S.C.pure(Maybe<&2, Subs>, Subs.args(xs, ys, d))
    case Sub.rest{T.Mat{+k, h, +m}, T.Mat{j, g, +l}, ks, +d}:
      +js = {Con{k, ks} : List<&2, U32>}
      do S.C<Maybe<&2, Subs>>:
        # an arm after the last constructor never runs
        dead : Bool <- Ctrs.all(js)
        r : Subs <- S.C.if(Subs, dead, u => S.C.pure(Subs, Nil{}), u => do S.C<Subs>:
          x : T.Term <- S.C.wnf(m)
          y : T.Term <- S.C.wnf(l)
          return [Sub.rest{x, y, js, d}])
        return Subs.when(U32.is_eq(k, j), Con{Sub.term{h, g, d}, r})
    case Sub.rest{a, b, _, d}:
      S.C.pure(Maybe<&2, Subs>, Subs.of(a, b, d))

def Subs.go(n: Nat, m: Maybe<&2, Subs>) -> S.C(Bool):
  match n m:
    case 0n _:
      S.C.out(Bool, "a term with no normal form")
    case 1n+_ None{}:
      S.C.pure(Bool, False{})
    case 1n+_ Some{Nil{}}:
      S.C.pure(Bool, True{})
    case 1n+p Some{Con{j, r}}:
      S.C.bind(Maybe<&2, Subs>, Bool, Sub.step(j), m => Subs.go(p, Maybe.map(&2, Subs, Subs, js => List.append(&2, Sub, js, r), m)))

# whether a and b, below d binders, have the same normal form
def C.same(a: T.Term, b: T.Term, d: U32) -> S.C(Bool):
  S.C.catch(Bool, Subs.go(H.Fuel, Some{[Sub.term{a, b, d}]}), x => S.C.pure(Bool, False{}))

# Kinds
# -----

def Tld.type(t: Maybe<&2, T.Tld>) -> Maybe<&2, T.Term>:
  match t:
    case Some{T.Dat{_, _, A, _, _, _}}:
      Some{A}
    case Some{T.Def{_, _, _, A, _, _, _, _, _, _}}:
      Some{A}
    case None{}:
      None{}

def Quan.kind(m: Maybe<&2, T.Term>) -> U32:
  match m:
    case None{}:
      0
    case Some{T.Qan{Bk.Quan.Q2{}}}:
      2
    case Some{_}:
      1

def Kind.of(K: T.Term, s: Scope) -> S.C(U32):
  match K:
    case T.Typ{g}:
      S.C.bind(Maybe<&2, T.Term>, U32, C.closed(g, s), m => S.C.pure(U32, Quan.kind(m)))
    case _:
      S.C.pure(U32, 0)

def Kind.fill(A: Maybe<&2, T.Term>, xs: T.Term, s: Scope) -> S.C(U32):
  match A:
    case None{}:
      S.C.pure(U32, 0)
    case Some{A}:
      do S.C<U32>:
        B : T.Term <- S.C.fill(xs, A)
        K : T.Term <- S.C.wnf(B)
        Kind.of(K, s)

def Kind.head(h: T.Term, xs: T.Term, s: Scope) -> S.C(U32):
  match h:
    case T.Adt{k, xs, _}:
      S.C.bind(Maybe<&2, T.Tld>, U32, S.C.tld(k), t => Kind.fill(Tld.type(t), xs, s))
    case T.Ref{k}:
      S.C.bind(Maybe<&2, T.Tld>, U32, S.C.tld(k), t => Kind.fill(Tld.type(t), xs, s))
    case _:
      S.C.pure(U32, 0)

def Kind.now(A: T.Term, s: Scope) -> S.C(U32):
  do S.C<U32>:
    +p : T.Spine <- C.spine(A)
    h : T.Term <- S.C.strip(T.Spine.head(p))
    Kind.head(h, T.Spine.args(p), s)

# 2 when A is Data, 1 when it is Type, and 0 when only the kernel can say. A type that is a call of a λ says it after a step
def C.kind(+A: T.Term, +s: Scope) -> S.C(U32):
  S.C.catch(U32, do S.C<U32>:
    k : U32 <- Kind.now(A, s)
    +k : U32 = k
    S.C.if(U32, U32.is_zero(k), u => S.C.bind(T.Term, U32, S.C.wnf(A), B => Kind.now(B, s)), u => S.C.pure(U32, k)), x => S.C.pure(U32, 0))
