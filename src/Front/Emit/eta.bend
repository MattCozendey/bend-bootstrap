import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ./state.bend as S
import ./scope.bend as Sc
import ../../Shared/tree.bend as Tr
import ../../Shared/ctrl.bend as Ct

# Long forms
# ==========
#
# eta_finite of bend/bend2/safe.ts: a function goes out as λs over all its arguments, when its type has an end.

def Nat.of_if(hit: Bool, v: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the number that t is
def Nat.of_term(t: T.Term, +n: U32) -> Maybe<&2, U32>:
  match t:
    case T.Num{v}:
      Some{U32.add(v, n)}
    case T.Ctr{k, T.Arg{x, T.End{}}}:
      Nat.of_if(U32.is_eq(k, X.K.Succ), u => Nat.of_term(x, U32.add(n, 1)))
    case T.Ctr{k, T.End{}}:
      Nat.of_if(U32.is_eq(k, X.K.Zero), u => Some{n})
    case _:
      None{}

# the number that t is, when each of its parts that is a number is a T.Num already
def Nat.of_parts(t: T.Term) -> Maybe<&2, U32>:
  match t:
    case T.Ctr{k, T.Arg{T.Num{v}, T.End{}}}:
      Nat.of_if(U32.is_eq(k, X.K.Succ), u => Some{U32.add(v, 1)})
    case T.Ctr{k, T.End{}}:
      Nat.of_if(U32.is_eq(k, X.K.Zero), u => Some{0})
    case _:
      None{}

def Nat.fold(m: Maybe<&2, U32>, t: T.Term) -> T.Term:
  match m:
    case Some{v}:
      T.Num{v}
    case None{}:
      t

# n times Succ around t
def Nat.around(n: Nat, t: T.Term) -> T.Term:
  match n:
    case 0n:
      t
    case 1n+n:
      Nat.around(n, T.Ctr{X.K.Succ, T.Term.args1(t)})

# the heap when the term x was found to be the large number v: the heap h of before, where a cell has the number at once
def Num.heap(x: T.Term, v: U32, +h: H.Heap) -> H.Heap:
  match x:
    case T.Adr{+a}:
      Ct.If(~H.Heap, H.Heap.is_frozen(h, a), u => h, u => H.Heap.put(h, a, H.Rdy{T.Num{v}}))
    case _:
      h

# t is what x is, and h the heap before. The steps that led to a large number leave nothing. All else that was computed stays, since
# the terms that go out later show it
def Datum.known(+t: T.Term, x: T.Term, h: H.Heap) -> S.C(T.Term):
  match t:
    case T.Num{+v}:
      S.C.if(T.Term, U32.is_gt(v, 4096), u => S.C.bind(Unit, T.Term, S.C.set_heap(Num.heap(x, v, h)), u => S.C.pure(T.Term, T.Num{v})),
        u => S.C.pure(T.Term, T.Num{v}))
    case t:
      S.C.pure(T.Term, t)

type Dj is Data:
  Dj.term{t: T.Term}
  Dj.of{t: T.Term, x: T.Term}
  Dj.args{xs: T.Term}
  # n times Succ around x, and the same with the weak head normal form t of x
  Dj.num{n: U32, x: T.Term}
  Dj.num_of{n: U32, t: T.Term, x: T.Term}

def Num.after(+n: U32, t: T.Term) -> T.Term:
  match t:
    case T.Num{v}:
      T.Num{U32.add(n, v)}
    case t:
      Nat.around(U32.to_nat(n), t)

# x with its data computed: constructors down, a Nat as its number, a datatype at its head
def Datum.go(n: Nat, j: Dj) -> S.C(T.Term):
  match n j:
    case 0n _:
      S.C.pure(T.Term, T.Hol{})
    case 1n+p Dj.term{+x}:
      do S.C<T.Term>:
        h : H.Heap <- S.C.heap
        w : T.Term <- S.C.wnf(x)
        t : T.Term <- Datum.go(p, Dj.of{w, x})
        Datum.known(t, x, h)
    case 1n++p Dj.of{T.Ctr{+k, T.Arg{+y, T.End{}}}, _}:
      S.C.if(T.Term, U32.is_eq(k, X.K.Succ), u => Datum.go(p, Dj.num{1, y}),
        u => S.C.bind(T.Term, T.Term, Datum.go(p, Dj.args{T.Term.args1(y)}), ys => S.C.pure(T.Term, T.Ctr{k, ys})))
    case 1n+p Dj.of{T.Ctr{k, xs}, _}:
      do S.C<T.Term>:
        +ys : T.Term <- Datum.go(p, Dj.args{xs})
        +t : T.Term = T.Ctr{k, ys}
        return Nat.fold(Nat.of_parts(t), t)
    case 1n+p Dj.num{n, +x}:
      S.C.bind(T.Term, T.Term, S.C.wnf(x), w => Datum.go(p, Dj.num_of{n, w, x}))
    case 1n++p Dj.num_of{+n, T.Ctr{+k, T.Arg{+y, T.End{}}}, +x}:
      S.C.if(T.Term, U32.is_eq(k, X.K.Succ), u => Datum.go(p, Dj.num{U32.add(n, 1), y}),
        u => S.C.bind(T.Term, T.Term, Datum.go(p, Dj.args{T.Term.args1(y)}), ys => S.C.pure(T.Term, Nat.around(U32.to_nat(n), T.Ctr{k, ys}))))
    case 1n+_ Dj.num_of{n, T.Num{v}, _}:
      S.C.pure(T.Term, T.Num{U32.add(n, v)})
    case 1n+p Dj.num_of{+n, w, x}:
      S.C.bind(T.Term, T.Term, Datum.go(p, Dj.of{w, x}), t => S.C.pure(T.Term, Num.after(n, t)))
    case 1n+_ Dj.of{T.Adt{k, xs, r}, _}:
      S.C.pure(T.Term, T.Adt{k, xs, r})
    case 1n+_ Dj.of{+w, x}:
      S.C.pure(T.Term, Bool.pick(T.Term, L.Term.is_lit(w), w, x))
    case 1n++p Dj.args{T.Arg{x, r}}:
      do S.C<T.Term>:
        y : T.Term <- Datum.go(p, Dj.term{x})
        s : T.Term <- Datum.go(p, Dj.args{r})
        return T.Arg{y, s}
    case 1n+_ Dj.args{_}:
      S.C.pure(T.Term, T.End{})

# The size of a type, and whether one holds another
# -------------------------------------------------

def Term.size(+t: T.Term) -> U32:
  match t:
    case T.Num{v}:
      v
    case T.Let{bs, _, f}:
      U32.add(1, U32.add(Term.size(bs), Term.size(f)))
    case T.Typ{g}:
      U32.add(1, Term.size(g))
    case T.Min{a, b}:
      U32.add(1, U32.add(Term.size(a), Term.size(b)))
    case T.All{_, _, A, _, B}:
      U32.add(1, U32.add(Term.size(A), Term.size(B)))
    case T.Lam{_, _, _, f}:
      U32.add(1, Term.size(f))
    case T.Ap{f, x}:
      U32.add(1, U32.add(Term.size(f), Term.size(x)))
    case T.Adt{_, xs, _}:
      U32.add(1, Term.size(xs))
    case T.Ctr{_, xs}:
      U32.add(1, Term.size(xs))
    case T.Mat{_, h, m}:
      U32.add(1, U32.add(Term.size(h), Term.size(m)))
    case T.Eql{a, b, X}:
      U32.add(1, U32.add(Term.size(a), U32.add(Term.size(b), Term.size(X))))
    case T.Rwt{a, b, X}:
      U32.add(1, U32.add(Term.size(a), U32.add(Term.size(b), Term.size(X))))
    case T.Ann{x, X}:
      U32.add(1, U32.add(Term.size(x), Term.size(X)))
    case T.At{x, _}:
      Term.size(x)
    case T.Arg{x, r}:
      U32.add(Term.size(x), Term.size(r))
    case T.Bind{_, _, v, r}:
      U32.add(Term.size(v), Term.size(r))
    case T.End{}:
      0
    case _:
      1

# the terms in t
def Term.kids(t: T.Term) -> T.Term:
  match t:
    case T.Let{T.Bind{_, _, v, _}, _, f}:
      T.Term.args2(v, f)
    case T.Typ{g}:
      T.Term.args1(g)
    case T.Min{a, b}:
      T.Term.args2(a, b)
    case T.All{_, _, A, _, B}:
      T.Term.args2(A, B)
    case T.Lam{_, _, _, f}:
      T.Term.args1(f)
    case T.Ap{f, x}:
      T.Term.args2(f, x)
    case T.Adt{_, xs, _}:
      xs
    case T.Ctr{_, xs}:
      xs
    case T.Mat{_, h, m}:
      T.Term.args2(h, m)
    case T.Eql{a, b, X}:
      T.Arg{a, T.Term.args2(b, X)}
    case T.Rwt{a, b, X}:
      T.Arg{a, T.Term.args2(b, X)}
    case T.Ann{x, X}:
      T.Term.args2(x, X)
    case T.At{x, X}:
      T.Term.args2(x, X)
    case _:
      T.End{}

# what the first node of t is, without its terms. All variables are the same
def Term.tag(t: T.Term) -> X.Bytes:
  match t:
    case T.Var{_}:
      K.tag(0, Nil{})
    case T.Ref{k}:
      K.tag(1, K.num(k, Nil{}))
    case T.Adt{k, _, r}:
      K.tag(2, K.num(k, K.nums(r, Nil{})))
    case T.Ctr{k, _}:
      K.tag(3, K.num(k, Nil{}))
    case T.Mat{k, _, _}:
      K.tag(4, K.num(k, Nil{}))
    case T.Wrd{k, _}:
      K.tag(5, K.num(k, Nil{}))
    case T.All{_, _, _, _, _}:
      K.tag(6, Nil{})
    case T.Lam{_, _, _, _}:
      K.tag(7, Nil{})
    case T.Ap{_, _}:
      K.tag(8, Nil{})
    case T.Let{_, _, _}:
      K.tag(9, Nil{})
    case T.Typ{_}:
      K.tag(10, Nil{})
    case T.Qnt{}:
      K.tag(11, Nil{})
    case T.Qan{_}:
      K.tag(12, Nil{})
    case T.Min{_, _}:
      K.tag(13, Nil{})
    case T.Num{_}:
      K.tag(14, Nil{})
    case T.Str{_}:
      K.tag(15, Nil{})
    case T.Efq{}:
      K.tag(16, Nil{})
    case T.Eql{_, _, _}:
      K.tag(17, Nil{})
    case T.Rfl{}:
      K.tag(18, Nil{})
    case T.Rwt{_, _, _}:
      K.tag(19, Nil{})
    case _:
      K.tag(20, Nil{})

def Bool.or_else(a: Bool, b: Unit -> Bool) -> Bool:
  match a:
    case True{}:
      True{}
    case False{}:
      b(Unit{})

type Ej is Data:
  Ej.pair{a: T.Term, b: T.Term}
  Ej.nums{m: Maybe<&2, U32>, n: Maybe<&2, U32>, a: T.Term, b: T.Term}
  # each one of the first in the one of the second at its place
  Ej.each{xs: T.Term, ys: T.Term}
  # a in one of the ys
  Ej.some{a: T.Term, ys: T.Term}

# whether b is a with more nodes in it
def Embeds.go(n: Nat, j: Ej) -> Bool:
  match n j:
    case 0n _:
      False{}
    case 1n+p Ej.pair{+a, +b}:
      Embeds.go(p, Ej.nums{Nat.of_term(a, 0), Nat.of_term(b, 0), a, b})
    case 1n+_ Ej.nums{Some{m}, Some{n}, _, _}:
      U32.is_le(m, n)
    case 1n++p Ej.nums{_, _, +a, +b}:
      Bool.or_else(X.Bool.and_then(Sd.Name.same(Term.tag(a), Term.tag(b)), u => Embeds.go(p, Ej.each{Term.kids(a), Term.kids(b)})),
        u => Embeds.go(p, Ej.some{a, Term.kids(b)}))
    case 1n++p Ej.each{T.Arg{x, r}, T.Arg{y, s}}:
      X.Bool.and_then(Embeds.go(p, Ej.pair{x, y}), u => Embeds.go(p, Ej.each{r, s}))
    case 1n+_ Ej.each{T.End{}, T.End{}}:
      True{}
    case 1n+_ Ej.each{_, _}:
      False{}
    case 1n++p Ej.some{+a, T.Arg{y, s}}:
      Bool.or_else(Embeds.go(p, Ej.pair{a, y}), u => Embeds.go(p, Ej.some{a, s}))
    case 1n+_ Ej.some{_, _}:
      False{}

# Types without their place
# -------------------------

def Level.free(+i: U32, +d: U32, keep: Bool) -> U32:
  Bool.pick(U32, U32.is_lt(i, d), Bool.pick(U32, keep, i, T.Var.none), U32.add(2147483648, U32.sub(i, d)))

# the written term t, with its binders numbered from the level d on. keep: each variable below d stays what it
# is; else they are all the same
def Term.free(t: T.Term, +d: U32, +keep: Bool) -> T.Term:
  match t:
    case T.Var{i}:
      T.Var{Level.free(i, d, keep)}
    case T.Let{bs, _, f}:
      T.Let{Term.free(bs, d, keep), T.Nul{}, Term.free(f, d, keep)}
    case T.Typ{g}:
      T.Typ{Term.free(g, d, keep)}
    case T.Min{a, b}:
      T.Min{Term.free(a, d, keep), Term.free(b, d, keep)}
    case T.All{q, i, A, _, B}:
      T.All{q, Level.free(i, d, keep), Term.free(A, d, keep), T.Nul{}, Term.free(B, d, keep)}
    case T.Lam{q, i, _, f}:
      T.Lam{q, Level.free(i, d, keep), T.Nul{}, Term.free(f, d, keep)}
    case T.Ap{f, x}:
      T.Ap{Term.free(f, d, keep), Term.free(x, d, keep)}
    case T.Adt{k, xs, r}:
      T.Adt{k, Term.free(xs, d, keep), r}
    case T.Ctr{k, xs}:
      T.Ctr{k, Term.free(xs, d, keep)}
    case T.Mat{k, h, m}:
      T.Mat{k, Term.free(h, d, keep), Term.free(m, d, keep)}
    case T.Eql{a, b, X}:
      T.Eql{Term.free(a, d, keep), Term.free(b, d, keep), Term.free(X, d, keep)}
    case T.Rwt{a, b, X}:
      T.Rwt{Term.free(a, d, keep), Term.free(b, d, keep), Term.free(X, d, keep)}
    case T.Ann{x, X}:
      T.Ann{Term.free(x, d, keep), Term.free(X, d, keep)}
    case T.At{x, X}:
      T.At{Term.free(x, d, keep), Term.free(X, d, keep)}
    case T.Arg{x, r}:
      T.Arg{Term.free(x, d, keep), Term.free(r, d, keep)}
    case T.Bind{q, i, v, r}:
      T.Bind{q, Level.free(i, d, keep), Term.free(v, d, keep), Term.free(r, d, keep)}
    case t:
      t

# The walk
# --------

# a call on the way to a type: the def at its head, or no name; the type; and its size
type Up is Data:
  Up{r: U32, x: T.Term, z: U32}

def Ups.grew(us: List<&2, Up>, +c: Up) -> Bool:
  match us c:
    case Nil{} _:
      False{}
    case Con{Up{r, x, z}, us} Up{+s, +y, +w}:
      Bool.or_else(X.Bool.and_then(Bool.and(U32.is_eq(r, s), U32.is_le(z, w)), u => Embeds.go(H.Fuel, Ej.pair{x, y})),
        u => Ups.grew(us, Up{s, y, w}))

def Fin.get(m: S.Em, k: U32) -> Maybe<&2, Bool>:
  match m:
    case S.Em{_, _, _, _, _, _, _, _, _, fin}:
      Tr.Tree.get(~Bool, fin, k)

def Fin.put(m: S.Em, k: U32, b: Bool) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, Tr.Tree.add(~Bool, fin, k, b)}

def Fin.say(k: U32, +b: Bool) -> S.C(Bool):
  S.C.bind(Unit, Bool, S.C.step(+s => S.St.with_em(s, Fin.put(S.St.em(s), k, b))), u => S.C.pure(Bool, b))

def Fin.known(k: U32) -> S.C(Maybe<&2, Bool>):
  S.C.read(Maybe<&2, Bool>, s => Fin.get(S.St.em(s), k))

def Fin.or(old: Maybe<&2, Bool>, no: S.C(Bool)) -> S.C(Bool):
  match old:
    case Some{b}:
      S.C.pure(Bool, b)
    case None{}:
      no

def Head.name(h: T.Term) -> U32:
  match h:
    case T.Ref{k}:
      k
    case _:
      X.K.none

def Term.is_all(h: T.Term) -> Bool:
  match h:
    case T.All{_, _, _, _, _}:
      True{}
    case _:
      False{}

def Ups.push(call: Bool, c: Up, us: List<&2, Up>) -> List<&2, Up>:
  match call:
    case True{}:
      Con{c, us}
    case False{}:
      us

type Fj is Data:
  Fj.type{A: T.Term, us: List<&2, Up>}
  # the same, with its key k. h: its head
  Fj.new{A: T.Term, us: List<&2, Up>, k: U32, x: T.Term, h: T.Term}
  Fj.parts{f: Maybe<&2, S.Fun>, us: List<&2, Up>, k: U32}

def Fin.go(n: Nat, j: Fj, +d: U32) -> S.C(Bool):
  match n j:
    case 0n _:
      S.C.pure(Bool, False{})
    case 1n+p Fj.type{A, us}:
      do S.C<Bool>:
        +sp : T.Spine <- Sc.C.spine(A)
        ys : T.Term <- Datum.go(H.Fuel, Dj.args{T.Spine.args(sp)})
        +h : T.Term = T.Spine.head(sp)
        +B : T.Term = T.Term.apps(ys, h)
        w : T.Term <- S.C.lower(B, d)
        +x : T.Term = Term.free(w, d, False{})
        +k : U32 <- S.C.key(K.tag(3, K.Term.key(x, Nil{})))
        old : Maybe<&2, Bool> <- Fin.known(k)
        g : T.Term <- S.C.strip(h)
        Fin.or(old, Fin.go(p, Fj.new{B, us, k, x, g}, d))
    case 1n++p Fj.new{+A, +us, +k, +x, +h}:
      +c = {Up{Head.name(h), x, Term.size(x)} : Up}
      +call = Bool.not(Term.is_all(h))
      S.C.if(Bool, X.Bool.and_then(call, u => Ups.grew(us, c)), u => Fin.say(k, False{}), u =>
        S.C.bind(Maybe<&2, S.Fun>, Bool, S.C.fun(A), f => Fin.go(p, Fj.parts{f, Ups.push(call, c, us), k}, d)))
    case 1n++p Fj.parts{Some{+f}, +us, +k}:
      do S.C<Bool>:
        a : Bool <- Fin.go(p, Fj.type{S.Fun.dom(f), us}, d)
        b : Bool <- Fin.go(p, Fj.type{S.Fun.at(f, T.Var{d}), us}, U32.add(d, 1))
        old : Maybe<&2, Bool> <- Fin.known(k)
        Fin.or(old, Fin.say(k, True{}))
    case 1n+_ Fj.parts{None{}, _, +k}:
      S.C.bind(Maybe<&2, Bool>, Bool, Fin.known(k), old => Fin.or(old, Fin.say(k, True{})))

# whether the type A, below d binders, has a finite long form
def C.finite(A: T.Term, d: U32) -> S.C(Bool):
  Fin.go(H.Fuel, Fj.type{A, Nil{}}, d)
