import Base
import ../../Book/impl.bend as Bk
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ./state.bend as S
import ./data.bend as C
import ./kernel.bend as Kr
import ./pack.bend as Pk
import ./solve.bend as Q
import ../../Shared/tree.bend as Tr
import ../../Shared/set.bend as Se
import ../../Shared/queue.bend as Qu
import ../../Shared/sort.bend as So
import ../../Shared/ctrl.bend as Ct

# Items
# =====
#
# What goes out: a def, a datatype or a group, at the arguments of its specialized parameters. An item has a
# number, its key, and a name for the kernel.

# Names of the kernel
# -------------------

def Hex.digit(+n: U32) -> Word(8n):
  Sd.Byte.from_u32(U32.add(n, Bool.pick(U32, U32.is_lt(n, 10), 48, 87)))

def Hex.code(+c: U32, +r: X.Bytes) -> X.Bytes:
  Bool.pick(X.Bytes, U32.is_lt(c, 16), Con{Hex.digit(c), r}, Con{Hex.digit(U32.shrn(c, 4n)), Con{Hex.digit(U32.and(c, 15)), r}})

def Code.is_plain(+c: U32, +first: Bool) -> Bool:
  Bool.or(Bool.and(X.Code.is_head(c), U32.is_ne(c, 95)), Bool.and(Bool.not(first), Bool.or(X.Code.is_digit(c), U32.is_eq(c, 46))))

# the name k in the letters of the kernel: _ is __, and any other letter that it lacks is _hex_
def Bytes.tt(k: X.Bytes, first: Bool) -> X.Bytes:
  match k:
    case Nil{}:
      Nil{}
    case Con{+b, r}:
      +c = Sd.Byte.to_u32(b)
      +t = Bytes.tt(r, False{})
      Ct.If(~X.Bytes, Code.is_plain(c, first), u => Con{b, t}, u =>
        +u0 = Sd.Byte.from_u32(95)
        Con{u0, Ct.If(~X.Bytes, U32.is_eq(c, 95), u1 => Con{u0, t}, u1 => Hex.code(c, Con{u0, t}))})

# the kernel's name for the name k of the source
def Name.tt.got(m: Maybe<&2, U32>, +k: U32) -> S.C(U32):
  match m:
    case Some{j}:
      S.C.pure(U32, j)
    case None{}:
      S.C.bind(X.Bytes, U32, S.C.text(k), t => S.C.bind(U32, U32, S.C.name(Bytes.tt(t, True{})),
        +j => S.C.bind(Unit, U32, S.C.step(s => S.St.with_tt(s, k, j)), u => S.C.pure(U32, j))))

def Name.tt(+k: U32) -> S.C(U32):
  S.C.bind(Maybe<&2, U32>, U32, S.C.read(Maybe<&2, U32>, s => Tr.Tree.get(~U32, S.St.tt(s), k)), m => Name.tt.got(m, k))

def Em.get() -> S.C(S.Em):
  S.C.read(S.Em, s => S.St.em(s))

def Em.set(m: S.Em) -> S.C(Unit):
  S.C.step(s => S.St.with_em(s, m))

def Em.taken(m: S.Em, k: U32) -> Bool:
  match m:
    case S.Em{_, _, _, _, taken, _, _, _, _, _}:
      Se.Keys.has(taken, k)

def Em.take(m: S.Em, k: U32) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, Se.Keys.add(taken, k), gs, st, grew, cs, fin}

# the first of k_i, k_(i + 1), .. that is not taken, or k itself when i is 0
def Fresh.go(n: Nat, +k: X.Bytes, +i: U32) -> S.C(U32):
  match n:
    case 0n:
      S.C.out(U32, "too many defs of one name")
    case 1n+p:
      do S.C<U32>:
        +j : U32 <- S.C.name(Ct.If(~X.Bytes, U32.is_zero(i), u => k, u => X.Bytes.cat(k, X.Bytes.cat(X.Bytes.of("_"), X.Bytes.num(i)))))
        +m : S.Em <- Em.get
        S.C.if(U32, Em.taken(m, j), u => Fresh.go(p, k, U32.add(i, 1)), u => S.C.bind(Unit, U32, Em.set(Em.take(m, j)), u => S.C.pure(U32, j)))

def Name.fresh(k: X.Bytes) -> S.C(U32):
  Fresh.go(H.Fuel, k, 0)

# a new name: the kernel's one of k, and then t
def Name.fresh_tt(k: U32, t: X.Bytes) -> S.C(U32):
  S.C.bind(X.Bytes, U32, S.C.text(k), j => Name.fresh(X.Bytes.cat(Bytes.tt(j, True{}), t)))

# Out
# ---

def Em.push(m: S.Em, d: Pk.Def) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{Con{d, out}, nm, seen, todo, taken, gs, st, grew, cs, fin}

# the def n goes out. o: the kernel never unfolds it
def Out.def(+n: U32, A: Kr.Ker, v: Kr.Ker, +o: Bool) -> S.C(Unit):
  +pA = Pk.Ker.pack(A)
  +pv = Pk.Ker.pack(v)
  do S.C<Unit>:
    S.C.ses(q => Q.Ses.def(n, Q.Dfn{pA, Some{pv}, o}, q))
    S.C.step(+s => S.St.with_em(s, Em.push(S.St.em(s), Pk.Def{n, pA, pv, o})))

# the def n, of the type A, is going out
def Out.going(n: U32, A: Kr.Ker) -> S.C(Unit):
  S.C.ses(v => Q.Ses.def(n, Q.Dfn{Pk.Ker.pack(A), None{}, True{}}, v))

# Keys
# ----

# a column as Sc.C.col gives it: the ~ argument as the source has it, or its simplest form
def Col.raw(c: T.Term) -> T.Term:
  match c:
    case T.Ann{x, _}:
      x
    case x:
      x

def Col.norm(c: T.Term) -> T.Term:
  match c:
    case T.Ann{_, v}:
      v
    case v:
      v

def Cols.any(cols: T.Term) -> Bool:
  match cols:
    case T.Arg{T.Nul{}, r}:
      Cols.any(r)
    case T.Arg{_, _}:
      True{}
    case _:
      False{}

# the arguments cols as they are written out
def Cols.lower(cols: T.Term) -> S.C(T.Term):
  match cols:
    case T.Arg{T.Nul{}, xs}:
      S.C.bind(T.Term, T.Term, Cols.lower(xs), ys => S.C.pure(T.Term, T.Arg{T.Nul{}, ys}))
    case T.Arg{x, xs}:
      do S.C<T.Term>:
        y : T.Term <- S.C.lower(x, 0)
        ys : T.Term <- Cols.lower(xs)
        return T.Arg{y, ys}
    case _:
      S.C.pure(T.Term, T.End{})

# the key of k at the arguments of the key cs, or of the group of k
def Item.key(g: Bool, k: U32, any: Bool, cs: X.Bytes) -> S.C(U32):
  match g any:
    case False{} False{}:
      S.C.pure(U32, k)
    case False{} True{}:
      S.C.key(K.tag(4, K.num(k, cs)))
    case True{} _:
      S.C.key(K.tag(5, K.num(k, cs)))

def Cols.tag(cols: T.Term) -> X.Bytes:
  match cols:
    case T.Arg{T.Nul{}, r}:
      Cols.tag(r)
    case T.Arg{T.Qan{Bk.Quan.Q0{}}, r}:
      X.Bytes.cat(X.Bytes.of("0"), Cols.tag(r))
    case T.Arg{T.Qan{Bk.Quan.Q1{}}, r}:
      X.Bytes.cat(X.Bytes.of("1"), Cols.tag(r))
    case T.Arg{T.Qan{Bk.Quan.Q2{}}, r}:
      X.Bytes.cat(X.Bytes.of("2"), Cols.tag(r))
    case T.Arg{_, r}:
      X.Bytes.cat(X.Bytes.of("v"), Cols.tag(r))
    case _:
      Nil{}

def Item.suffix(g: Bool, tag: X.Bytes) -> X.Bytes:
  match g tag:
    case False{} Nil{}:
      Nil{}
    case True{} Nil{}:
      X.Bytes.of(".group")
    case False{} t:
      X.Bytes.cat(X.Bytes.of(".q"), t)
    case True{} t:
      X.Bytes.cat(X.Bytes.of(".group.q"), t)

def Em.name(m: S.Em, key: U32) -> Maybe<&2, U32>:
  match m:
    case S.Em{_, nm, _, _, _, _, _, _, _, _}:
      Tr.Tree.get(~U32, nm, key)

def Em.name_as(m: S.Em, +key: U32, n: U32, i: Maybe<&2, S.Item>) -> S.Em:
  match m i:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin} Some{i}:
      S.Em{out, Tr.Tree.add(~U32, nm, key, n), seen, Qu.Queue.push_front(~S.Item, i, todo), taken, gs, st, grew, cs, fin}
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin} None{}:
      S.Em{out, Tr.Tree.add(~U32, nm, key, n), seen, todo, taken, gs, st, grew, cs, fin}

def Item.named(m: Maybe<&2, U32>, +i: S.Item) -> S.C(U32):
  match m i:
    case Some{n} _:
      S.C.pure(U32, n)
    case None{} S.Item{key, +k, +g, +cols}:
      do S.C<U32>:
        +n : U32 <- Name.fresh_tt(k, Item.suffix(g, Cols.tag(cols)))
        m : S.Em <- Em.get
        Em.set(Em.name_as(m, key, n, Some{S.Item{key, k, g, cols}}))
        S.C.ses(v => Q.Ses.own(n, Q.Own.item{k, g, cols}, v))
        return n

def Item.id(i: S.Item) -> U32:
  match i:
    case S.Item{key, _, _, _}:
      key

# the kernel's name of the item i. It goes out later, when it did not yet
def Item.name(+i: S.Item) -> S.C(U32):
  do S.C<U32>:
    m : S.Em <- Em.get
    Item.named(Em.name(m, Item.id(i)), i)

def Em.stack(m: S.Em) -> List<&2, S.Item>:
  match m:
    case S.Em{_, _, _, _, _, _, st, _, _, _}:
      st

def Items.k(st: List<&2, S.Item>) -> U32:
  match st:
    case Con{S.Item{_, k, _, _}, _}:
      k
    case Nil{}:
      X.K.none

# c, or the def that goes out is refused
def Going.need(c: Bool, why: String) -> S.C(Unit):
  S.C.bind(S.Em, Unit, Em.get, m => S.C.need(c, Items.k(Em.stack(m)), why))

def Em.asked.todo(old: Bool, i: S.Item, todo: Qu.Queue<S.Item>) -> Qu.Queue<S.Item>:
  match old:
    case True{}:
      todo
    case False{}:
      Qu.Queue.push_back(~S.Item, i, todo)

# m, with the item i to come after all the others, once
def Em.asked(m: S.Em, +key: U32, i: S.Item) -> S.Em:
  match m:
    case S.Em{out, nm, +seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, Se.Keys.add(seen, key), Em.asked.todo(Se.Keys.has(seen, key), i, todo), taken, gs, st, grew, cs, fin}

# the simplest form v of a ~ argument goes out, and the solver has to judge the one that the source has, x, when it is another
# one: x waits among the items (Item.finish) at its type A, for the template k
def Arg.ask(+x: T.Term, v: T.Term, +A: T.Term, +k: U32) -> S.C(Unit):
  do S.C<Unit>:
    +a : U32 <- S.C.key(K.Term.key(x, Nil{}))
    b : U32 <- S.C.key(K.Term.key(v, Nil{}))
    S.C.if(Unit, U32.is_eq(a, b), u => S.C.pure(Unit, Unit{}), u => do S.C<Unit>:
      A : T.Term <- S.C.lower(A, 0)
      +A : T.Term = A
      +key : U32 <- S.C.key(K.tag(8, K.Term.key(x, K.Term.key(A, Nil{}))))
      m : S.Em <- Em.get
      Em.set(Em.asked(m, key, S.Item{key, k, False{}, T.At{x, A}})))

# n less how many bytes bs has, with no look past the n-th
def Bytes.left(n: Nat, bs: X.Bytes) -> Nat:
  match n bs:
    case 0n _:
      0n
    case 1n+p Nil{}:
      1n+p
    case 1n+p Con{_, r}:
      Bytes.left(p, r)

# the arguments cols and their key. A long argument is there once, and the key has the number of its own key. left: how many bytes the
# arguments may have in all
type Keyed is Data:
  Keyed{cols: T.Term, key: X.Bytes, left: Nat}

def Keyed.nul(r: Keyed) -> Keyed:
  match r:
    case Keyed{cols, key, left}:
      Keyed{T.Arg{T.Nul{}, cols}, key, left}

# x: an argument of the bytes bs, and cs: its part of the key
def Keyed.con(x: T.Term, bs: X.Bytes, cs: X.Bytes, r: Keyed) -> Keyed:
  match r:
    case Keyed{cols, key, left}:
      Keyed{T.Arg{x, cols}, X.Bytes.cat(cs, key), Bytes.left(left, bs)}

# whether the bytes of x are no more than those of a number
def Col.is_short(x: T.Term) -> Bool:
  match x:
    case T.Qan{_}:
      True{}
    case T.Ref{_}:
      True{}
    case T.Num{_}:
      True{}
    case T.Var{_}:
      True{}
    case _:
      False{}

def Col.keyed(+x: T.Term, +r: Keyed) -> S.C(Keyed):
  +bs = K.Term.key(x, Nil{})
  S.C.if(Keyed, Col.is_short(x), u => S.C.pure(Keyed, Keyed.con(x, bs, bs, r)), u => do S.C<Keyed>:
    +a : U32 <- S.C.key(bs)
    y : T.Term <- S.C.arg(a, x)
    return Keyed.con(y, bs, K.tag(27, K.num(a, Nil{})), r))

def Cols.keyed(cols: T.Term) -> S.C(Keyed):
  match cols:
    case T.Arg{T.Nul{}, xs}:
      S.C.bind(Keyed, Keyed, Cols.keyed(xs), r => S.C.pure(Keyed, Keyed.nul(r)))
    case T.Arg{x, xs}:
      S.C.bind(Keyed, Keyed, Cols.keyed(xs), r => Col.keyed(x, r))
    case _:
      S.C.pure(Keyed, Keyed{T.End{}, Nil{}, 262144n})

def Item.keyed(+g: Bool, +k: U32, +any: Bool, r: Keyed) -> S.C(S.Item):
  match r:
    case Keyed{+cols, +key, +left}:
      do S.C<S.Item>:
        Going.need(Nat.is_gt(left, 0n), "a ~ argument that stops growing")
        +i : U32 <- Item.key(g, k, any, key)
        return S.Item{i, k, g, cols}

def Item.of(+g: Bool, +k: U32, +cols: T.Term) -> S.C(S.Item):
  +any = Cols.any(cols)
  S.C.bind(Keyed, S.Item, S.C.if(Keyed, any, u => Cols.keyed(cols), u => S.C.pure(Keyed, Keyed{cols, Nil{}, 1n})), r => Item.keyed(g, k, any, r))

# Going out
# ---------

def Em.seen(m: S.Em, key: U32) -> Bool:
  match m:
    case S.Em{_, _, seen, _, _, _, _, _, _, _}:
      Se.Keys.has(seen, key)

def Em.enter(m: S.Em, +i: S.Item) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, Se.Keys.add(seen, Item.id(i)), todo, taken, gs, Con{i, st}, grew, cs, fin}

# m, with the items that were going out in old
def Em.leave(m: S.Em, old: S.Em) -> S.Em:
  match m old:
    case S.Em{out, nm, seen, todo, taken, gs, _, grew, cs, fin} S.Em{_, _, _, _, _, _, st, _, _, _}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}

# m, where what goes out next is a part of i
def Em.inside(m: S.Em, i: S.Item) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, gs, Con{i, st}, grew, cs, fin}

# m, where what goes out next is a part of no def if dead (Items.def)
def Em.around(m: S.Em, dead: Bool) -> S.Em:
  match dead:
    case True{}:
      Em.inside(m, S.Item{X.K.none, X.K.none, True{}, T.End{}})
    case False{}:
      m

def Items.has(is_: List<&2, S.Item>, +key: U32) -> Bool:
  match is_:
    case Nil{}:
      False{}
    case Con{i, r}:
      Bool.or(U32.is_eq(Item.id(i), key), Items.has(r, key))

def Items.around(st: List<&2, S.Item>, key: U32) -> Bool:
  match st:
    case Nil{}:
      False{}
    case Con{i, r}:
      +k = key
      Bool.and(U32.is_ne(Item.id(i), k), Items.has(r, k))

# whether the item key is going out, and something else goes out in it
def Em.is_around(m: S.Em, +key: U32) -> Bool:
  Items.around(Em.stack(m), key)

# the def whose body the stack st checks: an instance of a template is a part of the def that calls it. None for a
# group, and for an instance that is only named
def Items.def(st: List<&2, S.Item>) -> Maybe<&2, U32>:
  match st:
    case Nil{}:
      None{}
    case Con{S.Item{_, _, True{}, _}, _}:
      None{}
    case Con{S.Item{_, k, False{}, cols}, r}:
      Ct.If(~Maybe<&2, U32>, Cols.any(cols), u => Items.def(r), u => Some{k})

# how many instances of templates go out in that def, one in the other
def Items.nested(st: List<&2, S.Item>) -> Nat:
  match st:
    case Nil{}:
      0n
    case Con{S.Item{_, _, _, cols}, r}:
      Ct.If(~Nat, Cols.any(cols), u => 1n+Items.nested(r), u => 0n)

def Em.group(m: S.Em, k: U32) -> Maybe<&2, S.Group>:
  match m:
    case S.Em{_, _, _, _, _, gs, _, _, _, _}:
      Tr.Tree.get(~S.Group, gs, k)

# the state old, with what lasts of the state new
def Em.undo(old: S.Em, new: S.Em) -> S.Em:
  match old new:
    case S.Em{out, nm, seen, todo, taken, _, st, _, cs, _} S.Em{_, _, _, _, _, gs, _, grew, _, fin}:
      S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}

def St.undo(old: S.St, new: S.St) -> S.St:
  match old new:
    case S.St{h, bk, _, now, model, said, em, _, _} S.St{_, _, ns, _, _, _, en, tt, ag}:
      S.St{h, bk, ns, now, model, said, Em.undo(em, en), tt, ag}

def Exn.is_group(x: S.Exn, key: U32) -> Bool:
  match x:
    case S.Exn.group{k}:
      U32.is_eq(k, key)
    case _:
      False{}

# what an item that failed with x leaves: when it is the group's outer one, nothing but the group
def Item.failed(-A: Data, +x: S.Exn, key: U32, old: S.St) -> S.C(A):
  S.C.if(A, Exn.is_group(x, key), u => S.C.bind(S.St, A, S.C.get, new => S.C.bind(Unit, A, S.C.set(St.undo(old, new)), u => S.C.throw(A, S.Exn.again{}))),
    u => S.C.throw(A, x))

# Bodies
# ------

def Tld.x(t: Maybe<&2, T.Tld>) -> Nat:
  match t:
    case Some{T.Def{_, x, _, _, _, _, _, _, _, _}}:
      x
    case _:
      0n

def Tld.body(t: Maybe<&2, T.Tld>) -> T.Term:
  match t:
    case Some{T.Def{_, _, _, _, Some{v}, _, _, _, _, _}}:
      v
    case _:
      T.Hol{}

# f applied to the terms xs, which are computed
def Terms.apply(xs: T.Term, f: T.Term) -> S.C(T.Term):
  match xs:
    case T.Arg{x, r}:
      S.C.bind(T.Term, T.Term, S.C.apply(f, x), g => Terms.apply(r, g))
    case _:
      S.C.pure(T.Term, f)

# n arguments that nothing names
def Args.dead(n: Nat) -> T.Term:
  match n:
    case 0n:
      T.End{}
    case 1n+n:
      T.Arg{T.Ref{X.K.none}, Args.dead(n)}

# the type of a declaration
def Tld.type(t: Maybe<&2, T.Tld>) -> T.Term:
  match t:
    case Some{T.Dat{_, _, A, _, _, _}}:
      A
    case Some{T.Def{_, _, _, A, _, _, _, _, _, _}}:
      A
    case None{}:
      T.Hol{}

# the body of the def k past its ~ parameters, written out: each binder has its level
def Body.open(k: U32) -> S.C(T.Term):
  do S.C<T.Term>:
    t : Maybe<&2, T.Tld> <- S.C.tld(k)
    +t : Maybe<&2, T.Tld> = t
    b : T.Term <- Terms.apply(Args.dead(Tld.x(t)), Tld.body(t))
    S.C.lower(b, 0)

# Groups
# ------
#
# Base declares some defs by a law and fills them after a def that calls them back. The kernel has no such
# circles, so these defs go out as one, their group (safe.ts, Group).

def Term.bare(t: T.Term) -> T.Term:
  match t:
    case T.Ann{x, _}:
      Term.bare(x)
    case T.At{x, _}:
      Term.bare(x)
    case t:
      t

# the arguments of t, when it is a call of k
def Call.args(t: T.Term, xs: T.Term, +k: U32) -> Maybe<&2, T.Term>:
  match t xs:
    case T.Ann{x, _} xs:
      Call.args(x, xs, k)
    case T.At{x, _} xs:
      Call.args(x, xs, k)
    case T.Ap{f, x} xs:
      Call.args(f, T.Arg{x, xs}, k)
    case T.Ref{j} T.Arg{x, r}:
      Bool.pick(Maybe<&2, T.Term>, U32.is_eq(j, k), Some{T.Arg{x, r}}, None{})
    case _ _:
      None{}

def Calls.or(m: Maybe<&2, T.Term>, acc: List<&2, T.Term>, rest: Unit -> List<&2, T.Term>) -> List<&2, T.Term>:
  match m:
    case Some{xs}:
      Con{xs, acc}
    case None{}:
      rest(Unit{})

# the arguments of each call of k in the term t
def Calls.of.go(t: T.Term, +k: U32, +acc: List<&2, T.Term>) -> List<&2, T.Term>:
  match t:
    case T.Ann{x, _}:
      Calls.of.go(x, k, acc)
    case T.At{x, _}:
      Calls.of.go(x, k, acc)
    case T.Ap{+f, +x}:
      Calls.or(Call.args(T.Ap{f, x}, T.End{}, k), acc, u => Calls.of.go(f, k, Calls.of.go(x, k, acc)))
    case T.Let{bs, _, f}:
      Calls.of.go(bs, k, Calls.of.go(f, k, acc))
    case T.Bind{_, _, v, r}:
      Calls.of.go(v, k, Calls.of.go(r, k, acc))
    case T.Typ{g}:
      Calls.of.go(g, k, acc)
    case T.Min{a, b}:
      Calls.of.go(a, k, Calls.of.go(b, k, acc))
    case T.All{_, _, A, _, C}:
      Calls.of.go(A, k, Calls.of.go(C, k, acc))
    case T.Lam{_, _, _, f}:
      Calls.of.go(f, k, acc)
    case T.Adt{_, xs, _}:
      Calls.of.go(xs, k, acc)
    case T.Ctr{_, xs}:
      Calls.of.go(xs, k, acc)
    case T.Arg{x, r}:
      Calls.of.go(x, k, Calls.of.go(r, k, acc))
    case T.Mat{_, h, m}:
      Calls.of.go(h, k, Calls.of.go(m, k, acc))
    case T.Eql{a, b, X}:
      Calls.of.go(a, k, Calls.of.go(b, k, Calls.of.go(X, k, acc)))
    case T.Rwt{e, P, f}:
      Calls.of.go(e, k, Calls.of.go(P, k, Calls.of.go(f, k, acc)))
    case _:
      acc

def Calls.of(t: T.Term, k: U32) -> List<&2, T.Term>:
  Calls.of.go(t, k, Nil{})

def Term.is_level(t: T.Term, i: U32) -> Bool:
  match t:
    case T.Var{j}:
      U32.is_eq(i, j)
    case _:
      False{}

def Arg.is_var(xs: T.Term, j: Nat, +i: U32) -> Bool:
  match xs j:
    case T.Arg{x, _} 0n:
      Term.is_level(Term.bare(x), i)
    case T.Arg{_, r} 1n+j:
      Arg.is_var(r, j, i)
    case _ _:
      False{}

# whether each call has the parameter j in its place
def Calls.keep(cs: List<&2, T.Term>, +j: U32) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{xs, r}:
      Bool.and(Arg.is_var(xs, U32.to_nat(j), j), Calls.keep(r, j))

def Nat.inc_if(c: Bool, n: Unit -> Nat) -> Nat:
  match c:
    case True{}:
      1n+n(Unit{})
    case False{}:
      0n

# how many of n parameters, from j on, each call passes in place
def Calls.lead(n: Nat, +cs: List<&2, T.Term>, +j: U32) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+n:
      Nat.inc_if(Calls.keep(cs, j), u => Calls.lead(n, cs, U32.add(j, 1)))

def Lams.count(t: T.Term) -> Nat:
  match t:
    case T.Ann{x, _}:
      Lams.count(x)
    case T.At{x, _}:
      Lams.count(x)
    case T.Lam{_, _, _, f}:
      1n+Lams.count(f)
    case _:
      0n

def Lead.of.go(cs: List<&2, T.Term>, +t: T.Term) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{c, r}:
      Calls.lead(Lams.count(t), Con{c, r}, 0)

def Lead.of(+t: T.Term, k: U32) -> Nat:
  Lead.of.go(Calls.of(t, k), t)

# the least lead of the helpers hs
def Leads.least(hs: List<&2, U32>, +k: U32, +n: Nat) -> S.C(Nat):
  match hs:
    case Nil{}:
      S.C.pure(Nat, n)
    case Con{h, r}:
      do S.C<Nat>:
        t : T.Term <- Body.open(h)
        +m : Nat = Lead.of(t, k)
        Leads.least(r, k, Bool.pick(Nat, Nat.is_lt(m, n), m, n))

def Tld.place(t: Maybe<&2, T.Tld>) -> U32:
  match t:
    case Some{T.Dat{_, _, _, _, _, at}}:
      at
    case Some{T.Def{_, _, _, _, _, _, _, _, at, _}}:
      at
    case None{}:
      0

# whether the def t is ready for a call at the place now. A def of Base is, and so is a foreign one
def Tld.ready(t: Maybe<&2, T.Tld>, now: Maybe<&2, U32>) -> Bool:
  match t now:
    case Some{T.Def{_, _, _, _, Some{_}, _, False{}, False{}, at, _}} Some{now}:
      U32.is_le(at, now)
    case Some{T.Def{_, _, _, _, None{}, _, False{}, False{}, _, _}} _:
      False{}
    case _ _:
      True{}

def Place.of(k: Maybe<&2, U32>) -> S.C(Maybe<&2, U32>):
  match k:
    case Some{k}:
      S.C.bind(Maybe<&2, T.Tld>, Maybe<&2, U32>, S.C.tld(k), t => S.C.pure(Maybe<&2, U32>, Some{Tld.place(t)}))
    case None{}:
      S.C.pure(Maybe<&2, U32>, None{})

# the def t has a body before the def that calls it
def Going.ready(t: Maybe<&2, T.Tld>) -> S.C(Unit):
  do S.C<Unit>:
    m : S.Em <- Em.get
    now : Maybe<&2, U32> <- Place.of(Items.def(Em.stack(m)))
    Going.need(Tld.ready(t, now), "a def whose body comes before its use")

# a def and its place in the book
type Spot is Data:
  Spot{at: U32, k: U32}

def Spot.lt(a: Spot, b: Spot) -> Bool:
  match a b:
    case Spot{x, _} Spot{y, _}:
      U32.is_lt(x, y)

# the defs ks in the order of the book
def Spots.of(ks: List<&2, U32>, ss: List<&2, Spot>) -> S.C(List<&2, Spot>):
  match ks:
    case Nil{}:
      S.C.pure(List<&2, Spot>, So.Sort.by(~Spot, ~Spot.lt, List.reverse(&2, Spot, ss)))
    case Con{+k, r}:
      do S.C<List<&2, Spot>>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        Spots.of(r, Con{Spot{Tld.place(t), k}, ss})

def Spots.names(ss: List<&2, Spot>) -> List<&2, U32>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Spot{_, k}, r}:
      Con{k, Spots.names(r)}

def U32s.add(ks: List<&2, U32>, +k: U32) -> List<&2, U32>:
  +js = ks
  Ct.If(~List<&2, U32>, C.U32s.has(js, k), u => js, u => List.append(&2, U32, js, [k]))

def U32s.adds(ks: List<&2, U32>, js: List<&2, U32>) -> List<&2, U32>:
  match ks:
    case Nil{}:
      js
    case Con{k, r}:
      U32s.adds(r, U32s.add(js, k))

def Group.ms(g: Maybe<&2, S.Group>) -> List<&2, U32>:
  match g:
    case Some{S.Group{_, ms, _}}:
      ms
    case None{}:
      Nil{}

# the members of a circle: ms, of items that go out, the inner one first; gs: the groups on it, by their first def
type Ring is Data:
  Ring{ms: List<&2, U32>, gs: List<&2, U32>, most: Nat}

def Ring.add(i: S.Item, +m: S.Em, r: Ring) -> Ring:
  match i r:
    case S.Item{_, k, False{}, _} Ring{ms, gs, n}:
      Ring{U32s.add(ms, k), gs, n}
    case S.Item{_, +k, True{}, _} Ring{ms, gs, _}:
      +js = Group.ms(Em.group(m, k))
      Ring{U32s.adds(js, ms), U32s.add(gs, k), List.length(&2, U32, js)}

def Ring.if(last: Bool, i: S.Item, +m: S.Em, rest: Unit -> Ring) -> Ring:
  match last:
    case True{}:
      Ring.add(i, m, Ring{Nil{}, Nil{}, 0n})
    case False{}:
      Ring.add(i, m, rest(Unit{}))

def Ring.of(st: List<&2, S.Item>, +key: U32, +m: S.Em) -> Ring:
  match st:
    case Nil{}:
      Ring{Nil{}, Nil{}, 0n}
    case Con{+i, r}:
      Ring.if(U32.is_eq(Item.id(i), key), i, m, u => Ring.of(r, key, m))

# whether the circle joins defs that were not one group already
def Ring.is_new(r: Ring) -> Bool:
  match r:
    case Ring{Nil{}, _, _}:
      False{}
    case Ring{Con{_, Nil{}}, _, _}:
      False{}
    case Ring{ms, Con{_, Nil{}}, most}:
      Bool.not(Nat.is_eq(List.length(&2, U32, ms), most))
    case _:
      True{}

def Ring.ms(r: Ring) -> List<&2, U32>:
  match r:
    case Ring{ms, _, _}:
      ms

def Ring.has_group(r: Ring) -> Bool:
  match r:
    case Ring{_, gs, _}:
      Bool.not(List.is_empty(&2, U32, gs))

def Groups.put(ks: List<&2, U32>, +g: S.Group, gs: Tr.Tree<Maybe<&2, S.Group>>) -> Tr.Tree<Maybe<&2, S.Group>>:
  match ks:
    case Nil{}:
      gs
    case Con{k, r}:
      Groups.put(r, g, Tr.Tree.add(~S.Group, gs, k, g))

def Em.join(m: S.Em, ks: List<&2, U32>, g: S.Group, more: Bool) -> S.Em:
  match m:
    case S.Em{out, nm, seen, todo, taken, gs, st, grew, cs, fin}:
      S.Em{out, nm, seen, todo, taken, Groups.put(ks, g, gs), st, Bool.or(grew, more), cs, fin}

def Quans.live(qs: List<&2, Bk.Quan>, x: Nat) -> Bool:
  match qs x:
    case Nil{} _:
      False{}
    case Con{_, r} 1n+x:
      Quans.live(r, x)
    case Con{Bk.Quan.Q0{}, r} 0n:
      Quans.live(r, 0n)
    case Con{_, _} 0n:
      True{}

def Quans.take(n: Nat, qs: List<&2, Bk.Quan>) -> List<&2, Bk.Quan>:
  List.take(&2, Bk.Quan, qs, n)

# the group of the circle through the item key. Then the item starts again
def Group.close(+key: U32) -> S.C(U32):
  do S.C<U32>:
    +m : S.Em <- Em.get
    +r : Ring = Ring.of(Em.stack(m), key, m)
    S.C.if(Unit, Ring.is_new(r), u => S.C.pure(Unit, Unit{}), u => S.C.out(Unit, "a recursion at other specialized arguments"))
    +old : S.St <- S.C.get
    ss : List<&2, Spot> <- Spots.of(Ring.ms(r), Nil{})
    +js : List<&2, U32> = List.reverse(&2, U32, Spots.names(ss))
    +k : U32 = Maybe.default(&2, U32, List.head(&2, U32, js), 0)
    +hs : List<&2, U32> = List.reverse(&2, U32, List.tail(&2, U32, js))
    +n : Nat <- Leads.least(hs, k, 1000000n)
    t : Maybe<&2, T.Tld> <- S.C.tld(k)
    +t : Maybe<&2, T.Tld> = t
    as : List<&2, Bk.Quan> <- C.Tele.quans(1000000n, Tld.type(t), 0)
    +qs : List<&2, Bk.Quan> = Quans.take(n, as)
    S.C.if(Unit, Quans.live(qs, Tld.x(t)), u => S.C.pure(Unit, Unit{}), u => S.C.out(Unit, "a mutual recursion that no live parameter leads"))
    S.C.set(old)
    Em.set(Em.join(m, Con{k, hs}, S.Group{k, Con{k, hs}, qs}, Ring.has_group(r)))
    S.C.throw(U32, S.Exn.group{key})
