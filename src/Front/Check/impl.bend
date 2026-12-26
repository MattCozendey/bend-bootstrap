import Base
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/wnf.bend as W
import ../Eval/key.bend as K
import ./state.bend as S
import ./compare.bend as Q

# The check
# =========
#
# term_infer, term_check, def_check, def_inst and book_valid of bend/bend2/bend.ts, rule by rule: the rules are
# written there. A check gives the term again, with the type of each node in an Ann.

def Uses() -> Data:
  T.Tab<T.Quan>

# a binder of the context
type Hyp is Data:
  Hyp{q: T.Quan, A: T.Term}

# Where a term is.
# ctx: the binders around it, by level; d: how many; l: the equation of the def, as far as its tree got; k: the
# def; qs: the quantities of its parameters; un: it is unsafe; z: how many instances are around it; tp: it is a
# template
type Place is Data:
  Place{ctx: T.Tab<Hyp>, d: U32, l: W.Fold, k: U32, qs: List<&2, T.Quan>, un: Bool, z: Nat, tp: Bool}

def Place.of(k: U32, un: Bool) -> Place:
  Place{T.Tip{}, 0, W.Fold.no{}, k, Nil{}, un, 0n, False{}}

# a place in the text of the template k
def Place.text(k: U32) -> Place:
  Place{T.Tip{}, 0, W.Fold.no{}, k, Nil{}, False{}, 0n, True{}}

def Place.d(c: Place) -> U32:
  match c:
    case Place{_, d, _, _, _, _, _, _}:
      d

def Place.k(c: Place) -> U32:
  match c:
    case Place{_, _, _, k, _, _, _, _}:
      k

def Place.un(c: Place) -> Bool:
  match c:
    case Place{_, _, _, _, _, un, _, _}:
      un

def Place.ctx(c: Place) -> T.Tab<Hyp>:
  match c:
    case Place{ctx, _, _, _, _, _, _, _}:
      ctx

def Place.hyp(c: Place, i: U32) -> Maybe<&2, Hyp>:
  match c:
    case Place{ctx, _, _, _, _, _, _, _}:
      T.Tab.get(Hyp, ctx, i)

# one binder deeper
def Place.bind(c: Place, q: T.Quan, A: T.Term) -> Place:
  match c:
    case Place{ctx, +d, l, k, qs, un, z, tp}:
      Place{T.Tab.put(Hyp, ctx, d, Hyp{q, A}), U32.add(d, 1), l, k, qs, un, z, tp}

# the same place with no binder in sight
def Place.closed(c: Place) -> Place:
  match c:
    case Place{_, d, l, k, qs, un, z, tp}:
      Place{T.Tip{}, d, l, k, qs, un, z, tp}

def Fold.arg(l: W.Fold, x: T.Term) -> W.Fold:
  match l:
    case W.Fold{t, os, 1n+n}:
      W.Fold.next(W.Fold{t, os, 1n+n}, x)
    case l:
      l

def Fold.ctr(l: W.Fold, k: U32, m: Nat) -> W.Fold:
  match l:
    case W.Fold{t, os, 1n+n}:
      W.Fold.open(W.Fold{t, os, 1n+n}, k, m)
    case l:
      l

# past the parameter x
def Place.arg(c: Place, x: T.Term) -> Place:
  match c:
    case Place{ctx, d, l, k, qs, un, z, tp}:
      Place{ctx, d, Fold.arg(l, x), k, qs, un, z, tp}

# in the arm of the constructor j with m fields
def Place.ctr(c: Place, j: U32, m: Nat) -> Place:
  match c:
    case Place{ctx, d, l, k, qs, un, z, tp}:
      Place{ctx, d, Fold.ctr(l, j, m), k, qs, un, z, tp}

# Uses
# ----

def Uses.one(i: U32, q: T.Quan) -> Uses:
  T.Tab.put(T.Quan, T.Tip{}, i, q)

def Used.merge(a: Maybe<&2, T.Quan>, b: Maybe<&2, T.Quan>, add: Bool) -> Maybe<&2, T.Quan>:
  match a b add:
    case None{} b _:
      b
    case a None{} _:
      a
    case Some{p} Some{q} True{}:
      Some{T.Quan.add(p, q)}
    case Some{p} Some{q} False{}:
      Some{T.Quan.join(p, q)}

# add: both happen; else one of them does
def Uses.merge(a: Uses, b: Uses, +add: Bool) -> Uses:
  match a b:
    case T.Tip{} b:
      b
    case a T.Tip{}:
      a
    case T.Bin{x, l, r} T.Bin{y, m, s}:
      T.Bin{Used.merge(x, y, add), Uses.merge(l, m, add), Uses.merge(r, s, add)}

def Uses.add(a: Uses, b: Uses) -> Uses:
  Uses.merge(a, b, True{})

def Uses.join(a: Uses, b: Uses) -> Uses:
  Uses.merge(a, b, False{})

def Uses.closed(m: Maybe<&2, T.Quan>, +q: T.Quan, us: Uses, i: U32, k: U32) -> S.C(Uses):
  match m:
    case None{}:
      S.C.pure(Uses, us)
    case Some{u}:
      S.C.if(Uses, T.Quan.is_eq(T.Quan.join(u, q), q),
        u => S.C.pure(Uses, T.Tab.put(T.Quan, us, i, T.Q0{})),
        u => S.C.bad(Uses, k, "a variable that is used as often as its binder says"))

# us without the variable i, whose binder is of q
def Uses.close(+us: Uses, +i: U32, q: T.Quan, k: U32) -> S.C(Uses):
  Uses.closed(T.Tab.get(T.Quan, us, i), q, us, i, k)

# Results
# -------

# tm: the term with its types; ty: its type; us: what it uses; x: how many arguments an instance took already
type Res is Data:
  Res{tm: T.Term, ty: T.Term, us: Uses, x: Nat}

def Res.tm(r: Res) -> T.Term:
  match r:
    case Res{tm, _, _, _}:
      tm

def Res.ty(r: Res) -> T.Term:
  match r:
    case Res{_, ty, _, _}:
      ty

def Res.us(r: Res) -> Uses:
  match r:
    case Res{_, _, us, _}:
      us

def Res.x(r: Res) -> Nat:
  match r:
    case Res{_, _, _, x}:
      x

# tm of the type ty
def Res.of(tm: T.Term, +ty: T.Term, us: Uses) -> S.C(Res):
  do S.C<Res>:
    X : T.Term <- S.C.share(ty)
    return Res{T.Ann{tm, X}, ty, us, 0n}

def Univ() -> T.Term:
  T.Typ{T.Qan{T.Q1{}}}

# Descent
# -------

type Ord is Data:
  Ord.eq{}
  Ord.lt{}
  Ord.gt{}

type Dj is Data:
  # the argument a, of the column p
  Dj.one{a: T.Term, p: T.Term}
  Dj.view{a: T.Term, p: T.Term}
  # the fields xs, of the fields ys. o: that of the ones before; i: how many
  Dj.fields{a: T.Term, ps: T.Term, xs: T.Term, ys: T.Term, o: Ord, i: Nat}
  Dj.field{r: Ord, a: T.Term, ps: T.Term, xs: T.Term, ys: T.Term, o: Ord, i: Nat}
  # whether a is a part of one of the fields ys, but not of the one at skip
  Dj.under{a: T.Term, ys: T.Term, skip: Maybe<&2, Nat>}
  Dj.below{r: Ord, a: T.Term, ys: T.Term, skip: Maybe<&2, Nat>}

def Nat.before(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case Some{1n+n}:
      Some{n}
    case _:
      None{}

def Dj.ctr(same: Bool, +a: T.Term, xs: T.Term, +ys: T.Term) -> Dj:
  match same:
    case True{}:
      Dj.fields{a, ys, xs, ys, Ord.eq{}, 0n}
    case False{}:
      Dj.under{a, ys, None{}}

# term_descend: how the argument compares with the column of the def
def Desc.go(n: Nat, j: Dj, +h: H.Heap) -> Ord:
  match n j:
    case 0n _:
      Ord.gt{}
    case 1n+p Dj.one{a, x}:
      Desc.go(p, Dj.view{H.Term.strip(h, a), H.Term.strip(h, x)}, h)
    case 1n+_ Dj.view{T.Var{i}, T.Var{j}}:
      Bool.pick(Ord, U32.is_eq(i, j), Ord.eq{}, Ord.gt{})
    case 1n+p Dj.view{T.Ctr{+j, +xs}, T.Ctr{+k, +ys}}:
      Desc.go(p, Dj.ctr(Bool.and(U32.is_eq(j, k), Nat.is_eq(T.Term.len(xs), T.Term.len(ys))), T.Ctr{j, xs}, xs, ys), h)
    case 1n+p Dj.view{T.Num{v}, T.Ctr{k, ys}}:
      Desc.go(p, Dj.view{L.Lit.step(T.Num{v}), T.Ctr{k, ys}}, h)
    case 1n+p Dj.view{T.Wrd{j, v}, T.Ctr{k, ys}}:
      Desc.go(p, Dj.view{L.Lit.step(T.Wrd{j, v}), T.Ctr{k, ys}}, h)
    case 1n+p Dj.view{T.Str{cs}, T.Ctr{k, ys}}:
      Desc.go(p, Dj.view{L.Lit.step(T.Str{cs}), T.Ctr{k, ys}}, h)
    case 1n+p Dj.view{a, T.Ctr{_, ys}}:
      Desc.go(p, Dj.under{a, ys, None{}}, h)
    case 1n+_ Dj.view{_, _}:
      Ord.gt{}
    case 1n++p Dj.fields{a, ps, T.Arg{+x, xs}, T.Arg{+y, ys}, o, i}:
      Desc.go(p, Dj.field{Desc.go(p, Dj.one{x, y}, h), a, ps, xs, ys, o, i}, h)
    case 1n+_ Dj.fields{_, _, _, _, o, _}:
      o
    case 1n+p Dj.field{Ord.eq{}, a, ps, xs, ys, o, i}:
      Desc.go(p, Dj.fields{a, ps, xs, ys, o, 1n+i}, h)
    case 1n+p Dj.field{Ord.lt{}, a, ps, xs, ys, _, i}:
      Desc.go(p, Dj.fields{a, ps, xs, ys, Ord.lt{}, 1n+i}, h)
    case 1n+p Dj.field{Ord.gt{}, a, ps, _, _, _, i}:
      Desc.go(p, Dj.under{a, ps, Some{i}}, h)
    case 1n+p Dj.under{a, T.Arg{_, ys}, Some{0n}}:
      Desc.go(p, Dj.under{a, ys, None{}}, h)
    case 1n++p Dj.under{+a, T.Arg{+y, ys}, m}:
      Desc.go(p, Dj.below{Desc.go(p, Dj.one{a, y}, h), a, ys, Nat.before(m)}, h)
    case 1n+_ Dj.under{_, _, _}:
      Ord.gt{}
    case 1n+p Dj.below{Ord.gt{}, a, ys, m}:
      Desc.go(p, Dj.under{a, ys, m}, h)
    case 1n+_ Dj.below{_, _, _, _}:
      Ord.lt{}

def Ord.column(q: T.Quan, a: T.Term, p: T.Term, h: H.Heap) -> Ord:
  match q:
    case T.Q0{}:
      Ord.eq{}
    case _:
      Desc.go(H.Fuel, Dj.one{a, p}, h)

def Call.next(o: Ord, rest: Unit -> Bool) -> Bool:
  match o:
    case Ord.eq{}:
      rest(Unit{})
    case Ord.lt{}:
      True{}
    case Ord.gt{}:
      False{}

# whether the arguments xs shrink below the columns cs: the first one that is not the same is smaller
def Call.shrinks(cs: T.Term, xs: T.Term, qs: List<&2, T.Quan>, +h: H.Heap) -> Bool:
  match cs xs qs:
    case T.Arg{c, cs} T.Arg{x, xs} Con{q, qs}:
      Call.next(Ord.column(q, x, c, h), u => Call.shrinks(cs, xs, qs, h))
    case _ _ _:
      False{}

# the columns of a call; none while a constructor misses fields
def Fold.cols(l: W.Fold) -> T.Term:
  match l:
    case W.Fold{t, Nil{}, _}:
      T.Spine.args(T.Term.spine(t, T.End{}))
    case _:
      T.End{}

def Place.shrinks(c: Place, xs: T.Term, h: H.Heap) -> Bool:
  match c:
    case Place{_, _, l, _, qs, _, _, _}:
      Call.shrinks(Fold.cols(l), xs, qs, h)

# Datatypes
# ---------

# a datatype at a type: how many parameters it has, its type, and the constructors that are left
type Data_ is Data:
  Fam{n: Nat, T: T.Term, cs: List<&2, T.Con>}

def Cons.keep(gone: Bool, c: T.Con, r: List<&2, T.Con>) -> List<&2, T.Con>:
  match gone:
    case True{}:
      r
    case False{}:
      Con{c, r}

def Cons.left(cs: List<&2, T.Con>, +r: List<&2, U32>) -> List<&2, T.Con>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{T.Cst{+k, n, X}, cs}:
      Cons.keep(Q.U32s.has(r, k), T.Cst{k, n, X}, Cons.left(cs, r))

def Fam.of(t: Maybe<&2, T.Tld>, r: List<&2, U32>, k: U32) -> S.C(Data_):
  match t:
    case Some{T.Dat{n, _, X, cs, _, _}}:
      S.C.pure(Data_, Fam{n, X, Cons.left(cs, r)})
    case _:
      S.C.bad(Data_, k, "a declared datatype")

def C.fam(j: U32, r: List<&2, U32>, k: U32) -> S.C(Data_):
  S.C.bind(Maybe<&2, T.Tld>, Data_, S.C.tld(j), t => Fam.of(t, r, k))

def Fam.cs(f: Data_) -> List<&2, T.Con>:
  match f:
    case Fam{_, _, cs}:
      cs

def Fam.n(f: Data_) -> Nat:
  match f:
    case Fam{n, _, _}:
      n

def Fam.type(f: Data_) -> T.Term:
  match f:
    case Fam{_, X, _}:
      X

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

def Con.need(m: Maybe<&2, T.Con>, k: U32) -> S.C(T.Con):
  match m:
    case Some{c}:
      S.C.pure(T.Con, c)
    case None{}:
      S.C.bad(T.Con, k, "a constructor of the datatype, not matched before")

# a datatype that a type is, with its arguments and without the constructors r
type Inst_ is Data:
  At{k: U32, xs: T.Term, r: List<&2, U32>}

def Adt.need(t: T.Term, k: U32) -> S.C(Inst_):
  match t:
    case T.Adt{j, xs, r}:
      S.C.pure(Inst_, At{j, xs, r})
    case _:
      S.C.bad(Inst_, k, "a datatype")

def At.k(a: Inst_) -> U32:
  match a:
    case At{k, _, _}:
      k

def At.xs(a: Inst_) -> T.Term:
  match a:
    case At{_, xs, _}:
      xs

def At.r(a: Inst_) -> List<&2, U32>:
  match a:
    case At{_, _, r}:
      r

# whether t is a datatype with no constructor left
def Adt.empty(t: T.Term, k: U32) -> S.C(Bool):
  match t:
    case T.Adt{j, _, r}:
      S.C.bind(Data_, Bool, C.fam(j, r, k), f => S.C.pure(Bool, List.is_empty(&2, T.Con, Fam.cs(f))))
    case _:
      S.C.pure(Bool, False{})

def Hyp.empty(m: Maybe<&2, Hyp>, k: U32) -> S.C(Bool):
  match m:
    case Some{Hyp{T.Q1{}, A}}:
      S.C.bind(T.Term, Bool, S.C.wnf(A), t => Adt.empty(t, k))
    case Some{Hyp{T.Q2{}, A}}:
      S.C.bind(T.Term, Bool, S.C.wnf(A), t => Adt.empty(t, k))
    case _:
      S.C.pure(Bool, False{})

# whether a live binder is of an empty type: then nothing gets here
def Ctx.empty(ctx: T.Tab<Hyp>, +k: U32) -> S.C(Bool):
  match ctx:
    case T.Tip{}:
      S.C.pure(Bool, False{})
    case T.Bin{m, l, r}:
      S.C.or(Hyp.empty(m, k), u => S.C.or(Ctx.empty(l, k), u => Ctx.empty(r, k)))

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
def Quan.field(q: T.Quan, +s: T.Quan) -> T.Quan:
  match q:
    case T.Q0{}:
      T.Q0{}
    case T.Q1{}:
      s
    case T.Q2{}:
      T.Quan.add(s, s)

# the function type from the fields A of the constructor k to its goal, which the variable B.f gives. xs: the
# fields so far, the last one first; s: the quantity of what is matched, if the fields take it
def Goal.fields(A: T.Term, +k: U32, +s: Maybe<&2, T.Quan>, xs: T.Term) -> T.Term:
  match A:
    case T.All{+q, +i, A, _, B}:
      T.All{Maybe.default(&2, T.Quan, Maybe.map(&2, T.Quan, T.Quan, s => Quan.field(q, s), s), q), i, A, T.Nul{},
        Goal.fields(B, k, s, T.Arg{T.Var{i}, xs})}
    case _:
      T.Ap{T.Var{S.B.f}, T.Ctr{k, T.Term.rev(xs, T.End{})}}

def Goal.opened(o: Opened, k: U32, s: Maybe<&2, T.Quan>, f: T.Term) -> T.Term:
  match o:
    case Opened{e, A}:
      T.Sus{T.Bnd{S.B.f, f, e}, Goal.fields(A, k, s, T.End{})}

# the type of the arm of the constructor c: from its fields, at the parameters ps, to the result of f at it
def Goal.arm(c: T.Con, ps: T.Term, s: Maybe<&2, T.Quan>, f: S.Fun) -> T.Term:
  match c:
    case T.Cst{k, _, A}:
      Goal.opened(Con.open(ps, A, T.Nul{}), k, s, S.Fun.lam(f))

# f, from the datatype a without one more constructor
def Goal.rest(f: S.Fun, a: Inst_, k: U32) -> T.Term:
  match f a:
    case S.Fun{q, i, _, e, B} At{j, xs, r}:
      T.All{q, i, T.Adt{j, xs, List.append(&2, U32, r, [k])}, e, B}

# Names of what the check makes
# -----------------------------

# the opaque def for the ~ parameter p of k. No name of a source has a ":" there
def Hole.name(k: U32, p: U32) -> S.C(U32):
  do S.C<U32>:
    a : X.Bytes <- S.C.text(k)
    b : X.Bytes <- S.C.text(p)
    S.C.name(X.Bytes.cat(a, X.Bytes.cat(X.Bytes.of("~:"), b)))

def Inst.name(k: U32, n: U32) -> S.C(U32):
  do S.C<U32>:
    a : X.Bytes <- S.C.text(k)
    S.C.name(X.Bytes.cat(a, X.Bytes.cat(X.Bytes.of("~"), X.Bytes.num(n))))

def Insts.find(m: S.Insts, k: X.Bytes) -> Maybe<&2, U32>:
  match m:
    case S.Insts{ids, _, _, _}:
      Nm.Trie.get(U32, k, ids)

def Insts.list(m: S.Insts, k: U32) -> List<&2, U32>:
  match m:
    case S.Insts{_, _, of, _}:
      Maybe.default(&2, List<&2, U32>, T.Tab.get(List<&2, U32>, of, k), Nil{})

def Insts.put(m: S.Insts, key: X.Bytes, +o: U32, +k: U32, xs: T.Term, old: List<&2, U32>) -> S.Insts:
  match m:
    case S.Insts{ids, by, of, all}:
      S.Insts{Nm.Trie.set(U32, key, Some{o}, ids), T.Tab.put(S.Inst, by, o, S.Inst{k, xs}), T.Tab.put(List<&2, U32>, of, k, Con{o, old}), Con{o, all}}

def C.insts() -> S.C(S.Insts):
  +s => S.Got{s, S.St.insts(s)}

def C.set_insts(m: S.Insts) -> S.C(Unit):
  s => S.Got{S.St.with_insts(s, m), Unit{}}

# Defs
# ----

# what a rule asks of a def
type Head_ is Data:
  # the quantities of its type come from the type. x: its ~ parameters; v: the body that shows; b: Base's; f: foreign
  Head_{n: Nat, x: Nat, T: T.Term, v: Maybe<&2, T.Term>, u: Bool, b: Bool, f: Bool, fam: Bool}

def Head_.of(t: Maybe<&2, T.Tld>, v: Maybe<&2, T.Term>, k: U32) -> S.C(Head_):
  match t:
    case Some{T.Def{n, x, _, X, _, u, f, b, _, _}}:
      S.C.pure(Head_, Head_{n, x, X, v, u, b, f, False{}})
    case Some{T.Dat{n, _, X, _, b, _}}:
      S.C.pure(Head_, Head_{n, 0n, X, None{}, False{}, b, False{}, True{}})
    case None{}:
      S.C.bad(Head_, k, "a defined name (or an operator with its type: (a + b : T))")

def Tld.body(s: S.St, t: Maybe<&2, T.Tld>) -> Maybe<&2, T.Term>:
  match t:
    case Some{t}:
      W.View.body(S.St.view(s, False{}), t)
    case None{}:
      None{}

def C.def(j: U32, k: U32) -> S.C(Head_):
  do S.C<Head_>:
    +t : Maybe<&2, T.Tld> <- S.C.tld(j)
    s : S.St <- S.C.get
    Head_.of(t, Tld.body(s, t), k)

# whether a live term may name this def: it has a body here, or it needs none. gen: it becomes an instance; un:
# the def that names it is unsafe
def Head_.ready(t: Head_, gen: Bool, un: Bool) -> Bool:
  match t:
    case Head_{_, _, _, v, _, b, f, fam}:
      Bool.or(Maybe.is_some(&2, T.Term, v), Bool.or(f, Bool.or(fam, Bool.and(Bool.or(b, un), Bool.not(gen)))))

def Head_.is_gen(t: Head_, tp: Bool) -> Bool:
  match t:
    case Head_{_, x, _, _, _, _, _, _}:
      Bool.and(Bool.not(tp), Bool.not(Nat.is_eq(x, 0n)))

def Head_.x(t: Head_) -> Nat:
  match t:
    case Head_{_, x, _, _, _, _, _, _}:
      x

def Head_.type(t: Head_) -> T.Term:
  match t:
    case Head_{_, _, X, _, _, _, _, _}:
      X

# a datatype with parameters is no term
def Head_.is_family(t: Head_) -> Bool:
  match t:
    case Head_{1n+_, _, _, _, _, _, _, True{}}:
      True{}
    case _:
      False{}

def Place.tp(c: Place) -> Bool:
  match c:
    case Place{_, _, _, _, _, _, _, tp}:
      tp

def Place.z(c: Place) -> Nat:
  match c:
    case Place{_, _, _, _, _, _, z, _}:
      z

# the def k as the check starts it: t is its equation so far, and n parameters are to come
def Place.def(k: U32, t: T.Term, n: Nat, qs: List<&2, T.Quan>, un: Bool, z: Nat, tp: Bool) -> Place:
  Place{T.Tip{}, 0, W.Fold{t, Nil{}, n}, k, qs, un, z, tp}

def Tele.quans.if(m: Maybe<&2, S.Fun>, f: S.Fun -> S.C(List<&2, T.Quan>)) -> S.C(List<&2, T.Quan>):
  match m:
    case Some{g}:
      f(g)
    case None{}:
      S.C.pure(List<&2, T.Quan>, Nil{})

# the quantities of the parameters of the type A
def Tele.quans(n: Nat, A: T.Term, +d: U32) -> S.C(List<&2, T.Quan>):
  match n:
    case 0n:
      S.C.pure(List<&2, T.Quan>, Nil{})
    case 1n+p:
      S.C.bind(Maybe<&2, S.Fun>, List<&2, T.Quan>, S.C.fun(A), m => Tele.quans.if(m, f => do S.C<List<&2, T.Quan>>:
        +g : S.Fun = f
        qs : List<&2, T.Quan> <- Tele.quans(p, S.Fun.at(g, T.Var{d}), U32.add(d, 1))
        return Con{S.Fun.quan(g), qs}))

# What is checked
# ---------------

type Job is Data:
  # the type of t, which q says runs. sp: the arguments that it stands before
  Job.infer{t: T.Term, q: T.Quan, sp: T.Term}
  Job.infer_at{t: T.Term, q: T.Quan, sp: T.Term}
  # t against the type A
  Job.check{t: T.Term, q: T.Quan, A: T.Term}
  Job.check_at{t: T.Term, q: T.Quan, A: T.Term}
  # the type A of a binder of q
  Job.kind{A: T.Term, q: T.Quan}
  # the terms xs along the telescope A
  Job.tele{xs: T.Term, A: T.Term, q: T.Quan}
  # the lets bs, then the body f against A, at the place b with the binders so far. ds: the lets that are done,
  # the last one first; us: their uses; e: the environment of f
  Job.lets{bs: T.Term, ds: T.Term, us: Uses, e: T.Term, b: Place, f: T.Term, q: T.Quan, A: T.Term}
  # a match at the function type f, on the datatype a
  Job.match{t: T.Term, q: T.Quan, f: S.Fun, a: Inst_, cs: List<&2, T.Con>}
  # a tree of matches, or a literal, against A
  Job.tree{t: T.Term, q: T.Quan, A: T.Term}
  Job.lit{t: T.Term, q: T.Quan, A: T.Term}
  # the instance of the template j at the arguments sp
  Job.inst{j: U32, h: Head_, sp: T.Term}
  Job.mint{j: U32, h: Head_, xs: T.Term, A: T.Term, key: X.Bytes, old: Maybe<&2, U32>}
  # the body v of the def k against its type A. ks: the names of its ~ parameters
  Job.def{k: U32, n: Nat, ks: List<&2, U32>, A: T.Term, v: T.Term, un: Bool, z: Nat}
  Job.holes{t: T.Term, ks: List<&2, U32>, A: T.Term, v: T.Term, n: Nat, qs: List<&2, T.Quan>, k: U32, un: Bool, z: Nat, tp: Bool}

def Quan.of(un: Bool, q: T.Quan) -> T.Quan:
  match un q:
    case True{} T.Q2{}:
      T.Q1{}
    case _ q:
      q

# the variable that a term is, or the term with its first node in sight. The one of a let stays a variable
def Term.source(t: T.Term, +h: H.Heap) -> T.Term:
  match t:
    case T.Lvr{i, _}:
      T.Var{i}
    case T.Adr{a}:
      H.Term.view(h, T.Adr{a})
    case t:
      t

def C.source(t: T.Term) -> S.C(T.Term):
  do S.C<T.Term>:
    h : H.Heap <- S.C.heap
    u : T.Term <- S.C.seen(t)
    return Term.source(u, h)

def Fun.need(m: Maybe<&2, S.Fun>, k: U32) -> S.C(S.Fun):
  match m:
    case Some{f}:
      S.C.pure(S.Fun, f)
    case None{}:
      S.C.bad(S.Fun, k, "a function type")

# the function type that A is
def C.fun(A: T.Term, k: U32) -> S.C(S.Fun):
  S.C.bind(Maybe<&2, S.Fun>, S.Fun, S.C.fun(A), m => Fun.need(m, k))

def C.at(A: T.Term, k: U32) -> S.C(Inst_):
  S.C.bind(T.Term, Inst_, S.C.wnf(A), t => Adt.need(t, k))

def Hyp.type(m: Maybe<&2, Hyp>, k: U32) -> S.C(T.Term):
  match m:
    case Some{Hyp{_, A}}:
      S.C.pure(T.Term, A)
    case None{}:
      S.C.bad(T.Term, k, "a bound variable (a ~ argument is closed)")

def Lit.name(t: T.Term) -> U32:
  match t:
    case T.Num{_}:
      X.K.Nat
    case T.Wrd{k, _}:
      k
    case _:
      X.K.String

# whether the type A, with the declaration t, is Base's type of the literal
def Lit.fits(l: T.Term, A: T.Term, t: Maybe<&2, T.Tld>) -> Bool:
  match A t:
    case T.Adt{k, _, Nil{}} Some{T.Dat{_, _, _, _, b, _}}:
      Bool.and(b, U32.is_eq(k, Lit.name(l)))
    case _ _:
      False{}

def Term.is_mat(t: T.Term) -> Bool:
  match t:
    case T.Mat{_, _, _}:
      True{}
    case _:
      False{}

# an equation, with its sides and their type
type Equ is Data:
  Equ{a: T.Term, b: T.Term, X: T.Term}

def Equ.need(t: T.Term, k: U32) -> S.C(Equ):
  match t:
    case T.Eql{a, b, X}:
      S.C.pure(Equ, Equ{a, b, X})
    case _:
      S.C.bad(Equ, k, "an equation {a == b : T}")

def C.equ(A: T.Term, k: U32) -> S.C(Equ):
  S.C.bind(T.Term, Equ, S.C.wnf(A), t => Equ.need(t, k))

def Equ.a(e: Equ) -> T.Term:
  match e:
    case Equ{a, _, _}:
      a

def Equ.b(e: Equ) -> T.Term:
  match e:
    case Equ{_, b, _}:
      b

# the type of the motive of a rewrite: from a value x and an equation of a and x to a type
def Equ.motive(e: Equ) -> T.Term:
  match e:
    case Equ{a, _, +X}:
      T.All{T.Q1{}, S.B.x, X, T.Bnd{S.B.f, a, T.Bnd{S.B.t, X, T.Nul{}}},
        T.All{T.Q1{}, S.B.y, T.Eql{T.Var{S.B.f}, T.Var{S.B.x}, T.Var{S.B.t}}, T.Nul{}, Univ}}

# the uses us after the lets ds, whose last one has the level d
def Lets.close(ds: T.Term, +d: U32, us: Uses, +k: U32) -> S.C(Uses):
  match ds:
    case T.Bind{q, _, _, r}:
      do S.C<Uses>:
        vs : Uses <- Uses.close(us, d, q, k)
        Lets.close(r, U32.sub(d, 1), vs, k)
    case _:
      S.C.pure(Uses, us)

def Binds.rev(ds: T.Term, acc: T.Term) -> T.Term:
  match ds:
    case T.Bind{q, i, v, r}:
      Binds.rev(r, T.Bind{q, i, v, acc})
    case _:
      acc

# f applied to the terms xs, which are computed
def Terms.apply(xs: T.Term, f: T.Term) -> S.C(T.Term):
  match xs:
    case T.Arg{x, r}:
      S.C.bind(T.Term, T.Term, S.C.apply(f, x), g => Terms.apply(r, g))
    case _:
      S.C.pure(T.Term, f)

def Found.ref(t: T.Term) -> U32:
  match t:
    case T.Ref{k}:
      k
    case _:
      X.K.none

# the def of an instance of h, with the type A and the body v
def Head_.inst(h: Head_, A: T.Term, v: Maybe<&2, T.Term>) -> T.Tld:
  match h:
    case Head_{n, x, _, _, u, _, _, _}:
      T.Def{Nat.sub(n, x), 0n, Nil{}, A, v, u, False{}, False{}, 0, None{}}

def Head_.n(h: Head_) -> Nat:
  match h:
    case Head_{n, _, _, _, _, _, _, _}:
      n

def Head_.v(h: Head_) -> Maybe<&2, T.Term>:
  match h:
    case Head_{_, _, _, v, _, _, _, _}:
      v

def Head_.un(h: Head_) -> Bool:
  match h:
    case Head_{_, _, _, _, u, _, _, _}:
      u

# the first n variables as a name that nothing has: a ~ argument that was checked has them only in arms that
# nothing reaches
def Env.dead(n: Nat, e: T.Term) -> T.Term:
  match n:
    case 0n:
      e
    case 1n++p:
      Env.dead(p, T.Bnd{U32.from_nat(p), T.Ref{X.K.none}, e})

def Check.go(n: Nat, j: Job, +c: Place) -> S.C(Res):
  match n j:
    case 0n _:
      S.C.bad(Res, Place.k(c), "a smaller term")
    case 1n+p Job.infer{t, q, sp}:
      S.C.bind(T.Term, Res, C.source(t), u => Check.go(p, Job.infer_at{u, q, sp}, c))
    case 1n+p Job.check{t, q, A}:
      S.C.bind(T.Term, Res, C.source(t), u => Check.go(p, Job.check_at{u, q, A}, c))
    case 1n+p Job.kind{A, q}:
      Check.go(p, Job.check{A, T.Q0{}, T.Typ{T.Qan{Quan.of(Place.un(c), q)}}}, c)
    case 1n+_ Job.tele{T.End{}, A, _}:
      S.C.pure(Res, Res{T.End{}, A, T.Tip{}, 0n})
    case 1n++p Job.tele{T.Arg{+x, xs}, A, +q}:
      do S.C<Res>:
        +f : S.Fun <- C.fun(A, Place.k(c))
        +r : Res <- Check.go(p, Job.check{x, T.Quan.dem(S.Fun.quan(f), q), S.Fun.dom(f)}, c)
        +s : Res <- Check.go(p, Job.tele{xs, S.Fun.at(f, x), q}, c)
        return Res{T.Arg{Res.tm(r), Res.tm(s)}, Res.ty(s), Uses.add(Res.us(r), Res.us(s)), 0n}
    case 1n+_ Job.tele{_, _, _}:
      S.C.bad(Res, Place.k(c), "a list of terms")

    # What has a type of its own
    # --------------------------
    case 1n+_ Job.infer_at{T.Var{+i}, q, _}:
      do S.C<Res>:
        A : T.Term <- Hyp.type(Place.hyp(c, i), Place.k(c))
        Res.of(T.Var{i}, A, Uses.one(i, q))
    case 1n+p Job.infer_at{T.Ref{+j}, q, +sp}:
      do S.C<Res>:
        +h : Head_ <- C.def(j, Place.k(c))
        +live : Bool = Bool.not(T.Quan.is_none(q))
        +gen : Bool = Bool.and(live, Head_.is_gen(h, Place.tp(c)))
        +self : Bool = U32.is_eq(j, Place.k(c))
        S.C.need(Bool.or(Bool.not(live), Bool.or(self, Head_.ready(h, gen, Place.un(c)))), Place.k(c), "a def whose body comes before its use")
        S.C.if(Res, gen, u => Check.go(p, Job.inst{j, h, sp}, c), u => do S.C<Res>:
          m : H.Heap <- S.C.heap
          S.C.need(Bool.or(Bool.not(Bool.and(live, self)), Bool.or(Place.un(c), Place.shrinks(c, sp, m))), Place.k(c), "a call smaller than the def's own")
          S.C.need(Bool.not(Head_.is_family(h)), Place.k(c), "a datatype with its arguments: D<..>")
          Res.of(T.Ref{j}, Head_.type(h), T.Tip{}))
    case 1n+p Job.infer_at{T.Typ{g}, _, _}:
      do S.C<Res>:
        r : Res <- Check.go(p, Job.check{g, T.Q0{}, T.Qnt{}}, c)
        Res.of(T.Typ{Res.tm(r)}, Univ, T.Tip{})
    case 1n+_ Job.infer_at{T.Qnt{}, _, _}:
      Res.of(T.Qnt{}, Univ, T.Tip{})
    case 1n+_ Job.infer_at{T.Qan{q}, _, _}:
      Res.of(T.Qan{q}, T.Qnt{}, T.Tip{})
    case 1n++p Job.infer_at{T.Min{a, b}, +q, _}:
      do S.C<Res>:
        +r : Res <- Check.go(p, Job.check{a, q, T.Qnt{}}, c)
        +s : Res <- Check.go(p, Job.check{b, q, T.Qnt{}}, c)
        Res.of(T.Min{Res.tm(r), Res.tm(s)}, T.Qnt{}, Uses.add(Res.us(r), Res.us(s)))
    case 1n++p Job.infer_at{T.All{+q, i, +A, e, B}, _, _}:
      do S.C<Res>:
        r : Res <- Check.go(p, Job.kind{A, q}, c)
        +d : U32 = Place.d(c)
        s : Res <- Check.go(p, Job.check{T.Term.at(i, T.Var{d}, e, B), T.Q0{}, Univ}, Place.bind(c, q, A))
        Res.of(T.All{q, d, Res.tm(r), T.Nul{}, Res.tm(s)}, Univ, T.Tip{})
    case 1n++p Job.infer_at{T.Ap{f, +x}, +q, sp}:
      do S.C<Res>:
        +r : Res <- Check.go(p, Job.infer{f, q, T.Arg{x, sp}}, c)
        S.C.if(Res, Nat.is_eq(Res.x(r), 0n), u => do S.C<Res>:
          +g : S.Fun <- C.fun(Res.ty(r), Place.k(c))
          +s : Res <- Check.go(p, Job.check{x, T.Quan.dem(S.Fun.quan(g), q), S.Fun.dom(g)}, c)
          Res.of(T.Ap{Res.tm(r), Res.tm(s)}, S.Fun.at(g, x), Uses.add(Res.us(r), Res.us(s))),
          u => S.C.pure(Res, Res{Res.tm(r), Res.ty(r), Res.us(r), Nat.sub(Res.x(r), 1n)}))
    case 1n+p Job.infer_at{T.Adt{+k, +xs, +r}, q, _}:
      do S.C<Res>:
        +f : Data_ <- C.fam(k, r, Place.k(c))
        S.C.need(Nat.is_eq(T.Term.len(xs), Fam.n(f)), Place.k(c), "a datatype with each of its parameters")
        +s : Res <- Check.go(p, Job.tele{xs, Fam.type(f), q}, c)
        Res.of(T.Adt{k, Res.tm(s), r}, Res.ty(s), Res.us(s))
    case 1n++p Job.infer_at{T.Eql{a, b, +X}, _, _}:
      do S.C<Res>:
        t : Res <- Check.go(p, Job.check{X, T.Q0{}, Univ}, c)
        r : Res <- Check.go(p, Job.check{a, T.Q0{}, X}, c)
        s : Res <- Check.go(p, Job.check{b, T.Q0{}, X}, c)
        Res.of(T.Eql{Res.tm(r), Res.tm(s), Res.tm(t)}, T.Typ{T.Qan{T.Q2{}}}, T.Tip{})
    case 1n++p Job.infer_at{T.Ann{x, +X}, q, _}:
      do S.C<Res>:
        t : Res <- Check.go(p, Job.check{X, T.Q0{}, Univ}, c)
        +r : Res <- Check.go(p, Job.check{x, q, X}, c)
        return Res{Res.tm(r), X, Res.us(r), 0n}
    case 1n+_ Job.infer_at{_, _, _}:
      S.C.bad(Res, Place.k(c), "a term with its type written (it cannot be found)")

    # What takes the type that is asked
    # ---------------------------------
    case 1n++p Job.check_at{T.Lam{m, i, e, f}, q, +A}:
      do S.C<Res>:
        +g : S.Fun <- C.fun(A, Place.k(c))
        +more : Bool = Bool.and(T.Quan.is_many(m), T.Quan.is_eq(S.Fun.quan(g), T.Q1{}))
        +r : T.Quan = Bool.pick(T.Quan, more, T.Q2{}, S.Fun.quan(g))
        S.C.if(Unit, more, u => S.C.bind(Res, Unit, Check.go(p, Job.kind{S.Fun.dom(g), T.Q2{}}, c), k => S.C.pure(Unit, Unit{})), u => S.C.pure(Unit, Unit{}))
        +d : U32 = Place.d(c)
        +s : Res <- Check.go(p, Job.check{T.Term.at(i, T.Var{d}, e, f), q, S.Fun.at(g, T.Var{d})}, Place.bind(Place.arg(c, T.Var{d}), r, S.Fun.dom(g)))
        us : Uses <- Uses.close(Res.us(s), d, r, Place.k(c))
        Res.of(T.Lam{T.Q1{}, d, T.Nul{}, Res.tm(s)}, A, us)
    case 1n+p Job.check_at{T.Let{bs, e, f}, q, A}:
      Check.go(p, Job.lets{bs, T.End{}, T.Tip{}, e, c, f, q, A}, c)
    case 1n++p Job.lets{T.Bind{+r, i, +v, bs}, ds, us, e, +b, f, +q, A}:
      do S.C<Res>:
        +s : Res <- Check.go(p, Job.infer{v, T.Quan.dem(r, q), T.End{}}, c)
        S.C.if(Unit, T.Quan.is_many(Quan.of(Place.un(c), r)), u => S.C.bind(Res, Unit, Check.go(p, Job.kind{Res.ty(s), r}, c), k => S.C.pure(Unit, Unit{})), u => S.C.pure(Unit, Unit{}))
        +d : U32 = Place.d(b)
        Check.go(p, Job.lets{bs, T.Bind{r, d, Res.tm(s), ds}, Uses.add(us, Res.us(s)), T.Env.bind(i, T.Lvr{d, v}, e), Place.bind(b, r, Res.ty(s)), f, q, A}, c)
    case 1n+p Job.lets{_, +ds, us, e, +b, f, q, +A}:
      do S.C<Res>:
        +s : Res <- Check.go(p, Job.check{T.Term.with(e, f), q, A}, b)
        vs : Uses <- Lets.close(ds, U32.sub(Place.d(b), 1), Res.us(s), Place.k(c))
        Res.of(T.Let{Binds.rev(ds, T.End{}), T.Nul{}, Res.tm(s)}, A, Uses.add(us, vs))
    case 1n+p Job.check_at{T.Ctr{+k, +xs}, q, +A}:
      do S.C<Res>:
        +a : Inst_ <- C.at(A, Place.k(c))
        f : Data_ <- C.fam(At.k(a), At.r(a), Place.k(c))
        +o : T.Con <- Con.need(Cons.find(Fam.cs(f), k), Place.k(c))
        S.C.need(Nat.is_eq(T.Term.len(xs), Cst.n(o)), Place.k(c), "a constructor with each of its fields")
        B : T.Term <- S.C.fill(At.xs(a), Cst.type(o))
        +r : Res <- Check.go(p, Job.tele{xs, B, q}, c)
        Res.of(T.Ctr{k, Res.tm(r)}, A, Res.us(r))
    case 1n+p Job.check_at{T.Mat{k, h, m}, q, A}:
      Check.go(p, Job.tree{T.Mat{k, h, m}, q, A}, c)
    case 1n+p Job.check_at{T.Efq{}, q, A}:
      Check.go(p, Job.tree{T.Efq{}, q, A}, c)
    case 1n+p Job.tree{t, +q, +A}:
      do S.C<Res>:
        +g : S.Fun <- C.fun(A, Place.k(c))
        S.C.need(Bool.or(T.Quan.is_none(q), Bool.not(T.Quan.is_none(S.Fun.quan(g)))), Place.k(c), "a live value to match on")
        +a : Inst_ <- C.at(S.Fun.dom(g), Place.k(c))
        f : Data_ <- C.fam(At.k(a), At.r(a), Place.k(c))
        +r : Res <- Check.go(p, Job.match{t, q, g, a, Fam.cs(f)}, c)
        Res.of(Res.tm(r), A, Res.us(r))
    case 1n+_ Job.match{T.Efq{}, _, _, _, cs}:
      do S.C<Res>:
        ok : Bool <- S.C.or(S.C.pure(Bool, List.is_empty(&2, T.Con, cs)), u => Ctx.empty(Place.ctx(c), Place.k(c)))
        S.C.need(ok, Place.k(c), "a match that covers each constructor")
        return Res{T.Efq{}, T.End{}, T.Tip{}, 0n}
    case 1n++p Job.match{T.Mat{+k, h, +m}, +q, +g, +a, +cs}:
      do S.C<Res>:
        +o : T.Con <- Con.need(Cons.find(cs, k), Place.k(c))
        +r : Res <- Check.go(p, Job.check{h, q, Goal.arm(o, At.xs(a), Some{S.Fun.quan(g)}, g)}, Place.ctr(c, k, Cst.n(o)))
        +B : T.Term = Goal.rest(g, a, k)
        v : T.Term <- S.C.seen(m)
        +s : Res <- S.C.if(Res, Bool.and(Nat.is_eq(List.length(&2, T.Con, cs), 1n), Bool.not(Term.is_mat(v))),
          u => Res.of(T.Efq{}, B, T.Tip{}), u => Check.go(p, Job.check{m, q, B}, c))
        return Res{T.Mat{k, Res.tm(r), Res.tm(s)}, T.End{}, Uses.join(Res.us(r), Res.us(s)), 0n}
    case 1n+_ Job.match{_, _, _, _, _}:
      S.C.bad(Res, Place.k(c), "a match")
    case 1n+_ Job.check_at{T.Rfl{}, _, +A}:
      do S.C<Res>:
        +e : Equ <- C.equ(A, Place.k(c))
        ok : Bool <- Q.Term.compare(False{}, Equ.a(e), Equ.b(e), Place.d(c))
        S.C.need(ok, Place.k(c), "two sides that compute to the same term")
        Res.of(T.Rfl{}, A, T.Tip{})
    case 1n+_ Job.check_at{T.Hol{}, _, _}:
      S.C.bad(Res, Place.k(c), "a term in the place of a hole")
    case 1n++p Job.check_at{T.Rwt{+e, +P, f}, +q, +A}:
      do S.C<Res>:
        +r : Res <- Check.go(p, Job.infer{e, q, T.End{}}, c)
        +o : Equ <- C.equ(Res.ty(r), Place.k(c))
        s : Res <- Check.go(p, Job.check{P, T.Q0{}, Equ.motive(o)}, c)
        x : T.Term <- S.C.apply(P, Equ.b(o))
        B : T.Term <- S.C.apply(x, e)
        ok : Bool <- Q.Term.compare(True{}, B, A, Place.d(c))
        S.C.need(ok, Place.k(c), "a motive that gives the goal")
        y : T.Term <- S.C.apply(P, Equ.a(o))
        Y : T.Term <- S.C.apply(y, T.Rfl{})
        +t : Res <- Check.go(p, Job.check{f, q, Y}, c)
        Res.of(T.Rwt{Res.tm(r), Res.tm(s), Res.tm(t)}, A, Uses.add(Res.us(r), Res.us(t)))
    case 1n+p Job.check_at{T.Num{v}, q, A}:
      Check.go(p, Job.lit{T.Num{v}, q, A}, c)
    case 1n+p Job.check_at{T.Wrd{k, v}, q, A}:
      Check.go(p, Job.lit{T.Wrd{k, v}, q, A}, c)
    case 1n+p Job.check_at{T.Str{cs}, q, A}:
      Check.go(p, Job.lit{T.Str{cs}, q, A}, c)
    case 1n+p Job.lit{+t, q, +A}:
      do S.C<Res>:
        X : T.Term <- S.C.wnf(A)
        d : Maybe<&2, T.Tld> <- S.C.tld(Lit.name(t))
        S.C.if(Res, Lit.fits(t, X, d), u => Res.of(t, A, T.Tip{}), u => Check.go(p, Job.check_at{L.Lit.step(t), q, A}, c))
    case 1n+p Job.check_at{t, q, +A}:
      do S.C<Res>:
        +r : Res <- Check.go(p, Job.infer_at{t, q, T.End{}}, c)
        ok : Bool <- Q.Term.compare(True{}, Res.ty(r), A, Place.d(c))
        S.C.need(ok, Place.k(c), "a term of the type that its place asks for")
        return r

    # Templates and defs
    # ------------------
    case 1n++p Job.inst{+j, +h, +sp}:
      do S.C<Res>:
        +x : Nat = Head_.x(h)
        +xs : T.Term = T.Term.take(x, sp)
        S.C.need(Nat.is_eq(T.Term.len(xs), x), Place.k(c), "a template with each of its ~ arguments")
        +r : Res <- Check.go(p, Job.tele{xs, Head_.type(h), T.Q0{}}, Place.closed(c))
        +ys : T.Term <- S.C.lower(T.Term.with(Env.dead(U32.to_nat(Place.d(c)), T.Nul{}), xs), 0)
        +key : X.Bytes = K.num(j, K.Term.key(ys, Nil{}))
        S.C.need(Nat.is_lt(List.length(&2, Word(8n), key), 32768n), Place.k(c), "a ~ argument that stops growing")
        m : S.Insts <- C.insts
        A : T.Term <- S.C.lower(Res.ty(r), 0)
        +o : Res <- Check.go(p, Job.mint{j, h, ys, A, key, Insts.find(m, key)}, c)
        +self : Bool = U32.is_eq(Found.ref(Res.tm(o)), Place.k(c))
        w : H.Heap <- S.C.heap
        S.C.need(Bool.or(Bool.not(self), Bool.or(Place.un(c), Place.shrinks(c, T.Term.drop(x, sp), w))), Place.k(c), "a call smaller than the def's own")
        +s : Res <- Res.of(Res.tm(o), Res.ty(o), T.Tip{})
        return Res{Res.tm(s), Res.ty(s), T.Tip{}, x}
    case 1n+_ Job.mint{_, _, _, _, _, Some{+o}}:
      do S.C<Res>:
        +h : Head_ <- C.def(o, Place.k(c))
        S.C.need(Bool.or(Maybe.is_some(&2, T.Term, Head_.v(h)), U32.is_eq(o, Place.k(c))), Place.k(c), "a self-call that shrinks")
        return Res{T.Ref{o}, Head_.type(h), T.Tip{}, 0n}
    case 1n+p Job.mint{+j, +h, +ys, +A, key, None{}}:
      do S.C<Res>:
        +z : Nat = 1n+Place.z(c)
        S.C.need(Nat.is_le(z, 64n), Place.k(c), "a template that stops instantiating itself")
        +m : S.Insts <- C.insts
        +old : List<&2, U32> = Insts.list(m, j)
        +o : U32 <- Inst.name(j, U32.from_nat(List.length(&2, U32, old)))
        C.set_insts(Insts.put(m, key, o, j, ys, old))
        S.C.put_tld(o, Head_.inst(h, A, None{}))
        g : T.Term <- Terms.apply(ys, Maybe.default(&2, T.Term, Head_.v(h), T.Hol{}))
        +v : T.Term <- S.C.lower(g, 0)
        r : Res <- Check.go(p, Job.def{o, Nat.sub(Head_.n(h), Head_.x(h)), Nil{}, A, v, Head_.un(h), z}, c)
        S.C.put_tld(o, Head_.inst(h, A, Some{v}))
        return Res{T.Ref{o}, A, T.Tip{}, 0n}
    case 1n+p Job.def{+k, n, +ks, +A, v, un, z}:
      do S.C<Res>:
        qs : List<&2, T.Quan> <- Tele.quans(1000000n, A, 0)
        +x : Nat = List.length(&2, U32, ks)
        Check.go(p, Job.holes{T.Ref{k}, ks, A, v, Nat.sub(n, x), qs, k, un, z, Bool.not(Nat.is_eq(x, 0n))}, c)
    case 1n+p Job.holes{t, Nil{}, A, v, n, qs, k, un, z, tp}:
      Check.go(p, Job.check{v, T.Q1{}, A}, Place.def(k, t, n, qs, un, z, tp))
    case 1n+p Job.holes{t, Con{+h, +ks}, A, v, n, qs, +k, un, z, tp}:
      do S.C<Res>:
        S.C.need(Bool.not(Q.U32s.has(ks, h)), k, "a fresh ~ binder name")
        +o : U32 <- Hole.name(k, h)
        +f : S.Fun <- C.fun(A, k)
        B : T.Term <- S.C.lower(S.Fun.dom(f), 0)
        S.C.put_tld(o, T.Def{0n, 0n, Nil{}, B, None{}, False{}, False{}, True{}, 0, None{}})
        w : T.Term <- S.C.apply(v, T.Ref{o})
        Check.go(p, Job.holes{T.Ap{t, T.Ref{o}}, ks, S.Fun.at(f, T.Ref{o}), w, n, qs, k, un, z, tp}, c)
