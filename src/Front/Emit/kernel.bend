import Base
import ../../Book/impl.bend as Bk
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../../Shared/tree.bend as Tr

# Kernel terms
# ============
#
# A term of bend/bend2/bendtt.lean, whose binders are levels. A name is a number (Text/impl.bend).

type Ker is Data:
  Ker.var{l: U32}
  Ker.ref{k: U32}
  Ker.ann{x: Ker, T: Ker}
  Ker.let{q: Bk.Quan, l: U32, v: Ker, f: Ker}
  Ker.typ{q: Ker}
  Ker.min{a: Ker, b: Ker}
  # a function type, or a pair type
  Ker.all{q: Bk.Quan, l: U32, A: Ker, B: Ker}
  Ker.sig{q: Bk.Quan, l: U32, A: Ker, B: Ker}
  Ker.lam{q: Bk.Quan, l: U32, f: Ker}
  Ker.app{q: Bk.Quan, f: Ker, x: Ker}
  Ker.tup{q: Bk.Quan, a: Ker, b: Ker}
  Ker.prj{h: Ker}
  Ker.enu{ks: List<&2, U32>}
  Ker.lab{k: U32}
  Ker.mat{k: U32, h: Ker, m: Ker}
  Ker.efq{}
  Ker.eql{a: Ker, b: Ker, T: Ker}
  Ker.rfl{}
  # P is below the binders l and l + 1
  Ker.rwt{e: Ker, l: U32, P: Ker, f: Ker}
  # x, with the uses of each level that it names (Use)
  Ker.use{us: Tr.Tree<Maybe<&2, U32>>, x: Ker}

# Uses
# ----
#
# How often a level is used: none, once or more, counted in two ways. The kernel adds the arms of a match up
# (the low two bits). The source takes the arm that uses it most (the two bits above). A binder may copy only
# what the source uses once: the solver judges the rest.

def Use.one() -> U32: 5

def Use.sat(+n: U32) -> U32:
  Bool.pick(U32, U32.is_gt(n, 2), 2, n)

def Use.kernel(u: U32) -> U32:
  U32.and(u, 3)

def Use.source(u: U32) -> U32:
  U32.shrn(u, 2n)

def Use.of(k: U32, s: U32) -> U32:
  U32.add(k, U32.shln(s, 2n))

def Use.add(+a: U32, +b: U32) -> U32:
  Use.of(Use.sat(U32.add(Use.kernel(a), Use.kernel(b))), Use.sat(U32.add(Use.source(a), Use.source(b))))

# the uses of two arms
def Use.or(+a: U32, +b: U32) -> U32:
  +x = Use.source(a)
  +y = Use.source(b)
  Use.of(Use.sat(U32.add(Use.kernel(a), Use.kernel(b))), Bool.pick(U32, U32.is_lt(x, y), y, x))

def Uses.add(+us: Tr.Tree<Maybe<&2, U32>>, +l: U32, n: U32) -> Tr.Tree<Maybe<&2, U32>>:
  Tr.Tree.add(~U32, us, l, Use.add(Maybe.default(&2, U32, Tr.Tree.get(~U32, us, l), 0), n))

def Maybe.sum(+live: Bool, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a b:
    case None{} b:
      b
    case Some{x} None{}:
      Some{Bool.pick(U32, live, x, 0)}
    case Some{x} Some{y}:
      Some{Use.add(Bool.pick(U32, live, x, 0), y)}

def Maybe.arms(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a b:
    case None{} b:
      b
    case a None{}:
      a
    case Some{x} Some{y}:
      Some{Use.or(x, y)}

# the counts us more. live: else they count as none
def Uses.join(us: Tr.Tree<Maybe<&2, U32>>, +live: Bool, vs: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match us live vs:
    case Tr.Tree.none{} _ vs:
      vs
    case Tr.Tree.node{x, l, r} True{} Tr.Tree.none{}:
      Tr.Tree.node{x, l, r}
    case Tr.Tree.node{x, l, r} False{} Tr.Tree.none{}:
      Tr.Tree.node{Maybe.sum(False{}, x, None{}), Uses.join(l, False{}, Tr.Tree.none{}), Uses.join(r, False{}, Tr.Tree.none{})}
    case Tr.Tree.node{x, l, r} live Tr.Tree.node{y, m, s}:
      Tr.Tree.node{Maybe.sum(live, x, y), Uses.join(l, live, m), Uses.join(r, live, s)}

def Uses.arms(us: Tr.Tree<Maybe<&2, U32>>, vs: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  Tr.Tree.merge(~Maybe<&2, U32>, ~Maybe.arms, us, vs)

def Quan.runs(live: Bool, q: Bk.Quan) -> Bool:
  Bool.and(live, Bool.not(T.Quan.is_none(q)))

# the live uses of each level of t, with those of us: a level that is only named where the kernel counts no use
# has 0
def Uses.go(t: Ker, +live: Bool, +us: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  match t:
    case Ker.use{vs, _}:
      Uses.join(vs, live, us)
    case Ker.var{l}:
      Uses.add(us, l, Bool.pick(U32, live, Use.one, 0))
    case Ker.ann{x, X}:
      Uses.go(X, False{}, Uses.go(x, live, us))
    case Ker.let{q, _, v, f}:
      Uses.go(f, live, Uses.go(v, Quan.runs(live, q), us))
    case Ker.all{_, _, A, B}:
      Uses.go(B, False{}, Uses.go(A, False{}, us))
    case Ker.sig{_, _, A, B}:
      Uses.go(B, False{}, Uses.go(A, False{}, us))
    case Ker.lam{_, _, f}:
      Uses.go(f, live, us)
    case Ker.app{q, f, x}:
      Uses.go(x, Quan.runs(live, q), Uses.go(f, live, us))
    case Ker.tup{q, a, b}:
      Uses.go(b, live, Uses.go(a, Quan.runs(live, q), us))
    case Ker.prj{h}:
      Uses.go(h, live, us)
    case Ker.mat{_, h, m}:
      Uses.join(Uses.arms(Uses.go(h, live, Tr.Tree.none{}), Uses.go(m, live, Tr.Tree.none{})), True{}, us)
    case Ker.min{a, b}:
      Uses.go(b, live, Uses.go(a, live, us))
    case Ker.eql{a, b, X}:
      Uses.go(X, False{}, Uses.go(b, False{}, Uses.go(a, False{}, us)))
    case Ker.rwt{e, _, P, f}:
      Uses.go(f, live, Uses.go(P, False{}, Uses.go(e, live, us)))
    case _:
      us

# t, which knows its uses
def Ker.used(t: Ker) -> Ker:
  match t:
    case Ker.use{us, x}:
      Ker.use{us, x}
    case +t:
      Ker.use{Uses.go(t, True{}, Tr.Tree.none{}), t}

def Ker.uses(t: Ker) -> Tr.Tree<Maybe<&2, U32>>:
  match t:
    case Ker.use{us, _}:
      us
    case t:
      Uses.go(t, True{}, Tr.Tree.none{})

# how often the kernel sees the level l used
def Uses.of(+us: Tr.Tree<Maybe<&2, U32>>, l: U32) -> U32:
  Use.kernel(Maybe.default(&2, U32, Tr.Tree.get(~U32, us, l), 0))

def Use.copies(+u: U32) -> Bool:
  Bool.and(U32.is_gt(Use.kernel(u), 1), U32.is_lt(Use.source(u), 2))

# whether the binder of the level l must copy, for uses that the source counts as one
def Uses.copies(+us: Tr.Tree<Maybe<&2, U32>>, l: U32) -> Bool:
  Use.copies(Maybe.default(&2, U32, Tr.Tree.get(~U32, us, l), 0))

def Uses.mask(us: Tr.Tree<Maybe<&2, U32>>, bits: U32) -> Tr.Tree<Maybe<&2, U32>>:
  Tr.Tree.map(~Maybe<&2, U32>, ~Maybe<&2, U32>, ~U32, ~(b => m => Maybe.map(&2, U32, U32, u => U32.and(u, b), m)), bits, us)

def Use.twice(+u: U32) -> U32:
  Use.of(Use.kernel(u), Use.sat(U32.add(Use.source(u), Use.source(u))))

def Uses.twice(us: Tr.Tree<Maybe<&2, U32>>) -> Tr.Tree<Maybe<&2, U32>>:
  Tr.Tree.map(~Maybe<&2, U32>, ~Maybe<&2, U32>, ~Unit, ~(u => m => Maybe.map(&2, U32, U32, x => Use.twice(x), m)), Unit{}, us)

# t, which stands where a + let was: the source counts what the let itself uses (Ker.spent), and no use of it
def Ker.free(t: Ker) -> Ker:
  match t:
    case Ker.use{us, x}:
      Ker.use{Uses.mask(us, 3), x}
    case +t:
      Ker.use{Uses.mask(Uses.go(t, True{}, Tr.Tree.none{}), 3), t}

# f, below a + let of v that is not there
def Ker.spent(v: Ker, f: Ker) -> Ker:
  match f:
    case Ker.use{us, x}:
      Ker.use{Uses.join(Uses.mask(Ker.uses(v), 12), True{}, us), x}
    case +f:
      Ker.use{Uses.join(Uses.mask(Ker.uses(v), 12), True{}, Uses.go(f, True{}, Tr.Tree.none{})), f}

# x, which is free when o is
def Ker.as(o: Ker, x: Ker) -> Ker:
  match o:
    case Ker.use{_, _}:
      Ker.free(x)
    case _:
      x

# t without the count around it
def Ker.bare(t: Ker) -> Ker:
  match t:
    case Ker.use{_, x}:
      Ker.bare(x)
    case t:
      t

# t with no table of uses, which a def that is out does not need, and in small cells (T.Term.tight)
def Ker.done(t: Ker) -> Ker:
  match t:
    case Ker.use{_, x}:
      Ker.done(x)
    case Ker.ann{x, T}:
      Ker.ann{Ker.done(x), Ker.done(T)}
    case Ker.let{q, l, v, f}:
      Ker.let{q, l, Ker.done(v), Ker.done(f)}
    case Ker.typ{q}:
      Ker.typ{Ker.done(q)}
    case Ker.min{a, b}:
      Ker.min{Ker.done(a), Ker.done(b)}
    case Ker.all{q, l, A, B}:
      Ker.all{q, l, Ker.done(A), Ker.done(B)}
    case Ker.sig{q, l, A, B}:
      Ker.sig{q, l, Ker.done(A), Ker.done(B)}
    case Ker.lam{q, l, f}:
      Ker.lam{q, l, Ker.done(f)}
    case Ker.app{q, f, x}:
      Ker.app{q, Ker.done(f), Ker.done(x)}
    case Ker.tup{q, a, b}:
      Ker.tup{q, Ker.done(a), Ker.done(b)}
    case Ker.prj{h}:
      Ker.prj{Ker.done(h)}
    case Ker.mat{k, h, m}:
      Ker.mat{k, Ker.done(h), Ker.done(m)}
    case Ker.eql{a, b, T}:
      Ker.eql{Ker.done(a), Ker.done(b), Ker.done(T)}
    case Ker.rwt{e, l, P, f}:
      Ker.rwt{Ker.done(e), l, Ker.done(P), Ker.done(f)}
    case Ker.var{l}:
      Ker.var{l}
    case Ker.ref{k}:
      Ker.ref{k}
    case Ker.enu{ks}:
      Ker.enu{ks}
    case Ker.lab{k}:
      Ker.lab{k}
    case Ker.efq{}:
      Ker.efq{}
    case Ker.rfl{}:
      Ker.rfl{}

# the level of the variable that t is
def Ker.level(t: Ker) -> Maybe<&2, U32>:
  match t:
    case Ker.use{_, x}:
      Ker.level(x)
    case Ker.var{l}:
      Some{l}
    case _:
      None{}

# Parts
# -----

type Ker.Arg is Data:
  Ker.Arg.of{q: Bk.Quan, x: Ker}

# a binder: its quantity, its level and its type
type Ker.Bin is Data:
  Ker.Bin.of{q: Bk.Quan, l: U32, A: Ker}

def Ker.apps(xs: List<&2, Ker.Arg>, f: Ker) -> Ker:
  match xs:
    case Nil{}:
      f
    case Con{Ker.Arg.of{q, x}, r}:
      Ker.apps(r, Ker.app{q, f, x})

# t, whose uses the source counts twice
def Ker.twice(t: Ker) -> Ker:
  match t:
    case Ker.use{us, x}:
      Ker.use{Uses.twice(us), x}
    case +t:
      Ker.use{Uses.twice(Uses.go(t, True{}, Tr.Tree.none{})), t}

# the arguments xs of the ~ argument v. A λ of it with 0 (Term.marked) uses an argument twice that its type takes once. For the
# source, the argument stands in both places
def Ker.Args.twice(v: T.Term, xs: List<&2, Ker.Arg>) -> List<&2, Ker.Arg>:
  match v xs:
    case T.At{v, _} xs:
      Ker.Args.twice(v, xs)
    case T.Lam{Bk.Quan.Q0{}, _, _, f} Con{Ker.Arg.of{Bk.Quan.Q1{}, x}, r}:
      Con{Ker.Arg.of{Bk.Quan.Q1{}, Ker.twice(x)}, Ker.Args.twice(f, r)}
    case T.Lam{_, _, _, f} Con{x, r}:
      Con{x, Ker.Args.twice(f, r)}
    case _ xs:
      xs

# the simplest form v of a ~ argument, with 0 at each λ whose variable the source uses twice though its type gives it once. o: the
# argument as the source wrote it, in the kernel's terms. The simplest form can use a variable more often than the source
def Term.marked(v: T.Term, o: Ker) -> T.Term:
  match v o:
    case v Ker.use{_, o}:
      Term.marked(v, o)
    case v Ker.ann{o, _}:
      Term.marked(v, o)
    case T.Lam{q, i, e, f} Ker.lam{Bk.Quan.Q1{}, l, +g}:
      T.Lam{Bool.pick(Bk.Quan, U32.is_gt(Use.source(Maybe.default(&2, U32, Tr.Tree.get(~U32, Ker.uses(g), l), 0)), 1), Bk.Quan.Q0{}, q), i, e, Term.marked(f, g)}
    case T.Lam{q, i, e, f} Ker.lam{_, _, g}:
      T.Lam{q, i, e, Term.marked(f, g)}
    case v _:
      v

# the unit type and its value. The name "()" has the number of K.unit
def Unit.type() -> Ker:
  Ker.enu{[X.K.unit]}

def Unit.value() -> Ker:
  Ker.lab{X.K.unit}

# the pairs (x, y, .., ())
def Ker.tuple(xs: List<&2, Ker.Arg>) -> Ker:
  match xs:
    case Nil{}:
      Unit.value
    case Con{Ker.Arg.of{q, x}, r}:
      Ker.tup{q, x, Ker.tuple(r)}

def Ker.alls(ps: List<&2, Ker.Bin>, b: Ker) -> Ker:
  match ps:
    case Nil{}:
      b
    case Con{Ker.Bin.of{q, l, A}, r}:
      Ker.all{q, l, A, Ker.alls(r, b)}

def Ker.sigs(ps: List<&2, Ker.Bin>, b: Ker) -> Ker:
  match ps:
    case Nil{}:
      b
    case Con{Ker.Bin.of{q, l, A}, r}:
      Ker.sig{q, l, A, Ker.sigs(r, b)}

# the match that splits the unit at the end of a chain, then h
def Ker.unit(h: Ker) -> Ker:
  Ker.mat{X.K.unit, h, Ker.efq{}}

def Quan.copies.if(two: Bool) -> Bk.Quan:
  match two:
    case True{}:
      Bk.Quan.Q2{}
    case False{}:
      Bk.Quan.Q1{}

# that of a binder of 1 with these uses. The kernel cannot see that a ~ argument uses its own argument twice (Ker.Args.twice), so a variable
# that the source then uses too often gets 0, which no check takes
def Quan.copies.of(+u: U32) -> Bk.Quan:
  Bool.pick(Bk.Quan, Bool.and(U32.is_gt(Use.source(u), 1), U32.is_lt(Use.kernel(u), 2)), Bk.Quan.Q0{}, Quan.copies.if(Use.copies(u)))

# q, or 2 when q is 1 and the binder of the level l copies
def Quan.copies(q: Bk.Quan, us: Tr.Tree<Maybe<&2, U32>>, l: U32) -> Bk.Quan:
  match q:
    case Bk.Quan.Q1{}:
      Quan.copies.of(Maybe.default(&2, U32, Tr.Tree.get(~U32, us, l), 0))
    case q:
      q

def Lam.at(q: Bk.Quan, +l: U32, us: Tr.Tree<Maybe<&2, U32>>, f: Ker) -> Ker:
  Ker.lam{Quan.copies(q, us, l), l, f}

# a λ over f
def Ker.lam(q: Bk.Quan, l: U32, f: Ker) -> Ker:
  +g = Ker.used(f)
  Lam.at(q, l, Ker.uses(g), g)

def Ker.lams.go(ps: List<&2, Ker.Bin>, +us: Tr.Tree<Maybe<&2, U32>>, f: Ker) -> Ker:
  match ps:
    case Nil{}:
      f
    case Con{Ker.Bin.of{q, l, _}, r}:
      Lam.at(q, l, us, Ker.lams.go(r, us, f))

def Ker.lams(ps: List<&2, Ker.Bin>, f: Ker) -> Ker:
  match ps:
    case Nil{}:
      f
    case Con{p, r}:
      +g = Ker.used(f)
      +us = Ker.uses(g)
      Ker.use{us, Ker.lams.go(Con{p, r}, us, g)}

# whether the kernel finds the type of t by itself
def Ker.infers(t: Ker) -> Bool:
  match t:
    case Ker.app{_, f, _}:
      Ker.infers(f)
    case Ker.use{_, x}:
      Ker.infers(x)
    case Ker.var{_}:
      True{}
    case Ker.ref{_}:
      True{}
    case Ker.ann{_, _}:
      True{}
    case Ker.typ{_}:
      True{}
    case Ker.min{_, _}:
      True{}
    case Ker.all{_, _, _, _}:
      True{}
    case Ker.enu{_}:
      True{}
    case Ker.eql{_, _, _}:
      True{}
    case _:
      False{}

# Terms of a book
# ---------------
#
# A def that went out, as the solver and the compiler read it (Book/impl.bend): a variable is how many binders are between
# it and its own, and a name is its bytes, which all of its uses share.

# the def k of the type A with the body v. o: it never unfolds
type Def is Data:
  Def{k: U32, A: Ker, v: Ker, o: Bool}

# the variable that has at binders around it, where d are around its use
def Index.book(at: Maybe<&2, U32>, d: U32) -> Bk.Term:
  match at:
    case Some{at}:
      Bk.Term.Var{U32.to_nat(U32.sub(U32.sub(d, 1), at))}
    case None{}:
      Bk.Term.Var{0n}

def Labels.book(ks: List<&2, U32>, +ns: X.Names) -> List<&2, X.Bytes>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, ks}:
      Con{X.Names.text(ns, k), Labels.book(ks, ns)}

# e: how many binders are around the one of a level; d: how many are around t
def Ker.book(t: Ker, +ns: X.Names, +e: Tr.Tree<Maybe<&2, U32>>, +d: U32) -> Bk.Term:
  match t:
    case Ker.use{_, x}:
      Ker.book(x, ns, e, d)
    case Ker.var{l}:
      Index.book(Tr.Tree.get(~U32, e, l), d)
    case Ker.ref{k}:
      Bk.Term.Ref{X.Names.text(ns, k)}
    case Ker.ann{x, X}:
      Bk.Term.Ann{Ker.book(x, ns, e, d), Ker.book(X, ns, e, d)}
    case Ker.let{q, l, v, f}:
      Bk.Term.Let{q, Ker.book(v, ns, e, d), Ker.book(f, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1))}
    case Ker.typ{q}:
      Bk.Term.Typ{Ker.book(q, ns, e, d)}
    case Ker.min{a, b}:
      Bk.Term.Min{Ker.book(a, ns, e, d), Ker.book(b, ns, e, d)}
    case Ker.all{q, l, A, B}:
      Bk.Term.All{q, Ker.book(A, ns, e, d), Ker.book(B, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1))}
    case Ker.lam{q, l, f}:
      Bk.Term.Lam{q, Ker.book(f, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1))}
    case Ker.app{q, f, x}:
      Bk.Term.App{q, Ker.book(f, ns, e, d), Ker.book(x, ns, e, d)}
    case Ker.sig{q, l, A, B}:
      Bk.Term.Sig{q, Ker.book(A, ns, e, d), Ker.book(B, ns, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1))}
    case Ker.tup{q, a, b}:
      Bk.Term.Tup{q, Ker.book(a, ns, e, d), Ker.book(b, ns, e, d)}
    case Ker.prj{h}:
      Bk.Term.Prj{Ker.book(h, ns, e, d)}
    case Ker.enu{ks}:
      Bk.Term.Enu{Labels.book(ks, ns)}
    case Ker.lab{k}:
      Bk.Term.Lab{X.Names.text(ns, k)}
    case Ker.mat{k, h, m}:
      Bk.Term.Mat{X.Names.text(ns, k), Ker.book(h, ns, e, d), Ker.book(m, ns, e, d)}
    case Ker.efq{}:
      Bk.Term.Efq{}
    case Ker.eql{a, b, X}:
      Bk.Term.Eql{Ker.book(a, ns, e, d), Ker.book(b, ns, e, d), Ker.book(X, ns, e, d)}
    case Ker.rfl{}:
      Bk.Term.Rfl{}
    case Ker.rwt{a, +l, P, f}:
      Bk.Term.Rwt{Ker.book(a, ns, e, d), Ker.book(P, ns, Tr.Tree.add(~U32, Tr.Tree.add(~U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2)),
        Ker.book(f, ns, e, d)}

def Def.book(d: Def, +ns: X.Names) -> Bk.Def:
  match d:
    case Def{k, A, v, o}:
      Bk.Def{X.Names.text(ns, k), Ker.book(A, ns, Tr.Tree.none{}, 0), Ker.book(v, ns, Tr.Tree.none{}, 0), o}

# the book of the defs ds, whose last one is first, before the defs r
def Defs.book(ds: List<&2, Def>, +ns: X.Names, r: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      r
    case Con{d, ds}:
      Defs.book(ds, ns, Con{Def.book(d, ns), r})
