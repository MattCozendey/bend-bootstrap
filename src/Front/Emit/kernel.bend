import Base
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X

# Kernel terms
# ============
#
# A term of bend/bend2/bendtt.lean, whose binders are levels. A name is a number (Text/impl.bend).

type Ker is Data:
  Ker.var{l: U32}
  Ker.ref{k: U32}
  Ker.ann{x: Ker, T: Ker}
  Ker.let{q: T.Quan, l: U32, v: Ker, f: Ker}
  Ker.typ{q: Ker}
  Ker.min{a: Ker, b: Ker}
  # a function type, or a pair type
  Ker.all{q: T.Quan, l: U32, A: Ker, B: Ker}
  Ker.sig{q: T.Quan, l: U32, A: Ker, B: Ker}
  Ker.lam{q: T.Quan, l: U32, f: Ker}
  Ker.app{q: T.Quan, f: Ker, x: Ker}
  Ker.tup{q: T.Quan, a: Ker, b: Ker}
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
  Ker.use{us: T.Tab<U32>, x: Ker}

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

def Uses.add(+us: T.Tab<U32>, +l: U32, n: U32) -> T.Tab<U32>:
  T.Tab.put(U32, us, l, Use.add(Maybe.default(&2, U32, T.Tab.get(U32, us, l), 0), n))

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
def Uses.join(us: T.Tab<U32>, +live: Bool, vs: T.Tab<U32>) -> T.Tab<U32>:
  match us vs:
    case T.Tip{} vs:
      vs
    case T.Bin{x, l, r} T.Tip{}:
      T.Bin{Maybe.sum(live, x, None{}), Uses.join(l, live, T.Tip{}), Uses.join(r, live, T.Tip{})}
    case T.Bin{x, l, r} T.Bin{y, m, s}:
      T.Bin{Maybe.sum(live, x, y), Uses.join(l, live, m), Uses.join(r, live, s)}

def Uses.arms(us: T.Tab<U32>, vs: T.Tab<U32>) -> T.Tab<U32>:
  match us vs:
    case T.Tip{} vs:
      vs
    case us T.Tip{}:
      us
    case T.Bin{x, l, r} T.Bin{y, m, s}:
      T.Bin{Maybe.arms(x, y), Uses.arms(l, m), Uses.arms(r, s)}

def Quan.runs(live: Bool, q: T.Quan) -> Bool:
  Bool.and(live, Bool.not(T.Quan.is_none(q)))

# the live uses of each level of t, with those of us: a level that is only named where the kernel counts no use
# has 0
def Uses.go(t: Ker, +live: Bool, +us: T.Tab<U32>) -> T.Tab<U32>:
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
      Uses.join(Uses.arms(Uses.go(h, live, T.Tip{}), Uses.go(m, live, T.Tip{})), True{}, us)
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
      Ker.use{Uses.go(t, True{}, T.Tip{}), t}

def Ker.uses(t: Ker) -> T.Tab<U32>:
  match t:
    case Ker.use{us, _}:
      us
    case t:
      Uses.go(t, True{}, T.Tip{})

# how often the kernel sees the level l used
def Uses.of(+us: T.Tab<U32>, l: U32) -> U32:
  Use.kernel(Maybe.default(&2, U32, T.Tab.get(U32, us, l), 0))

def Use.copies(+u: U32) -> Bool:
  Bool.and(U32.is_gt(Use.kernel(u), 1), U32.is_lt(Use.source(u), 2))

# whether the binder of the level l must copy, for uses that the source counts as one
def Uses.copies(+us: T.Tab<U32>, l: U32) -> Bool:
  Use.copies(Maybe.default(&2, U32, T.Tab.get(U32, us, l), 0))

def Uses.mask(us: T.Tab<U32>, +bits: U32) -> T.Tab<U32>:
  match us:
    case T.Tip{}:
      T.Tip{}
    case T.Bin{x, l, r}:
      T.Bin{Maybe.map(&2, U32, U32, u => U32.and(u, bits), x), Uses.mask(l, bits), Uses.mask(r, bits)}

# t, which stands where a + let was: the source counts what the let itself uses (Ker.spent), and no use of it
def Ker.free(t: Ker) -> Ker:
  +g = Ker.used(t)
  Ker.use{Uses.mask(Ker.uses(g), 3), g}

# f, below a + let of v that is not there
def Ker.spent(v: Ker, f: Ker) -> Ker:
  +g = Ker.used(f)
  Ker.use{Uses.join(Uses.mask(Ker.uses(v), 12), True{}, Ker.uses(g)), g}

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
  Ker.Arg.of{q: T.Quan, x: Ker}

# a binder: its quantity, its level and its type
type Ker.Bin is Data:
  Ker.Bin.of{q: T.Quan, l: U32, A: Ker}

def Ker.apps(xs: List<&2, Ker.Arg>, f: Ker) -> Ker:
  match xs:
    case Nil{}:
      f
    case Con{Ker.Arg.of{q, x}, r}:
      Ker.apps(r, Ker.app{q, f, x})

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

def Quan.copies.if(two: Bool) -> T.Quan:
  match two:
    case True{}:
      T.Q2{}
    case False{}:
      T.Q1{}

# q, or 2 when q is 1 and the binder of the level l copies
def Quan.copies(q: T.Quan, us: T.Tab<U32>, l: U32) -> T.Quan:
  match q:
    case T.Q1{}:
      Quan.copies.if(Uses.copies(us, l))
    case q:
      q

def Lam.at(q: T.Quan, +l: U32, us: T.Tab<U32>, f: Ker) -> Ker:
  Ker.lam{Quan.copies(q, us, l), l, f}

# a λ over f
def Ker.lam(q: T.Quan, l: U32, f: Ker) -> Ker:
  +g = Ker.used(f)
  Lam.at(q, l, Ker.uses(g), g)

def Ker.lams(ps: List<&2, Ker.Bin>, f: Ker) -> Ker:
  match ps:
    case Nil{}:
      f
    case Con{Ker.Bin.of{q, l, _}, r}:
      Ker.lam(q, l, Ker.lams(r, f))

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

# Bytes
# -----
#
# The bytes of a book, as Book/impl.bend reads them. Each token goes before what follows it (r).

def Tok(t: U32, r: X.Bytes) -> X.Bytes:
  Con{Sd.Byte.from_u32(t), Con{Sd.Byte.from_u32(0), r}}

def Quan.bytes(q: T.Quan, r: X.Bytes) -> X.Bytes:
  match q:
    case T.Q0{}:
      Tok(0, r)
    case T.Q1{}:
      Tok(1, r)
    case T.Q2{}:
      Tok(2, r)

def Letters.bytes(k: X.Bytes, r: X.Bytes) -> X.Bytes:
  match k:
    case Nil{}:
      r
    case Con{b, k}:
      Letters.bytes(k, Con{Sd.Byte.from_u32(6), Con{b, r}})

# a name, with its last letter first
def Name.bytes(k: X.Bytes, r: X.Bytes) -> X.Bytes:
  Tok(5, Letters.bytes(k, r))

def Labels.bytes(ks: List<&2, U32>, +ns: X.Names, r: X.Bytes) -> X.Bytes:
  match ks:
    case Nil{}:
      Tok(7, r)
    case Con{k, ks}:
      Labels.bytes(ks, ns, Name.bytes(X.Names.text(ns, k), Tok(8, r)))

def Succs.bytes(n: Nat, r: X.Bytes) -> X.Bytes:
  match n:
    case 0n:
      r
    case 1n+n:
      Succs.bytes(n, Tok(4, r))

# the variable that has at binders around it, where d are around its use
def Index.bytes(at: Maybe<&2, U32>, d: U32, r: X.Bytes) -> X.Bytes:
  match at:
    case Some{at}:
      Tok(3, Succs.bytes(U32.to_nat(U32.sub(U32.sub(d, 1), at)), Tok(14, r)))
    case None{}:
      Tok(3, Tok(14, r))

# e: how many binders are around the one of a level; d: how many are around t
def Ker.bytes(t: Ker, +ns: X.Names, +e: T.Tab<U32>, +d: U32, r: X.Bytes) -> X.Bytes:
  match t:
    case Ker.use{_, x}:
      Ker.bytes(x, ns, e, d, r)
    case Ker.var{l}:
      Index.bytes(T.Tab.get(U32, e, l), d, r)
    case Ker.ref{k}:
      Name.bytes(X.Names.text(ns, k), Tok(15, r))
    case Ker.ann{x, X}:
      Ker.bytes(x, ns, e, d, Ker.bytes(X, ns, e, d, Tok(16, r)))
    case Ker.let{q, l, v, f}:
      Quan.bytes(q, Ker.bytes(v, ns, e, d, Ker.bytes(f, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), Tok(17, r))))
    case Ker.typ{q}:
      Ker.bytes(q, ns, e, d, Tok(18, r))
    case Ker.min{a, b}:
      Ker.bytes(a, ns, e, d, Ker.bytes(b, ns, e, d, Tok(19, r)))
    case Ker.all{q, l, A, B}:
      Quan.bytes(q, Ker.bytes(A, ns, e, d, Ker.bytes(B, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), Tok(20, r))))
    case Ker.lam{q, l, f}:
      Quan.bytes(q, Ker.bytes(f, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), Tok(21, r)))
    case Ker.app{q, f, x}:
      Quan.bytes(q, Ker.bytes(f, ns, e, d, Ker.bytes(x, ns, e, d, Tok(22, r))))
    case Ker.sig{q, l, A, B}:
      Quan.bytes(q, Ker.bytes(A, ns, e, d, Ker.bytes(B, ns, T.Tab.put(U32, e, l, d), U32.add(d, 1), Tok(23, r))))
    case Ker.tup{q, a, b}:
      Quan.bytes(q, Ker.bytes(a, ns, e, d, Ker.bytes(b, ns, e, d, Tok(24, r))))
    case Ker.prj{h}:
      Ker.bytes(h, ns, e, d, Tok(25, r))
    case Ker.enu{ks}:
      Labels.bytes(ks, ns, Tok(26, r))
    case Ker.lab{k}:
      Name.bytes(X.Names.text(ns, k), Tok(27, r))
    case Ker.mat{k, h, m}:
      Name.bytes(X.Names.text(ns, k), Ker.bytes(h, ns, e, d, Ker.bytes(m, ns, e, d, Tok(28, r))))
    case Ker.efq{}:
      Tok(29, r)
    case Ker.eql{a, b, X}:
      Ker.bytes(a, ns, e, d, Ker.bytes(b, ns, e, d, Ker.bytes(X, ns, e, d, Tok(30, r))))
    case Ker.rfl{}:
      Tok(31, r)
    case Ker.rwt{a, +l, P, f}:
      Ker.bytes(a, ns, e, d, Ker.bytes(P, ns, T.Tab.put(U32, T.Tab.put(U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2),
        Ker.bytes(f, ns, e, d, Tok(32, r))))

def Opaque.bytes(o: Bool, r: X.Bytes) -> X.Bytes:
  match o:
    case True{}:
      Tok(10, r)
    case False{}:
      Tok(9, r)

# the def k of the type A with the body v. o: it never unfolds
type Def is Data:
  Def{k: U32, A: Ker, v: Ker, o: Bool}

def Def.bytes(d: Def, +ns: X.Names, r: X.Bytes) -> X.Bytes:
  match d:
    case Def{k, A, v, o}:
      Name.bytes(X.Names.text(ns, k), Ker.bytes(A, ns, T.Tip{}, 0, Ker.bytes(v, ns, T.Tip{}, 0, Opaque.bytes(o, Tok(13, Tok(12, r))))))

def Defs.bytes(ds: List<&2, Def>, +ns: X.Names, r: X.Bytes) -> X.Bytes:
  match ds:
    case Nil{}:
      Tok(11, r)
    case Con{d, ds}:
      Defs.bytes(ds, ns, Def.bytes(d, ns, r))

# the bytes of the book of the defs ds, whose last one is first
def Book.bytes(ds: List<&2, Def>, ns: X.Names) -> X.Bytes:
  Defs.bytes(List.reverse(&2, Def, ds), ns, Nil{})
