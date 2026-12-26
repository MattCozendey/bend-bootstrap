import Base
import ../../Solver/Core/store.bend as S
import ../../Solver/Core/eval.bend as E
import ../../Solver/Core/check.bend as Ch
import ../../Solver/Core/known.bend as Kn
import ../../Solver/Core/read.bend as R
import ../../Solver/Core/impl.bend as So
import ../../Shared/shared.bend as Sd
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./kernel.bend as Kr

# Types from the solver
# =====================
#
# The type of a term whose type nobody wrote. Our solver finds it (Job.infer of src/Solver/Core/check.bend), in a
# store that has the defs of the kernel's book so far. A wrong answer here can cost a program, and never let a wrong
# one through: the solver judges the whole book in the end.

# The store
# ---------

# a def of the kernel. It has no body yet while it goes out
type Dfn is Data:
  Dfn{k: U32, A: Kr.Ker, v: Maybe<&2, Kr.Ker>, o: Bool}

# the store, its names, the number that each of our names has there, and the name of each number
type Bld is Type:
  Bld{s: S.St, ns: R.Names, nk: T.Tab<U32>, kn: T.Tab<U32>}

# rows: the store has place for 2^rows terms; g: the last stamp of a question
type Ses is Type:
  Ses.no{}
  Ses.on{b: Bld, rows: U32, g: U32}

def Ses.HEADS() -> Nat:
  17n

def Names.log(n: U32) -> Nat:
  Nat.max(12n, Nat.add(U32.log2(n), 2n))

def Reader.bld(r: S.St & U32, ns: R.Names) -> Bld:
  (s, _) = r
  Bld{s, ns, T.Tip{}, T.Tip{}}

# a store for a source with n names
def Bld.new(rows: U32, n: U32) -> Bld:
  +k = Names.log(n)
  Reader.bld(So.St.first(So.St.new(U32.to_nat(rows), Ses.HEADS, k, 100)), Kn.Names.add(Kn.Known.names(), So.Names.new(Nat.add(k, 3n), k)))

def Bld.then(r: Bld & U32, f: U32 -> Bld -> Bld & U32) -> Bld & U32:
  (b, x) = r
  f(x)(b)

def Bld.made(r: S.St & U32, ns: R.Names, nk: T.Tab<U32>, kn: T.Tab<U32>) -> Bld & U32:
  (s, x) = r
  (Bld{s, ns, nk, kn}, x)

def Bld.mk(b: Bld, f: S.St -> S.St & U32) -> Bld & U32:
  match b:
    case Bld{s, ns, nk, kn}:
      Bld.made(f(s), ns, nk, kn)

# Names
# -----

def Name.next(b: Word(8n), r: R.Named) -> R.Named:
  match r:
    case R.Named{ns, k}:
      R.Name.byte(ns, Sd.Byte.to_u32(b), k)

def Name.of(bs: X.Bytes, ns: R.Names) -> R.Named:
  match bs:
    case Nil{}:
      R.Named{ns, 0}
    case Con{b, r}:
      Name.next(b, Name.of(r, ns))

def Name.dense(r: R.Named) -> R.Named:
  match r:
    case R.Named{ns, k}:
      R.Name.dense(ns, k)

def Bld.named(r: R.Named, s: S.St, nk: T.Tab<U32>, kn: T.Tab<U32>, +k: U32) -> Bld & U32:
  match r:
    case R.Named{ns, +i}:
      (Bld{s, ns, T.Tab.put(U32, nk, k, i), T.Tab.put(U32, kn, i, k)}, i)

def Bld.known(m: Maybe<&2, U32>, s: S.St, ns: R.Names, nk: T.Tab<U32>, kn: T.Tab<U32>, +k: U32, xs: X.Names) -> Bld & U32:
  match m:
    case Some{i}:
      (Bld{s, ns, nk, kn}, i)
    case None{}:
      Bld.named(Name.dense(Name.of(X.Names.text(xs, k), ns)), s, nk, kn, k)

# the number of the name k in the store
def Bld.name(b: Bld, +k: U32, xs: X.Names) -> Bld & U32:
  match b:
    case Bld{s, ns, +nk, kn}:
      Bld.known(T.Tab.get(U32, nk, k), s, ns, nk, kn, k, xs)

# Terms
# -----

def Quan.num(q: T.Quan) -> U32:
  match q:
    case T.Q0{}:
      0
    case T.Q1{}:
      1
    case T.Q2{}:
      2

# the variable that has at binders around it, or a free one of the level l
def Level.ref(at: Maybe<&2, U32>, l: U32, d: U32) -> U32:
  match at:
    case Some{at}:
      S.Ref.var(U32.sub(U32.sub(d, 1), at))
    case None{}:
      S.Ref.free(l)

def Labels.put(ks: List<&2, U32>, +xs: X.Names, b: Bld) -> Bld & U32:
  match ks:
    case Nil{}:
      (b, 0)
    case Con{k, r}:
      Bld.then(Labels.put(r, xs, b), t => b => Bld.then(Bld.name(b, k, xs), i => b => Bld.mk(b, s => S.Mk(s, 24, 0, i, t, 0, 0))))

# e: how many binders are around the one of a level, d: how many are around t. A level that is not there is free
def Ker.put(t: Kr.Ker, +e: T.Tab<U32>, +d: U32, +xs: X.Names, b: Bld) -> Bld & U32:
  match t:
    case Kr.Ker.use{_, x}:
      Ker.put(x, e, d, xs, b)
    case Kr.Ker.var{+l}:
      (b, Level.ref(T.Tab.get(U32, e, l), l, d))
    case Kr.Ker.ref{k}:
      Bld.then(Bld.name(b, k, xs), i => b => (b, S.Ref.ref(i)))
    case Kr.Ker.ann{x, A}:
      Bld.then(Ker.put(x, e, d, xs, b), x => b => Bld.then(Ker.put(A, e, d, xs, b), A => b => Bld.mk(b, s => S.Mk.two(s, S.K.ANN(), 0, x, A, 0))))
    case Kr.Ker.let{q, l, v, f}:
      Bld.then(Ker.put(v, e, d, xs, b), v => b => Bld.then(Ker.put(f, T.Tab.put(U32, e, l, d), U32.add(d, 1), xs, b), f => b => Bld.mk(b, s => S.Mk.two(s, 6, Quan.num(q), v, f, 1))))
    case Kr.Ker.typ{q}:
      Bld.then(Ker.put(q, e, d, xs, b), q => b => Bld.mk(b, s => S.Mk.one(s, S.K.TYP(), 0, q, 0)))
    case Kr.Ker.min{x, y}:
      Bld.then(Ker.put(x, e, d, xs, b), x => b => Bld.then(Ker.put(y, e, d, xs, b), y => b => Bld.mk(b, s => S.Mk.two(s, S.K.MIN(), 0, x, y, 0))))
    case Kr.Ker.all{q, l, A, B}:
      Bld.then(Ker.put(A, e, d, xs, b), A => b => Bld.then(Ker.put(B, T.Tab.put(U32, e, l, d), U32.add(d, 1), xs, b), +B => b => Bld.mk(b, s => S.Mk.two(s, S.K.ALL(), R.Bound.mask(Quan.num(q), B), A, B, 1))))
    case Kr.Ker.sig{q, l, A, B}:
      Bld.then(Ker.put(A, e, d, xs, b), A => b => Bld.then(Ker.put(B, T.Tab.put(U32, e, l, d), U32.add(d, 1), xs, b), +B => b => Bld.mk(b, s => S.Mk.two(s, S.K.SIG(), R.Bound.mask(Quan.num(q), B), A, B, 1))))
    case Kr.Ker.lam{q, l, f}:
      Bld.then(Ker.put(f, T.Tab.put(U32, e, l, d), U32.add(d, 1), xs, b), f => b => Bld.mk(b, s => S.Mk.one(s, S.K.LAM(), Quan.num(q), f, 1)))
    case Kr.Ker.app{q, f, x}:
      Bld.then(Ker.put(f, e, d, xs, b), f => b => Bld.then(Ker.put(x, e, d, xs, b), x => b => Bld.mk(b, s => S.Mk.app(s, Quan.num(q), f, x))))
    case Kr.Ker.tup{q, x, y}:
      Bld.then(Ker.put(x, e, d, xs, b), x => b => Bld.then(Ker.put(y, e, d, xs, b), y => b => Bld.mk(b, s => S.Mk.tup(s, Quan.num(q), x, y))))
    case Kr.Ker.prj{h}:
      Bld.then(Ker.put(h, e, d, xs, b), h => b => Bld.mk(b, s => S.Mk.one(s, S.K.PRJ(), 0, h, 0)))
    case Kr.Ker.enu{ks}:
      Bld.then(Labels.put(ks, xs, b), t => b => (b, S.Labels.enum(t)))
    case Kr.Ker.lab{k}:
      Bld.then(Bld.name(b, k, xs), i => b => (b, S.Ref.lab(i)))
    case Kr.Ker.mat{k, h, m}:
      Bld.then(Bld.name(b, k, xs), k => b => Bld.then(Ker.put(h, e, d, xs, b), h => b => Bld.then(Ker.put(m, e, d, xs, b), m => b => Bld.mk(b, s => S.Mk.mat(s, k, h, m)))))
    case Kr.Ker.efq{}:
      (b, S.EFQ())
    case Kr.Ker.eql{x, y, A}:
      Bld.then(Ker.put(x, e, d, xs, b), x => b => Bld.then(Ker.put(y, e, d, xs, b), y => b => Bld.then(Ker.put(A, e, d, xs, b), A => b => Bld.mk(b, s => S.Mk.three(s, S.K.EQL(), x, y, A, 0)))))
    case Kr.Ker.rfl{}:
      (b, S.RFL())
    case Kr.Ker.rwt{v, +l, P, f}:
      Bld.then(Ker.put(v, e, d, xs, b), v => b => Bld.then(Ker.put(P, T.Tab.put(U32, T.Tab.put(U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2), xs, b),
        P => b => Bld.then(Ker.put(f, e, d, xs, b), f => b => Bld.mk(b, s => S.Mk.three(s, S.K.RWT(), v, P, f, 2)))))

# Defs
# ----

def Body.put(v: Maybe<&2, Kr.Ker>, xs: X.Names, b: Bld) -> Bld & U32:
  match v:
    case Some{v}:
      Ker.put(v, T.Tip{}, 0, xs, b)
    case None{}:
      (b, S.EFQ())

def St.def(s: S.St, k: U32, A: U32, v: U32, opaque_: Bool) -> S.St & U32:
  (R.Def.store(s, k, S.Def{1, A, v, Bool.pick(U32, opaque_, 1, 0)}), 0)

def Bld.b(r: Bld & U32) -> Bld:
  (b, _) = r
  b

# the store with the def x. A def with no body never unfolds
def Dfn.put(x: Dfn, +xs: X.Names, b: Bld) -> Bld:
  match x:
    case Dfn{k, A, +v, o}:
      Bld.b(Bld.then(Bld.name(b, k, xs), k => b => Bld.then(Ker.put(A, T.Tip{}, 0, xs, b), A => b => Bld.then(Body.put(v, xs, b),
        w => b => Bld.mk(b, s => St.def(s, k, A, w, Bool.or(o, Maybe.is_none(&2, Kr.Ker, v))))))))

# Room
# ----

def U32.cap(rows: U32) -> U32:
  U32.shln(1, U32.to_nat(rows))

def Rows.copy.at(r: Array<S.Row> & S.Row, new: Array<S.Row>, i: U32) -> Array<S.Row> & Array<S.Row>:
  (old, x) = r
  (old, Array.set(S.Row, new, i, x))

# the first n rows of the first array, in the second one too
def Rows.copy(n: Nat, r: Array<S.Row> & Array<S.Row>) -> Array<S.Row>:
  match n:
    case 0n:
      (_, new) = r
      new
    case 1n++p:
      (old, new) = r
      +i = U32.from_nat(p)
      Rows.copy(p, Rows.copy.at(Array.get(S.Row, old, i), new, i))

def Bld.grow(b: Bld, rows: U32) -> Bld:
  match b:
    case Bld{S.St{rs, heads, mask, weak, +n, g, new, left, w}, ns, nk, kn}:
      Bld{S.St{Rows.copy(U32.to_nat(n), (rs, Array.new(S.Row, U32.to_nat(rows), S.Row{0, 0, 0, 0, 0}))), heads, mask, weak, n, g, new, left, w}, ns, nk, kn}

# as many steps as there is room for terms
def Bld.room(b: Bld, rows: U32) -> Bld:
  match b:
    case Bld{S.St{rs, heads, mask, weak, +n, g, new, _, w}, ns, nk, kn}:
      Bld{S.St{rs, heads, mask, weak, n, g, new, U32.sub(U32.sub(U32.cap(rows), n), 1), w}, ns, nk, kn}

def Bld.is_out(b: Bld) -> Bld & Bool:
  match b:
    case Bld{S.St{rs, heads, mask, weak, n, g, new, +left, w}, ns, nk, kn}:
      (Bld{S.St{rs, heads, mask, weak, n, g, new, left, w}, ns, nk, kn}, U32.is_zero(left))

def Ses.MOST() -> U32:
  23

# the store after a def went in: a larger one when it had no room
type Fed is Type:
  Fed{b: Bld, rows: U32, again: Bool}

def Fed.if(r: Bld & Bool, +rows: U32) -> Fed:
  (b, out) = r
  +more = U32.add(rows, 2)
  match out:
    case True{}:
      Fed{Bld.grow(b, more), more, U32.is_lt(rows, Ses.MOST)}
    case False{}:
      Fed{b, rows, False{}}

def Dfn.feed(n: Nat, f: Fed, +x: Dfn, +xs: X.Names) -> Fed:
  match n f:
    case 1n+p Fed{b, +rows, True{}}:
      Dfn.feed(p, Fed.if(Bld.is_out(Dfn.put(x, xs, Bld.room(b, rows))), rows), x, xs)
    case _ f:
      f

def Fed.again(f: Fed) -> Fed:
  match f:
    case Fed{b, rows, _}:
      Fed{b, rows, True{}}

# the defs ds go in, the last one first
def Dfns.feed(ds: List<&2, Dfn>, +xs: X.Names, f: Fed) -> Fed:
  match ds:
    case Nil{}:
      f
    case Con{d, r}:
      Dfns.feed(r, xs, Dfn.feed(4n, Fed.again(f), d, xs))

def Ses.open(v: Ses, n: U32) -> Fed & U32:
  match v:
    case Ses.no{}:
      (Fed{Bld.new(18, n), 18, False{}}, 2)
    case Ses.on{b, rows, g}:
      (Fed{b, rows, False{}}, g)

def Fed.ses(f: Fed, g: U32) -> Ses:
  match f:
    case Fed{b, rows, _}:
      Ses.on{b, rows, g}

def Ses.fed(r: Fed & U32, ds: List<&2, Dfn>, xs: X.Names) -> Ses:
  (f, g) = r
  Fed.ses(Dfns.feed(ds, xs, f), g)

# the store with the defs ds, the first one first
def Ses.feed(v: Ses, ds: List<&2, Dfn>, +xs: X.Names) -> Ses:
  Ses.fed(Ses.open(v, X.Names.count(xs)), ds, xs)

# From a term of the store
# ------------------------

def Ker.then(r: S.St & Kr.Ker, f: Kr.Ker -> S.St -> S.St & Kr.Ker) -> S.St & Kr.Ker:
  (s, o) = r
  f(o)(s)

def Quan.of(q: U32) -> T.Quan:
  +q = q
  Bool.pick(T.Quan, U32.is_zero(q), T.Q0{}, Bool.pick(T.Quan, U32.is_eq(q, 1), T.Q1{}, T.Q2{}))

def Name.get(kn: T.Tab<U32>, k: U32) -> U32:
  Maybe.default(&2, U32, T.Tab.get(U32, kn, k), X.K.none)

type Labs is Type:
  Labs{s: S.St, ks: List<&2, U32>}

def Labs.add(k: U32, l: Labs) -> Labs:
  match l:
    case Labs{s, ks}:
      Labs{s, Con{k, ks}}

# way: 0 no label is left
def Labs.go(n: Nat, w: S.View, +kn: T.Tab<U32>) -> Labs:
  match n w:
    case 0n S.View{s, _, _, _, _}:
      Labs{s, Nil{}}
    case 1n+p S.View{s, _, k, +t, _}:
      Labs.add(Name.get(kn, k), Labs.if(p, U32.is_zero(t), s, t, kn))

def Labs.if(n: Nat, end: Bool, s: S.St, t: U32, kn: T.Tab<U32>) -> Labs:
  match end:
    case True{}:
      Labs{s, Nil{}}
    case False{}:
      Labs.go(n, S.Row.view(s, t), kn)
