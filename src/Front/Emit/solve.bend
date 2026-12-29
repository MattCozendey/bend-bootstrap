import Base
import ../../Book/impl.bend as Bk
import ../../Solver/Core/store.bend as S
import ../../Solver/Core/eval.bend as E
import ../../Solver/Core/check.bend as Ch
import ../../Solver/Core/read.bend as R
import ../../Solver/Core/impl.bend as So
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ./kernel.bend as Kr
import ./pack.bend as Pk
import ../../Shared/tree.bend as Tr

# Types from the solver
# =====================
#
# The type of a call that nobody wrote. The rules of our solver find it (src/Solver/Core/check.bend), in a store that
# stays open while the book goes out. The arguments are not checked here, and a wrong answer can only cost a program:
# the solver judges the whole book in the end.
#
# The store has only what a question reads. The solver logs each def that it looks for, so a question that fails goes
# again with those defs, until it asks for no new one. A book with no question makes no store.

# a def of the kernel. It has no body yet while it goes out. o: it never unfolds
type Dfn is Data:
  Dfn{A: Pk.Ker(), v: Maybe<&2, Pk.Ker()>, o: Bool}

# what a name of the kernel stands for in the source
type Own is Data:
  # the def k, or its group if g, at specialized arguments (S.Item)
  Own.item{k: U32, g: Bool, cols: T.Term}
  Own.term{t: T.Term}

# the store; the number that each name has there, the name of each number, and the next number
type Bld is Type:
  Bld{s: S.St, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32}

# fed: the names whose defs are in the store. It has room for 2^rows terms and 2^(rows - 2) names; g: the last stamp
# of a question
type Open is Type:
  Open.no{}
  Open.on{b: Bld, fed: Tr.Tree<Maybe<&2, Bool>>, rows: U32, g: U32}

# ds: the defs that are out, or going out; os: what their names stand for
type Ses is Type:
  Ses{ds: Tr.Tree<Maybe<&2, Dfn>>, os: Tr.Tree<Maybe<&2, Own>>, b: Open}

def Ses.first() -> Ses:
  Ses{Tr.Tree.none{}, Tr.Tree.none{}, Open.no{}}

def Ses.drop_defs(v: Ses) -> Ses:
  match v:
    case Ses{_, os, _}:
      Ses{Tr.Tree.none{}, os, Open.no{}}

# the store has nothing of the def k any more: it goes in again when a question reads it
def Open.forget(b: Open, k: U32) -> Open:
  match b:
    case Open.no{}:
      Open.no{}
    case Open.on{b, fed, rows, g}:
      Open.on{b, Tr.Tree.add(~Bool, fed, k, False{}), rows, g}

def Ses.def(+k: U32, d: Dfn, v: Ses) -> Ses:
  match v:
    case Ses{ds, os, b}:
      Ses{Tr.Tree.add(~Dfn, ds, k, d), os, Open.forget(b, k)}

def Ses.own(k: U32, o: Own, v: Ses) -> Ses:
  match v:
    case Ses{ds, os, b}:
      Ses{ds, Tr.Tree.add(~Own, os, k, o), b}

def Ses.owned(+k: U32, v: Ses) -> Ses & Maybe<&2, Own>:
  match v:
    case Ses{ds, +os, b}:
      (Ses{ds, os, b}, Tr.Tree.get(~Own, os, k))

# Names
# -----

def Bld.of(r: S.St & U32) -> Bld:
  (s, _) = r
  Bld{s, Tr.Tree.none{}, Tr.Tree.none{}, 1}

def Bld.then(r: Bld & U32, f: U32 -> Bld -> Bld & U32) -> Bld & U32:
  (b, x) = r
  f(x)(b)

def Bld.b(r: Bld & U32) -> Bld:
  (b, _) = r
  b

def Bld.made(r: S.St & U32, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Bld & U32:
  (s, x) = r
  (Bld{s, nk, kn, next}, x)

def Bld.mk(b: Bld, f: S.St -> S.St & U32) -> Bld & U32:
  match b:
    case Bld{s, nk, kn, next}:
      Bld.made(f(s), nk, kn, next)

def Bld.known(m: Maybe<&2, U32>, s: S.St, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, +next: U32, +k: U32) -> Bld & U32:
  match m:
    case Some{i}:
      (Bld{s, nk, kn, next}, i)
    case None{}:
      (Bld{s, Tr.Tree.add(~U32, nk, k, next), Tr.Tree.add(~U32, kn, next, k), U32.inc(next)}, next)

# the number of the name k in the store
def Bld.name(b: Bld, +k: U32) -> Bld & U32:
  match b:
    case Bld{s, +nk, kn, next}:
      Bld.known(Tr.Tree.get(~U32, nk, k), s, nk, kn, next, k)

def Bld.names(ks: List<&2, U32>, b: Bld) -> Bld:
  match ks:
    case Nil{}:
      b
    case Con{k, r}:
      Bld.names(r, Bld.b(Bld.name(b, k)))

# the solver has a rule for each of these names, and gives them the numbers 1 to 6 (src/Solver/Core/known.bend)
def Bld.new(rows: U32) -> Bld:
  +n = U32.to_nat(rows)
  Bld.names([X.K.q0, X.K.q1, X.K.q2, X.K.unit, X.K.Succ, X.K.Zero], Bld.of(So.St.first(So.St.new(n, n, Nat.sub(n, 2n), 100))))

# Terms
# -----

def Quan.num(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

# the variable that has at binders around it, or a free one of the level l
def Level.ref(at: Maybe<&2, U32>, l: U32, d: U32) -> U32:
  match at:
    case Some{at}:
      S.Ref.var(U32.sub(U32.sub(d, 1), at))
    case None{}:
      S.Ref.free(l)

def Labels.put(ks: List<&2, U32>, b: Bld) -> Bld & U32:
  match ks:
    case Nil{}:
      (b, 0)
    case Con{k, r}:
      Bld.then(Labels.put(r, b), t => b => Bld.then(Bld.name(b, k), i => b => Bld.mk(b, s => S.Mk(s, 24, 0, i, t, 0, 0))))

# e: how many binders are around the one of a level, d: how many are around t. A level that is not there is free
def Ker.put(t: Kr.Ker, +e: Tr.Tree<Maybe<&2, U32>>, +d: U32, b: Bld) -> Bld & U32:
  match t:
    case Kr.Ker.use{_, x}:
      Ker.put(x, e, d, b)
    case Kr.Ker.var{+l}:
      (b, Level.ref(Tr.Tree.get(~U32, e, l), l, d))
    case Kr.Ker.ref{k}:
      Bld.then(Bld.name(b, k), i => b => (b, S.Ref.ref(i)))
    case Kr.Ker.ann{x, A}:
      Bld.then(Ker.put(x, e, d, b), x => b => Bld.then(Ker.put(A, e, d, b), A => b => Bld.mk(b, s => S.Mk.two(s, S.K.ANN(), 0, x, A, 0))))
    case Kr.Ker.let{q, l, v, f}:
      Bld.then(Ker.put(v, e, d, b), v => b => Bld.then(Ker.put(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), b), f => b => Bld.mk(b, s => S.Mk.two(s, 6, Quan.num(q), v, f, 1))))
    case Kr.Ker.typ{q}:
      Bld.then(Ker.put(q, e, d, b), q => b => Bld.mk(b, s => S.Mk.one(s, S.K.TYP(), 0, q, 0)))
    case Kr.Ker.min{x, y}:
      Bld.then(Ker.put(x, e, d, b), x => b => Bld.then(Ker.put(y, e, d, b), y => b => Bld.mk(b, s => S.Mk.two(s, S.K.MIN(), 0, x, y, 0))))
    case Kr.Ker.all{q, l, A, B}:
      Bld.then(Ker.put(A, e, d, b), A => b => Bld.then(Ker.put(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), b), +B => b => Bld.mk(b, s => S.Mk.two(s, S.K.ALL(), R.Bound.mask(Quan.num(q), B), A, B, 1))))
    case Kr.Ker.sig{q, l, A, B}:
      Bld.then(Ker.put(A, e, d, b), A => b => Bld.then(Ker.put(B, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), b), +B => b => Bld.mk(b, s => S.Mk.two(s, S.K.SIG(), R.Bound.mask(Quan.num(q), B), A, B, 1))))
    case Kr.Ker.lam{q, l, f}:
      Bld.then(Ker.put(f, Tr.Tree.add(~U32, e, l, d), U32.add(d, 1), b), f => b => Bld.mk(b, s => S.Mk.one(s, S.K.LAM(), Quan.num(q), f, 1)))
    case Kr.Ker.app{q, f, x}:
      Bld.then(Ker.put(f, e, d, b), f => b => Bld.then(Ker.put(x, e, d, b), x => b => Bld.mk(b, s => S.Mk.app(s, Quan.num(q), f, x))))
    case Kr.Ker.tup{q, x, y}:
      Bld.then(Ker.put(x, e, d, b), x => b => Bld.then(Ker.put(y, e, d, b), y => b => Bld.mk(b, s => S.Mk.tup(s, Quan.num(q), x, y))))
    case Kr.Ker.prj{h}:
      Bld.then(Ker.put(h, e, d, b), h => b => Bld.mk(b, s => S.Mk.one(s, S.K.PRJ(), 0, h, 0)))
    case Kr.Ker.enu{ks}:
      Bld.then(Labels.put(ks, b), t => b => (b, S.Labels.enum(t)))
    case Kr.Ker.lab{k}:
      Bld.then(Bld.name(b, k), i => b => (b, S.Ref.lab(i)))
    case Kr.Ker.mat{k, h, m}:
      Bld.then(Bld.name(b, k), k => b => Bld.then(Ker.put(h, e, d, b), h => b => Bld.then(Ker.put(m, e, d, b), m => b => Bld.mk(b, s => S.Mk.mat(s, k, h, m)))))
    case Kr.Ker.efq{}:
      (b, S.EFQ())
    case Kr.Ker.eql{x, y, A}:
      Bld.then(Ker.put(x, e, d, b), x => b => Bld.then(Ker.put(y, e, d, b), y => b => Bld.then(Ker.put(A, e, d, b), A => b => Bld.mk(b, s => S.Mk.three(s, S.K.EQL(), x, y, A, 0)))))
    case Kr.Ker.rfl{}:
      (b, S.RFL())
    case Kr.Ker.rwt{v, +l, P, f}:
      Bld.then(Ker.put(v, e, d, b), v => b => Bld.then(Ker.put(P, Tr.Tree.add(~U32, Tr.Tree.add(~U32, e, l, d), U32.add(l, 1), U32.add(d, 1)), U32.add(d, 2), b),
        P => b => Bld.then(Ker.put(f, e, d, b), f => b => Bld.mk(b, s => S.Mk.three(s, S.K.RWT(), v, P, f, 2)))))

# Defs
# ----

def Body.put(v: Maybe<&2, Pk.Ker()>, b: Bld) -> Bld & U32:
  match v:
    case Some{v}:
      Ker.put(Pk.Ker.unpack(v), Tr.Tree.none{}, 0, b)
    case None{}:
      (b, S.EFQ())

def St.def(s: S.St, k: U32, A: U32, v: U32, o: Bool) -> S.St & U32:
  (R.Def.store(s, k, S.Def{1, A, v, Bool.pick(U32, o, 1, 0)}), 0)

def Dfn.put(k: U32, d: Dfn, b: Bld) -> Bld:
  match d:
    case Dfn{A, +v, o}:
      Bld.b(Bld.then(Bld.name(b, k), i => b => Bld.then(Ker.put(Pk.Ker.unpack(A), Tr.Tree.none{}, 0, b), A => b => Bld.then(Body.put(v, b),
        w => b => Bld.mk(b, s => St.def(s, i, A, w, Bool.or(o, Maybe.is_none(&2, Pk.Ker(), v))))))))

# From a term of the store
# ------------------------

def Ker.then(r: S.St & Kr.Ker, f: Kr.Ker -> S.St -> S.St & Kr.Ker) -> S.St & Kr.Ker:
  (s, o) = r
  f(o)(s)

def Quan.at(m: U32) -> Bk.Quan:
  +q = S.Quan.of(m)
  Bool.pick(Bk.Quan, U32.is_zero(q), Bk.Quan.Q0{}, Bool.pick(Bk.Quan, U32.is_eq(q, 1), Bk.Quan.Q1{}, Bk.Quan.Q2{}))

def Name.get(kn: Tr.Tree<Maybe<&2, U32>>, k: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, kn, k), X.K.none)

def Level.get(vs: List<&2, U32>, i: Nat) -> U32:
  match vs i:
    case Con{l, _} 0n:
      l
    case Con{_, r} 1n+i:
      Level.get(r, i)
    case Nil{} _:
      0

def Suc.out(n: Nat, o: Kr.Ker) -> Kr.Ker:
  match n:
    case 0n:
      o
    case 1n+n:
      Suc.out(n, Kr.Ker.tuple([Kr.Ker.Arg.of{Bk.Quan.Q1{}, Kr.Ker.lab{X.K.Succ}}, Kr.Ker.Arg.of{Bk.Quan.Q1{}, o}]))

# the enum of the labels ks and those from v on, unless this is the end
def Labels.out(n: Nat, end: Bool, v: S.View, ks: List<&2, U32>, +kn: Tr.Tree<Maybe<&2, U32>>) -> S.St & Kr.Ker:
  match n end v:
    case 1n+p False{} S.View{s, _, j, +t, _}:
      Labels.out(p, U32.is_zero(S.Ref.at(t)), S.Row.view(s, t), Con{Name.get(kn, j), ks}, kn)
    case _ _ S.View{s, _, _, _, _}:
      (s, Kr.Ker.enu{List.reverse(&2, U32, ks)})

# a term of the store: a small one, or one that has parts
type Look is Type:
  Look.leaf{s: S.St, o: Kr.Ker}
  Look.row{k: Nat, v: S.View}

def Look.if(over: Bool, k: Nat, s: S.St, +t: U32, vs: List<&2, U32>, kn: Tr.Tree<Maybe<&2, U32>>) -> Look:
  match over k:
    case True{} _:
      Look.leaf{s, Kr.Ker.efq{}}
    case False{} 3n:
      Look.leaf{s, Kr.Ker.ref{Name.get(kn, S.Ref.at(t))}}
    case False{} 12n:
      Look.leaf{s, Kr.Ker.efq{}}
    case False{} 15n:
      Look.leaf{s, Kr.Ker.lab{Name.get(kn, S.Ref.at(t))}}
    case False{} 16n:
      Look.leaf{s, Kr.Ker.var{S.Ref.at(t)}}
    case False{} 22n:
      Look.leaf{s, Kr.Ker.rfl{}}
    case False{} 23n:
      Look.leaf{s, Kr.Ker.var{Level.get(vs, U32.to_nat(S.Ref.at(t)))}}
    case False{} k:
      Look.row{k, S.Row.view(s, t)}

# a step bounds the size too: a term of the store shares its parts
def Look.tick(r: S.St & Bool, +t: U32, vs: List<&2, U32>, kn: Tr.Tree<Maybe<&2, U32>>) -> Look:
  (s, over) = r
  Look.if(over, U32.to_nat(S.Ref.kind(t)), s, t, vs, kn)

def Look.of(s: S.St, t: U32, vs: List<&2, U32>, kn: Tr.Tree<Maybe<&2, U32>>) -> Look:
  Look.tick(S.St.tick(s), t, vs, kn)

# a term of the store, as one of the emission. vs: the levels of the binders around it, the innermost first; l: the
# level of the next one
def Ker.out(n: Nat, w: Look, +vs: List<&2, U32>, +l: U32, +kn: Tr.Tree<Maybe<&2, U32>>) -> S.St & Kr.Ker:
  match n w:
    case _ Look.leaf{s, o}:
      (s, o)
    case 0n Look.row{_, S.View{s, _, _, _, _}}:
      (S.St.halt(s), Kr.Ker.efq{})
    case 1n++p Look.row{1n, S.View{s, m, a, +b, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), f => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), x => s => (s, Kr.Ker.app{Quan.at(m), f, x})))
    case 1n++p Look.row{2n, S.View{s, m, a, +b, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), f => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), x => s => (s, Kr.Ker.app{Quan.at(m), f, x})))
    case 1n+_ Look.row{4n, S.View{s, _, a, _, _}}:
      (s, Kr.Ker.var{a})
    case 1n++p Look.row{5n, S.View{s, _, a, +b, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), x => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), A => s => (s, Kr.Ker.ann{x, A})))
    case 1n++p Look.row{8n, S.View{s, _, a, +b, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), x => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), y => s => (s, Kr.Ker.min{x, y})))
    case 1n++p Look.row{9n, S.View{s, m, a, _, _}}:
      +ws = {Con{l, vs} : List<&2, U32>}
      Ker.then(Ker.out(p, Look.of(s, a, ws, kn), ws, U32.add(l, 1), kn), f => s => (s, Kr.Ker.lam{Quan.at(m), l, f}))
    case 1n++p Look.row{13n, S.View{s, m, a, +b, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), x => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), y => s => (s, Kr.Ker.tup{Quan.at(m), x, y})))
    case 1n++p Look.row{14n, S.View{s, _, n, b, _}}:
      Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn), x => s => (s, Suc.out(U32.to_nat(n), x)))
    case 1n++p Look.row{17n, S.View{s, m, a, +b, _}}:
      +ws = {Con{l, vs} : List<&2, U32>}
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), A => s => Ker.then(Ker.out(p, Look.of(s, b, ws, kn), ws, U32.add(l, 1), kn), B => s => (s, Kr.Ker.all{Quan.at(m), l, A, B})))
    case 1n++p Look.row{19n, S.View{s, _, a, _, _}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), q => s => (s, Kr.Ker.typ{q}))
    case 1n+p Look.row{20n, S.View{s, m, a, b, c}}:
      Labels.out(p, False{}, S.View{s, m, a, b, c}, Nil{}, kn)
    case 1n++p Look.row{21n, S.View{s, _, a, +b, +c}}:
      Ker.then(Ker.out(p, Look.of(s, a, vs, kn), vs, l, kn), x => s => Ker.then(Ker.out(p, Look.of(s, b, vs, kn), vs, l, kn),
        y => s => Ker.then(Ker.out(p, Look.of(s, c, vs, kn), vs, l, kn), A => s => (s, Kr.Ker.eql{x, y, A}))))
    # the source has no such type (types.bend)
    case 1n+_ Look.row{_, S.View{s, _, _, _, _}}:
      (s, Kr.Ker.efq{})

# Questions
# ---------

# the head of a call: a def, or a term of this type. fits: no call; whether v can be the body of a def of the type A.
# open: there opaque defs unfold
type Hd is Data:
  Hd.ref{k: U32}
  Hd.type{A: Kr.Ker}
  Hd.fits{v: Kr.Ker, A: Kr.Ker, open: Bool}

# the type t with the values e: 0 when there is none
type Asked is Type:
  Asked{b: Bld, t: U32, e: List<&2, U32>}

def Asked.of(g: Ch.Got, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Asked:
  match g:
    case Ch.Got{s, t, e}:
      Asked{Bld{s, nk, kn, next}, t, e}

def Def.asked(r: Bld & U32) -> Asked:
  (Bld{s, nk, kn, next}, i) = r
  Asked.of(Ch.Job.run(1n, Ch.Infer.def(E.Def.type(s, i))), nk, kn, next)

def Type.asked(r: Bld & U32) -> Asked:
  (b, A) = r
  Asked{b, A, Nil{}}

# all the solver says of a def (So.Def.check), but no def is after this one: each one in the store has the place 1
def Mark.asked(m: So.Mark, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Asked:
  match m:
    case So.Mark{s, _, b}:
      Asked{Bld{s, nk, kn, next}, Bool.pick(U32, U32.is_eq(b, 49), S.T1(), 0), Nil{}}

def Fits.asked(r: Bld & U32, v: U32, rows: Nat) -> Asked:
  (Bld{s, nk, kn, next}, A) = r
  Mark.asked(So.Def.mark(True{}, s, Array.new(U32, So.Places.near(rows, 18n), 0), 2, A, v), nk, kn, next)

def Fits.type(r: Bld & U32, A: Kr.Ker, rows: Nat) -> Asked:
  (b, v) = r
  Fits.asked(Ker.put(A, Tr.Tree.none{}, 0, b), v, rows)

def Hd.asked(h: Hd, b: Bld, rows: U32) -> Asked:
  match h:
    case Hd.ref{k}:
      Def.asked(Bld.name(b, k))
    case Hd.type{A}:
      Type.asked(Ker.put(A, Tr.Tree.none{}, 0, b))
    case Hd.fits{v, A, _}:
      Fits.type(Ker.put(v, Tr.Tree.none{}, 0, b), A, U32.to_nat(rows))

def Arg.named(r: Bld & U32, d: U32, p: U32, +e: List<&2, U32>) -> Asked:
  (Bld{s, nk, kn, next}, x) = r
  Asked.of(Ch.Arg.type(Ch.Arg.value((s, x), d, e), p, e), nk, kn, next)

# the type of a call on x, after the rule for its function. The type needs the argument only when it names it
def Arg.asked(j: Ch.Job, x: Kr.Ker, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Asked:
  match j:
    case Ch.Job.arg{s, _, _, True{}, d, p, e}:
      Arg.named(Ker.put(x, Tr.Tree.none{}, 0, Bld{s, nk, kn, next}), d, p, e)
    case Ch.Job.arg{s, _, _, False{}, _, p, e}:
      Asked{Bld{s, nk, kn, next}, p, Con{S.RFL(), e}}
    case j:
      Asked.of(Ch.Job.run(1n, j), nk, kn, next)

def Args.asked(xs: List<&2, Kr.Ker.Arg>, a: Asked) -> Asked:
  match xs a:
    case Nil{} a:
      a
    case Con{_, _} Asked{b, 0, e}:
      Asked{b, 0, e}
    case Con{Kr.Ker.Arg.of{q, x}, r} Asked{Bld{s, nk, kn, next}, t, e}:
      Args.asked(r, Arg.asked(Ch.Call.next(Ch.Got{s, t, e}, Ch.Cx{0, Nil{}, Nil{}}, Quan.num(q), 0), x, nk, kn, next))

type Told is Type:
  Told{b: Bld, o: Maybe<&2, Kr.Ker>}

def Told.ker(r: S.St & Kr.Ker, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Told:
  (s, o) = r
  Told{Bld{s, nk, kn, next}, Some{o}}

def Told.inst(r: S.St & U32, l: U32, nk: Tr.Tree<Maybe<&2, U32>>, +kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Told:
  (s, t) = r
  Told.ker(Ker.out(1000000n, Look.of(s, t, Nil{}, kn), Nil{}, l, kn), nk, kn, next)

# l: a level above those of the call
def Told.of(a: Asked, l: U32) -> Told:
  match a:
    case Asked{b, 0, _}:
      Told{b, None{}}
    case Asked{Bld{s, nk, kn, next}, t, e}:
      Told.inst(E.Inst.of(s, t, e), l, nk, kn, next)

# The store between questions
# ---------------------------
#
# Between two questions the store takes defs, as the solver's store does while it reads a book. Then the finder of the
# book is the one that St has. For a question they change places, and after it all that the question made is gone.

def Rows.cap(rows: U32) -> U32:
  U32.shln(1, U32.to_nat(rows))

# no fact of all defs (Solver/Core/eval.bend, Facts) is kept or read: more defs come in between the questions
def World.quiet(w: S.World) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, _, open}:
      S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, 0, open}

# as many steps as there is room for terms
def St.room(s: S.St, rows: U32) -> S.St:
  match s:
    case S.St{rs, _, S.Stay{heads, mask, weak, +n, g, new, w}}:
      S.St{rs, U32.sub(U32.sub(Rows.cap(rows), n), 1), S.Stay{heads, mask, weak, n, g, new, World.quiet(w)}}

def St.stamp(s: S.St, g: U32) -> S.St & U32:
  match s:
    case S.St{rs, +left, S.Stay{heads, mask, weak, n, _, new, w}}:
      (S.St{rs, left, S.Stay{heads, mask, weak, n, g, new, w}}, left)

# open: opaque defs unfold
def St.begin(r: S.St & U32, open: Bool) -> S.St:
  (s, left) = r
  So.St.begin(s, open, left)

def Hd.is_open(h: Hd) -> Bool:
  match h:
    case Hd.fits{_, _, open}:
      open
    case _:
      False{}

# The book can grow after every question. Freeze with no spare rows so the solver reserves
# no arena between the book and the temporary terms. St.room then gives the question its fuel.
def St.freeze(s: S.St) -> S.St:
  match s:
    case S.St{rs, _, stay}:
      So.St.freeze(S.St{rs, 0, stay})

def Bld.begin(b: Bld, rows: U32, g: U32, open: Bool) -> Bld:
  match b:
    case Bld{s, nk, kn, next}:
      Bld{St.begin(St.stamp(St.room(St.freeze(s), rows), g), open), nk, kn, next}

type Log is Type:
  Log{log: Array<U32>, ks: List<&2, U32>}

def Log.add(r: Array<U32> & U32, ks: List<&2, U32>, +kn: Tr.Tree<Maybe<&2, U32>>) -> Log:
  (log, k) = r
  Log{log, Con{Name.get(kn, U32.shr(k)), ks}}

# the names of the first n defs of the log
def Log.go(n: Nat, r: Log, +kn: Tr.Tree<Maybe<&2, U32>>) -> Log:
  match n r:
    case 0n r:
      r
    case 1n++p Log{log, ks}:
      Log.go(p, Log.add(Array.get(U32, log, U32.from_nat(p)), ks, kn), kn)

# the store after a question. out: it had no more steps, or no more names; g: its stamp; ks: the defs that it read
type Past is Type:
  Past{b: Bld, out: Bool, g: U32, ks: List<&2, U32>}

def Past.log(r: Log, rs: Array<S.Row>, heads: Array<S.Head>, +bm: U32, weak: Array<S.Weak>, +mark: U32, g: U32, out: Bool,
  book: Array<S.Head>, defs: Array<S.Def>, same: Array<S.Same>, seen: Array<U32>, turn: U32, nk: Tr.Tree<Maybe<&2, U32>>, kn: Tr.Tree<Maybe<&2, U32>>, next: U32) -> Past:
  match r:
    case Log{log, ks}:
      Past{Bld{S.St{rs, 0, S.Stay{book, bm, weak, mark, 1, 0, S.World{heads, bm, defs, same, seen, log, 0, turn, mark, mark, 0, False{}}}}, nk, kn, next}, out, g, ks}

def Past.of(b: Bld, rows: U32) -> Past:
  match b:
    case Bld{S.St{rs, left, S.Stay{heads, _, weak, _, g, _, S.World{book, bm, defs, same, seen, log, logged, turn, mark, _, _, _}}}, nk, +kn, +next}:
      Past.log(Log.go(U32.to_nat(logged), Log{log, Nil{}}, kn), rs, heads, bm, weak, mark, g, Bool.or(U32.is_zero(left), U32.is_ge(next, Rows.cap(U32.sub(rows, 2)))),
        book, defs, same, seen, turn, nk, kn, next)

# the store after defs went in. more: there were new ones
type Fed is Type:
  Fed{b: Bld, fed: Tr.Tree<Maybe<&2, Bool>>, more: Bool}

def Fed.put(m: Maybe<&2, Dfn>, +k: U32, f: Fed) -> Fed:
  match m f:
    case Some{d} Fed{b, fed, _}:
      Fed{Dfn.put(k, d, b), Tr.Tree.add(~Bool, fed, k, True{}), True{}}
    case None{} f:
      f

def Fed.if(old: Bool, +k: U32, ds: Tr.Tree<Maybe<&2, Dfn>>, f: Fed) -> Fed:
  match old:
    case True{}:
      f
    case False{}:
      Fed.put(Tr.Tree.get(~Dfn, ds, k), k, f)

def Fed.go(ks: List<&2, U32>, +ds: Tr.Tree<Maybe<&2, Dfn>>, f: Fed) -> Fed:
  match ks f:
    case Nil{} f:
      f
    case Con{+k, r} Fed{b, +fed, more}:
      Fed.go(r, ds, Fed.if(Maybe.default(&2, Bool, Tr.Tree.get(~Bool, fed, k), False{}), k, ds, Fed{b, fed, more}))

def Bld.room(b: Bld, rows: U32) -> Bld:
  match b:
    case Bld{s, nk, kn, next}:
      Bld{St.room(s, rows), nk, kn, next}

def Bld.is_out(b: Bld, rows: U32) -> Bld & Bool:
  match b:
    case Bld{S.St{rs, +left, S.Stay{heads, mask, weak, n, g, new, w}}, nk, kn, +next}:
      (Bld{S.St{rs, left, S.Stay{heads, mask, weak, n, g, new, w}}, nk, kn, next}, Bool.or(U32.is_zero(left), U32.is_ge(next, Rows.cap(U32.sub(rows, 2)))))

# what a try of a question leaves. again: it goes again, with more defs or with a larger store
type Try is Type:
  Try{b: Open, o: Maybe<&2, Kr.Ker>, again: Bool}

def Rows.MOST() -> U32:
  25

# a store with more room, and no def yet
def Try.grow(+rows: U32) -> Try:
  +more = U32.add(rows, 2)
  Try{Open.on{Bld.new(more), Tr.Tree.none{}, more, 2}, None{}, True{}}

def Try.fed.if(grow: Bool, b: Bld, fed: Tr.Tree<Maybe<&2, Bool>>, more: Bool, rows: U32, g: U32) -> Try:
  match grow:
    case True{}:
      Try.grow(rows)
    case False{}:
      Try{Open.on{b, fed, rows, g}, None{}, more}

def Try.fed.at(r: Bld & Bool, fed: Tr.Tree<Maybe<&2, Bool>>, more: Bool, +rows: U32, g: U32) -> Try:
  (b, out) = r
  Try.fed.if(Bool.and(out, U32.is_lt(rows, Rows.MOST)), b, fed, more, rows, g)

def Try.fed(f: Fed, +rows: U32, g: U32) -> Try:
  match f:
    case Fed{b, fed, more}:
      Try.fed.at(Bld.is_out(b, rows), fed, more, rows, g)

def Try.end(out: Bool, may: Bool, o: Maybe<&2, Kr.Ker>, b: Bld, ks: List<&2, U32>, ds: Tr.Tree<Maybe<&2, Dfn>>, fed: Tr.Tree<Maybe<&2, Bool>>, +rows: U32, g: U32) -> Try:
  match out may o:
    case True{} True{} _:
      Try.grow(rows)
    case True{} False{} _:
      Try{Open.on{b, fed, rows, g}, None{}, False{}}
    case False{} _ Some{o}:
      Try{Open.on{b, fed, rows, g}, Some{o}, False{}}
    case False{} _ None{}:
      Try.fed(Fed.go(ks, ds, Fed{Bld.room(b, rows), fed, False{}}), rows, g)

def Try.past(p: Past, o: Maybe<&2, Kr.Ker>, ds: Tr.Tree<Maybe<&2, Dfn>>, fed: Tr.Tree<Maybe<&2, Bool>>, +rows: U32) -> Try:
  match p:
    case Past{b, out, g, ks}:
      Try.end(out, U32.is_lt(rows, Rows.MOST), o, b, ks, ds, fed, rows, g)

def Try.told(t: Told, ds: Tr.Tree<Maybe<&2, Dfn>>, fed: Tr.Tree<Maybe<&2, Bool>>, +rows: U32) -> Try:
  match t:
    case Told{b, o}:
      Try.past(Past.of(b, rows), o, ds, fed, rows)

def Open.try(b: Open, +h: Hd, xs: List<&2, Kr.Ker.Arg>, l: U32, ds: Tr.Tree<Maybe<&2, Dfn>>) -> Try:
  match b:
    case Open.no{}:
      Try{Open.on{Bld.new(13), Tr.Tree.none{}, 13, 2}, None{}, True{}}
    case Open.on{b, fed, +rows, g}:
      Try.told(Told.of(Args.asked(xs, Hd.asked(h, Bld.begin(b, rows, g, Hd.is_open(h)), rows)), l), ds, fed, rows)

def Try.go(n: Nat, t: Try, +h: Hd, +xs: List<&2, Kr.Ker.Arg>, +l: U32, +ds: Tr.Tree<Maybe<&2, Dfn>>) -> Open & Maybe<&2, Kr.Ker>:
  match n t:
    case 1n+p Try{b, _, True{}}:
      Try.go(p, Open.try(b, h, xs, l, ds), h, xs, l, ds)
    case _ Try{b, o, _}:
      (b, o)

def Ses.asked(r: Open & Maybe<&2, Kr.Ker>, ds: Tr.Tree<Maybe<&2, Dfn>>, os: Tr.Tree<Maybe<&2, Own>>) -> Ses & Maybe<&2, Kr.Ker>:
  (b, o) = r
  (Ses{ds, os, b}, o)

# the type of the call of h on xs, if the solver finds one. l: a level above those of the call
def Ses.ask(h: Hd, xs: List<&2, Kr.Ker.Arg>, l: U32, v: Ses) -> Ses & Maybe<&2, Kr.Ker>:
  match v:
    case Ses{+ds, os, b}:
      Ses.asked(Try.go(1000000n, Try{b, None{}, True{}}, h, xs, l, ds), ds, os)
