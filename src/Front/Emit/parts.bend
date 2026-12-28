import Base
import ../Term/impl.bend as T
import ../Term/lit.bend as L
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ./state.bend as S
import ./data.bend as C
import ./kernel.bend as Kr
import ./scope.bend as Sc
import ./eta.bend as Et
import ./model.bend as M
import ./items.bend as I

# Parts of the emission
# =====================
#
# What impl.bend uses that emits nothing itself.

# a chain of pairs that is being split: the fields that are left, and the variables that its match binds again
# after them. two: they are fields of a + value, so the source copies them
type Chain is Data:
  Chain{n: Nat, cv: List<&2, U32>, two: Bool}
  # the field of a Succ: a match on it takes the unit after it first, so that no arm of that match takes it
  Chain.succ{cv: List<&2, U32>, two: Bool}
  # the field of a Succ that a match took alone, with the unit after it gone: it splits no pair
  Chain.held{two: Bool}

# an argument: its quantity, its type, and its value when its parameter is specialized. Then x is a closed term, as the source has it
type Pass is Data:
  Pass{q: T.Quan, x: T.Term, A: T.Term, v: Maybe<&2, T.Term>}

type Bound is Data:
  # a let of the kernel: j is its place among the lets of the source
  Bound{q: T.Quan, l: U32, v: Kr.Ker, j: U32}
  # a + let of the source that the kernel does not have (Ker.spent)
  Bound.spent{v: Kr.Ker}

# the levels of the live arguments of the calls of k in a kernel, as Self.levels gives them
type Selfs is Data:
  Selfs{k: U32, ls: List<&2, U32>}

type Res is Data:
  # c: the Selfs of o, when they are known
  Res.ker{o: Kr.Ker, c: Maybe<&2, Selfs>}
  Res.name{n: U32}
  Res.args{xs: List<&2, Kr.Ker.Arg>}
  # a telescope that is open: its binders, its arguments and what is left of its type
  Res.tele{s: Sc.Scope, ps: List<&2, Kr.Ker.Bin>, xs: T.Term, A: T.Term}
  Res.lets{s: Sc.Scope, bs: List<&2, Bound>}
  Res.type{A: Maybe<&2, T.Term>}

def Res.o(r: Res) -> Kr.Ker:
  match r:
    case Res.ker{o, _}:
      o
    case _:
      Kr.Ker.efq{}

def Res.n(r: Res) -> U32:
  match r:
    case Res.name{n}:
      n
    case _:
      0

def Res.as(r: Res) -> List<&2, Kr.Ker.Arg>:
  match r:
    case Res.args{xs}:
      xs
    case _:
      Nil{}

def Res.s(r: Res) -> Sc.Scope:
  match r:
    case Res.tele{s, _, _, _}:
      s
    case Res.lets{s, _}:
      s
    case _:
      Sc.Scope.first

def Res.ps(r: Res) -> List<&2, Kr.Ker.Bin>:
  match r:
    case Res.tele{_, ps, _, _}:
      ps
    case _:
      Nil{}

def Res.xs(r: Res) -> T.Term:
  match r:
    case Res.tele{_, _, xs, _}:
      xs
    case _:
      T.End{}

def Res.A(r: Res) -> T.Term:
  match r:
    case Res.tele{_, _, _, A}:
      A
    case _:
      T.End{}

def Res.T(r: Res) -> Maybe<&2, T.Term>:
  match r:
    case Res.type{A}:
      A
    case _:
      None{}

def Res.bs(r: Res) -> List<&2, Bound>:
  match r:
    case Res.lets{_, bs}:
      bs
    case _:
      Nil{}

def ker(o: Kr.Ker) -> S.C(Res):
  S.C.pure(Res, Res.ker{o, None{}})

def got(m: S.C(Res)) -> S.C(Kr.Ker):
  S.C.bind(Res, Kr.Ker, m, r => S.C.pure(Kr.Ker, Res.o(r)))

def out(why: String) -> S.C(Res):
  S.C.out(Res, why)

def Opt.of(-A: Data, m: Maybe<&2, A>, some: A -> S.C(Res), none: Unit -> S.C(Res)) -> S.C(Res):
  match m:
    case Some{a}:
      some(a)
    case None{}:
      none(Unit{})

# Heads
# -----

type Head is Data:
  Head.item{k: U32}
  # v: the ~ argument that it is, or Nul
  Head.ker{o: Kr.Ker, v: T.Term}

# what is at a place of a tree
type Node is Data:
  # two: its variable is a + one
  Node.lam{two: Bool, i: U32, e: T.Term, f: T.Term}
  Node.match{}
  Node.leaf{}

def Node.of(t: T.Term) -> Node:
  match t:
    case T.Lam{q, i, e, f}:
      Node.lam{Bool.not(T.Quan.is_eq(q, T.Q1{})), i, e, f}
    case T.Mat{_, _, _}:
      Node.match{}
    case T.Efq{}:
      Node.match{}
    case _:
      Node.leaf{}

# the first column, when it is specialized
def Cols.first(cols: T.Term, fs: List<&2, Chain>) -> Maybe<&2, T.Term>:
  match cols fs:
    case T.Arg{T.Nul{}, _} Nil{}:
      None{}
    case T.Arg{v, _} Nil{}:
      Some{v}
    case _ _:
      None{}

def Cols.rest(cols: T.Term) -> T.Term:
  match cols:
    case T.Arg{_, r}:
      r
    case _:
      T.End{}

def Cols.head(cols: T.Term) -> Maybe<&2, T.Term>:
  Cols.first(cols, Nil{})

def Fun.opt(m: Maybe<&2, S.Fun>) -> Maybe<&2, T.Term>:
  Maybe.map(&2, S.Fun, T.Term, f => S.Fun.dom(f), m)

def Fun.quan(m: Maybe<&2, S.Fun>) -> T.Quan:
  Maybe.default(&2, T.Quan, Maybe.map(&2, S.Fun, T.Quan, f => S.Fun.quan(f), m), T.Q1{})

def Fun.result(m: Maybe<&2, S.Fun>, x: T.Term) -> Maybe<&2, T.Term>:
  Maybe.map(&2, S.Fun, T.Term, f => S.Fun.at(f, x), m)

def Chains.next(fs: List<&2, Chain>) -> List<&2, Chain>:
  match fs:
    case Con{Chain{1n+n, cv, two}, r}:
      Con{Chain{n, cv, two}, r}
    case Con{Chain.succ{cv, two}, r}:
      Con{Chain{0n, cv, two}, r}
    case fs:
      fs

# whether the source copies what comes next, which has the quantity q
def Chains.two(fs: List<&2, Chain>, q: T.Quan) -> Bool:
  match fs q:
    case _ T.Q2{}:
      True{}
    case Con{Chain{_, _, two}, _} _:
      two
    case Con{Chain.succ{_, two}, _} _:
      two
    case Con{Chain.held{two}, _} _:
      two
    case _ _:
      False{}

# o, after the split of a field when fs is a chain
def Chains.wrap(fs: List<&2, Chain>, o: Kr.Ker) -> Kr.Ker:
  match fs:
    case Nil{}:
      o
    case Con{Chain.held{_}, _}:
      o
    case _:
      Kr.Ker.prj{o}

# the scope after a column that is not specialized
def Chains.scope(fs: List<&2, Chain>, +s: Sc.Scope) -> Sc.Scope:
  match fs:
    case Nil{}:
      Sc.Scope.with_cols(s, Cols.rest(Sc.Scope.cols(s)))
    case _:
      s

# a refutation: the live variable l is of an empty type. pair: it still has its tag and its fields
def Empty.of(pair: Bool, l: U32) -> Kr.Ker:
  match pair:
    case True{}:
      Kr.Ker.app{T.Q1{}, Kr.Ker.prj{Kr.Ker.efq{}}, Kr.Ker.var{l}}
    case False{}:
      Kr.Ker.app{T.Q1{}, Kr.Ker.efq{}, Kr.Ker.var{l}}

def Fun.empty(m: Maybe<&2, S.Fun>) -> S.C(Bool):
  match m:
    case Some{+f}:
      S.C.if(Bool, T.Quan.is_none(S.Fun.quan(f)), u => S.C.pure(Bool, False{}), u => Sc.C.no_ctr_left(S.Fun.dom(f)))
    case None{}:
      S.C.pure(Bool, False{})

def Scope.refuted(hit: Bool, pair: Bool, l: U32, +s: Sc.Scope) -> Sc.Scope:
  match hit:
    case True{}:
      Sc.Scope.with_empty(s, List.append(&2, Kr.Ker, Sc.Scope.empty(s), [Empty.of(pair, l)]))
    case False{}:
      s

# The arm of a specialized column
# -------------------------------

type Pick is Data:
  Pick{h: T.Term, vs: T.Term}

def Pick.go(n: Nat, m: T.Term, +c: T.Term) -> S.C(Pick):
  match n m c:
    case 1n+p T.Mat{+j, h, m} T.Ctr{+k, xs}:
      S.C.if(Pick, U32.is_eq(j, k), u => S.C.pure(Pick, Pick{h, xs}),
        u => S.C.bind(T.Term, Pick, S.C.strip(m), l => Pick.go(p, l, T.Ctr{k, xs})))
    case _ T.Efq{} _:
      S.C.out(Pick, "a specialized argument that is not a constructor")
    case _ m T.Ctr{k, xs}:
      S.C.pure(Pick, Pick{m, T.Term.args1(T.Ctr{k, xs})})
    case _ _ _:
      S.C.out(Pick, "a specialized argument that is not a constructor")

# the arm of the match t for the constructor v, and what it binds
def Pick.of(t: T.Term, v: T.Term) -> S.C(Pick):
  do S.C<Pick>:
    w : T.Term <- S.C.wnf(v)
    m : T.Term <- S.C.strip(t)
    Pick.go(H.Fuel, m, L.Lit.step(w))

# A λ that copies a value
# -----------------------

def Field.i(+j: U32) -> U32:
  U32.add(4294960000, j)

def Fields.lams(n: Nat, +j: U32, f: T.Term) -> T.Term:
  match n:
    case 0n:
      f
    case 1n+n:
      T.Lam{T.Q1{}, Field.i(j), T.Nul{}, Fields.lams(n, U32.add(j, 1), f)}

def Fields.vars(n: Nat, +j: U32) -> T.Term:
  match n:
    case 0n:
      T.End{}
    case 1n+n:
      T.Arg{T.Var{Field.i(j)}, Fields.vars(n, U32.add(j, 1))}

# whether each of n fields of the constructor type A is Data
def Fields.data(n: Nat, A: T.Term, +s: Sc.Scope) -> S.C(Bool):
  match n:
    case 0n:
      S.C.pure(Bool, True{})
    case 1n+n:
      do S.C<Bool>:
        +f : S.Fun <- S.C.head(A)
        D : T.Term <- S.C.wnf(S.Fun.dom(f))
        k : U32 <- Sc.C.kind(D, s)
        S.C.if(Bool, U32.is_eq(k, 2), u => Fields.data(n, S.Fun.at(f, T.Var{T.Var.none}), s), u => S.C.pure(Bool, False{}))

# a match that builds each constructor of cs again and gives it to the variable B.f; None when a field is not Data
def Copy.arms(cs: List<&2, T.Con>, +xs: T.Term, +s: Sc.Scope) -> S.C(Maybe<&2, T.Term>):
  match cs:
    case Nil{}:
      S.C.pure(Maybe<&2, T.Term>, Some{T.Efq{}})
    case Con{T.Cst{+k, +n, A}, r}:
      do S.C<Maybe<&2, T.Term>>:
        U : T.Term <- S.C.fill(xs, A)
        ok : Bool <- Fields.data(n, U, s)
        S.C.if(Maybe<&2, T.Term>, ok, u => S.C.bind(Maybe<&2, T.Term>, Maybe<&2, T.Term>, Copy.arms(r, xs, s),
          m => S.C.pure(Maybe<&2, T.Term>, Maybe.map(&2, T.Term, T.Term,
            t => T.Mat{k, Fields.lams(n, 0, T.Ap{T.Var{S.B.f}, T.At{T.Ctr{k, Fields.vars(n, 0)}, T.Var{S.B.t}}}), t}, m))),
          u => S.C.pure(Maybe<&2, T.Term>, None{}))

def Copy.need(m: Maybe<&2, T.Term>) -> S.C(T.Term):
  match m:
    case Some{t}:
      S.C.pure(T.Term, t)
    case None{}:
      S.C.out(T.Term, "a λ that uses a variable twice, of a type whose fields are not Data")

# the λ x at the function type f, whose domain is F, as a match that copies its value
def Copy.of(F: T.Term, x: T.Term, +f: S.Fun, +s: Sc.Scope) -> S.C(T.Term):
  match F:
    case T.Adt{+k, +xs, +r}:
      do S.C<T.Term>:
        d : C.Data_ <- C.C.fam(k, r, k)
        m : Maybe<&2, T.Term> <- Copy.arms(C.Fam.cs(d), xs, s)
        Copy.need(Maybe.map(&2, T.Term, T.Term, t => T.At{T.Sus{T.Bnd{S.B.f, x, T.Bnd{S.B.t, T.Adt{k, xs, r}, T.Nul{}}}, t}, S.Fun.term(f)}, m))
    case _:
      Copy.need(None{})

# Riding variables
# ----------------
#
# A variable that both arms of a match use goes into them as an argument.

def Level.has(+us: T.Tab<U32>, l: U32) -> Bool:
  Maybe.is_some(&2, U32, T.Tab.get(U32, us, l))

def Ker.is_level(v: Kr.Ker, l: U32) -> Bool:
  match v:
    case Kr.Ker.var{i}:
      U32.is_eq(i, l)
    case Kr.Ker.use{_, x}:
      Ker.is_level(x, l)
    case _:
      False{}

def Known.is_data(m: Maybe<&2, Sc.Known>, +l: U32, s: Sc.Scope) -> S.C(Bool):
  match m:
    case Some{Sc.Known{o, Some{A}, _, _}}:
      S.C.if(Bool, Ker.is_level(o, l), u => S.C.bind(U32, Bool, Sc.C.kind(A, s), k => S.C.pure(Bool, U32.is_eq(k, 2))), u => S.C.pure(Bool, False{}))
    case _:
      S.C.pure(Bool, False{})

# whether one of n variables of the source, from i on, is the level l and its type is Data
def Level.is_data(n: Nat, +i: U32, +l: U32, +s: Sc.Scope) -> S.C(Bool):
  match n:
    case 0n:
      S.C.pure(Bool, False{})
    case 1n+n:
      S.C.or(Known.is_data(Sc.Scope.known(s, i), l, s), u => Level.is_data(n, U32.add(i, 1), l, s))

def Quan.is_one(m: Maybe<&2, T.Quan>) -> Bool:
  match m:
    case Some{T.Q1{}}:
      True{}
    case _:
      False{}

# those of n levels, from l on, that are used twice, and that no binder may copy
def Ride.first(n: Nat, +l: U32, +us: T.Tab<U32>, +s: Sc.Scope) -> S.C(List<&2, U32>):
  match n:
    case 0n:
      S.C.pure(List<&2, U32>, Nil{})
    case 1n+n:
      do S.C<List<&2, U32>>:
        data : Bool <- S.C.if(Bool, Bool.and(Quan.is_one(Sc.Scope.quan(s, l)), U32.is_gt(Kr.Uses.of(us, l), 1)),
          u => Level.is_data(U32.to_nat(Sc.Scope.d(s)), 0, l, s), u => S.C.pure(Bool, True{}))
        r : List<&2, U32> <- Ride.first(n, U32.add(l, 1), us, s)
        return List.append(&2, U32, Bool.pick(List<&2, U32>, data, Nil{}, [l]), r)

# a default's tag and fields ride together
def Ride.tags(ls: List<&2, U32>, +tags: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      acc
    case Con{+l, r}:
      Ride.tags(r, tags, I.U32s.adds(Bool.pick(List<&2, U32>, C.U32s.has(tags, l), [l, U32.add(l, 1)],
        Bool.pick(List<&2, U32>, Bool.and(Bool.not(U32.is_zero(l)), C.U32s.has(tags, U32.sub(l, 1))), [U32.sub(l, 1), l], [l])), acc))

# the levels that o names
def Levels.of(t: T.Tab<U32>, +at: U32, +by: U32) -> List<&2, U32>:
  match t:
    case T.Tip{}:
      Nil{}
    case T.Bin{m, l, r}:
      List.append(&2, U32, Bool.pick(List<&2, U32>, Maybe.is_some(&2, U32, m), [at], Nil{}),
        List.append(&2, U32, Levels.of(l, U32.add(at, by), U32.add(by, by)), Levels.of(r, U32.add(at, U32.add(by, by)), U32.add(by, by))))

def Ker.levels(o: Kr.Ker) -> List<&2, U32>:
  Levels.of(Kr.Ker.uses(o), 0, 1)

def Levels.any_in(ls: List<&2, U32>, +ks: List<&2, U32>) -> Bool:
  match ls:
    case Nil{}:
      False{}
    case Con{l, r}:
      Bool.or(C.U32s.has(ks, l), Levels.any_in(r, ks))

def Levels.any_used(ls: List<&2, U32>, +us: T.Tab<U32>) -> Bool:
  match ls:
    case Nil{}:
      False{}
    case Con{l, r}:
      Bool.or(Level.has(us, l), Levels.any_used(r, us))

def Levels.without(ls: List<&2, U32>, +ks: List<&2, U32>) -> List<&2, U32>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{+l, r}:
      List.append(&2, U32, Bool.pick(List<&2, U32>, C.U32s.has(ks, l), Nil{}, [l]), Levels.without(r, ks))

def Known.levels(m: Maybe<&2, Sc.Known>) -> List<&2, U32>:
  match m:
    case Some{Sc.Known{o, _, _, _}}:
      Ker.levels(o)
    case None{}:
      Nil{}

def Known.type(m: Maybe<&2, Sc.Known>) -> Maybe<&2, T.Term>:
  match m:
    case Some{Sc.Known{_, A, _, _}}:
      A
    case None{}:
      None{}

def Var.type(x: T.Term, s: Sc.Scope) -> Maybe<&2, T.Term>:
  match x:
    case T.Var{i}:
      Known.type(Sc.Scope.known(s, i))
    case _:
      None{}

# the type that the term x has, when nobody needs to find it: the source wrote it, or x is a variable
def Typed.has(+o: Sc.Typed, s: Sc.Scope) -> Maybe<&2, T.Term>:
  Sc.Maybe.first(Sc.Typed.written(o), Var.type(Sc.Typed.x(o), s))

# whether o is a variable with a type that the source wrote: the kernel needs the variable itself, to see that a
# call takes a smaller argument
def Typed.is_alias(o: Sc.Typed) -> Bool:
  match o:
    case Sc.Typed{T.Var{_}, _, True{}}:
      True{}
    case _:
      False{}

# those of the first n variables of the source that one of the levels vs stands for
def Ride.vars(n: Nat, +vs: List<&2, U32>, +s: Sc.Scope) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n++p:
      +i = U32.from_nat(p)
      List.append(&2, U32, Ride.vars(p, vs, s), Bool.pick(List<&2, U32>, Levels.any_in(Known.levels(Sc.Scope.known(s, i)), vs), [i], Nil{}))

def Ride.typed(A: Maybe<&2, T.Term>, js: List<&2, U32>, d: U32) -> S.C(Bool):
  match A js:
    case Some{A} Con{j, r}:
      S.C.bind(T.Term, Bool, S.C.lower(A, d), t => S.C.pure(Bool, Sc.Term.mentions(t, Sc.Which.some{Con{j, r}})))
    case _ _:
      S.C.pure(Bool, False{})

# vs, with the variable i when it is used and its type names one of them
def Ride.more(+i: U32, +vs: List<&2, U32>, +us: T.Tab<U32>, +s: Sc.Scope) -> S.C(List<&2, U32>):
  +k = Sc.Scope.known(s, i)
  +ls = Levels.without(Known.levels(k), vs)
  do S.C<List<&2, U32>>:
    hit : Bool <- S.C.if(Bool, Levels.any_used(ls, us), u => Ride.typed(Known.type(k), Ride.vars(U32.to_nat(i), vs, s), Sc.Scope.d(s)), u => S.C.pure(Bool, False{}))
    return List.append(&2, U32, vs, Bool.pick(List<&2, U32>, hit, ls, Nil{}))

def Ride.mores(n: Nat, +i: U32, +vs: List<&2, U32>, +us: T.Tab<U32>, +s: Sc.Scope) -> S.C(List<&2, U32>):
  match n:
    case 0n:
      S.C.pure(List<&2, U32>, vs)
    case 1n+n:
      S.C.if(List<&2, U32>, List.is_empty(&2, U32, vs), u => S.C.pure(List<&2, U32>, Nil{}),
        u => S.C.bind(List<&2, U32>, List<&2, U32>, Ride.more(i, vs, us, s), ws => Ride.mores(n, U32.add(i, 1), ws, us, s)))

def U32s.insert(ks: List<&2, U32>, +k: U32) -> List<&2, U32>:
  match ks:
    case Nil{}:
      [k]
    case Con{+j, +r}:
      Bool.pick(List<&2, U32>, U32.is_lt(k, j), Con{k, Con{j, r}}, Con{j, U32s.insert(r, k)})

def U32s.sort(ks: List<&2, U32>) -> List<&2, U32>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, r}:
      U32s.insert(U32s.sort(r), k)

# the levels that ride into the arms of a match with the uses us
def Ride.of(+us: T.Tab<U32>, +s: Sc.Scope) -> S.C(List<&2, U32>):
  do S.C<List<&2, U32>>:
    a : List<&2, U32> <- Ride.first(U32.to_nat(Sc.Scope.D(s)), 0, us, s)
    b : List<&2, U32> <- Ride.mores(U32.to_nat(Sc.Scope.d(s)), 0, Ride.tags(a, Sc.Scope.tags(s), Nil{}), us, s)
    return U32s.sort(b)

def Quan.used(n: U32) -> T.Quan:
  Bool.pick(T.Quan, U32.is_zero(n), T.Q0{}, T.Q1{})

# those of n levels, from l on, that are used, as arguments
def Dry.args(n: Nat, +l: U32, +us: T.Tab<U32>) -> List<&2, Kr.Ker.Arg>:
  match n:
    case 0n:
      Nil{}
    case 1n+n:
      List.append(&2, Kr.Ker.Arg, Bool.pick(List<&2, Kr.Ker.Arg>, Level.has(us, l), [Kr.Ker.Arg.of{Quan.used(Kr.Uses.of(us, l)), Kr.Ker.var{l}}], Nil{}),
        Dry.args(n, U32.add(l, 1), us))

def Ride.args(cv: List<&2, U32>, +s: Sc.Scope) -> List<&2, Kr.Ker.Arg>:
  match cv:
    case Nil{}:
      Nil{}
    case Con{+l, r}:
      Con{Kr.Ker.Arg.of{Maybe.default(&2, T.Quan, Sc.Scope.quan(s, l), T.Q1{}), Kr.Ker.var{l}}, Ride.args(r, s)}

# λt => λf => b, which bind a default's tag and its fields. b uses one of them twice: both copy
def Ker.lams2(q: T.Quan, +l: U32, b: Kr.Ker) -> Kr.Ker:
  +g = Kr.Ker.used(b)
  +us = Kr.Ker.uses(g)
  +r = Kr.Quan.copies(Kr.Quan.copies(q, us, l), us, U32.add(l, 1))
  Kr.Ker.lam{r, l, Kr.Ker.lam{r, U32.add(l, 1), g}}

# o, free if two
def Ker.free_if(two: Bool, o: Kr.Ker) -> Kr.Ker:
  match two:
    case True{}:
      Kr.Ker.free(o)
    case False{}:
      o

# Lets
# ----

def Bounds.wrap(bs: List<&2, Bound>, f: Kr.Ker) -> Kr.Ker:
  match bs:
    case Nil{}:
      f
    case Con{Bound{q, +l, v, _}, r}:
      +g = Kr.Ker.used(Bounds.wrap(r, f))
      Kr.Ker.let{Kr.Quan.copies(q, Kr.Ker.uses(g), l), l, v, g}
    case Con{Bound.spent{v}, r}:
      Kr.Ker.spent(v, Bounds.wrap(r, f))

# what a let of the quantity q leaves when the kernel does not have it
def Bounds.spent(q: T.Quan, v: Kr.Ker) -> List<&2, Bound>:
  match q:
    case T.Q2{}:
      [Bound.spent{v}]
    case _:
      Nil{}


def Ker.is_call(v: Kr.Ker) -> Bool:
  match v:
    case Kr.Ker.app{_, _, _}:
      True{}
    case Kr.Ker.ref{_}:
      True{}
    case Kr.Ker.use{_, x}:
      Ker.is_call(x)
    case _:
      False{}

def Ker.is_var(v: Kr.Ker) -> Bool:
  match v:
    case Kr.Ker.var{_}:
      True{}
    case Kr.Ker.use{_, x}:
      Ker.is_var(x)
    case _:
      False{}

def Levels.add(m: Maybe<&2, U32>, ls: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Some{l}:
      Con{l, ls}
    case None{}:
      ls

# t is a call: ls, with the levels of its live arguments that are variables when its head is k
def Self.args(t: Kr.Ker, +k: U32, +here: List<&2, U32>, +ls: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Kr.Ker.app{q, f, x}:
      Self.args(f, k, Bool.pick(List<&2, U32>, T.Quan.is_none(q), here, Levels.add(Kr.Ker.level(x), here)), ls)
    case Kr.Ker.use{_, x}:
      Self.args(x, k, here, ls)
    case Kr.Ker.ref{j}:
      Bool.pick(List<&2, U32>, U32.is_eq(j, k), List.append(&2, U32, here, ls), ls)
    case _:
      ls

# ls, with each level that some call of k in t has as a live argument
def Self.levels(t: Kr.Ker, +k: U32, ls: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Kr.Ker.app{+q, +f, +x}:
      Self.levels(f, k, Self.levels(x, k, Self.args(Kr.Ker.app{q, f, x}, k, Nil{}, ls)))
    case Kr.Ker.use{_, x}:
      Self.levels(x, k, ls)
    case Kr.Ker.ann{x, X}:
      Self.levels(x, k, Self.levels(X, k, ls))
    case Kr.Ker.let{_, _, v, f}:
      Self.levels(v, k, Self.levels(f, k, ls))
    case Kr.Ker.typ{q}:
      Self.levels(q, k, ls)
    case Kr.Ker.min{a, b}:
      Self.levels(a, k, Self.levels(b, k, ls))
    case Kr.Ker.all{_, _, A, B}:
      Self.levels(A, k, Self.levels(B, k, ls))
    case Kr.Ker.sig{_, _, A, B}:
      Self.levels(A, k, Self.levels(B, k, ls))
    case Kr.Ker.lam{_, _, f}:
      Self.levels(f, k, ls)
    case Kr.Ker.tup{_, a, b}:
      Self.levels(a, k, Self.levels(b, k, ls))
    case Kr.Ker.prj{h}:
      Self.levels(h, k, ls)
    case Kr.Ker.mat{_, h, m}:
      Self.levels(h, k, Self.levels(m, k, ls))
    case Kr.Ker.eql{a, b, X}:
      Self.levels(a, k, Self.levels(b, k, Self.levels(X, k, ls)))
    case Kr.Ker.rwt{e, _, P, f}:
      Self.levels(e, k, Self.levels(P, k, Self.levels(f, k, ls)))
    case _:
      ls

# the places of the lets bs that a self-call takes as they are; ls: the levels of the live arguments of the self-calls
def Bounds.hit(bs: List<&2, Bound>, +ls: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{Bound{_, l, v, j}, r}:
      List.append(&2, U32, Bool.pick(List<&2, U32>, Bool.and(Bool.not(Ker.is_call(v)), C.U32s.has(ls, l)), [j], Nil{}), Bounds.hit(r, ls))
    case Con{_, r}:
      Bounds.hit(r, ls)

def Selfs.if(hit: Bool, ls: List<&2, U32>, o: Kr.Ker, +k: U32) -> List<&2, U32>:
  match hit:
    case True{}:
      ls
    case False{}:
      Self.levels(o, k, Nil{})

# Self.levels of the kernel of r for the calls of k, which r may know already
def Res.levels(r: Res, +k: U32) -> List<&2, U32>:
  match r:
    case Res.ker{o, Some{Selfs{j, ls}}}:
      Selfs.if(U32.is_eq(j, k), ls, o, k)
    case r:
      Self.levels(Res.o(r), k, Nil{})

# the same when live, and else none
def Res.live(live: Bool, r: Res, +k: U32) -> List<&2, U32>:
  match live:
    case True{}:
      Res.levels(r, k)
    case False{}:
      Nil{}

# ls, with Self.levels of the lets of bs that Bounds.wrap keeps
def Bounds.levels(bs: List<&2, Bound>, +k: U32, ls: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      ls
    case Con{Bound{_, _, v, _}, r}:
      Self.levels(v, k, Bounds.levels(r, k, ls))
    case Con{Bound.spent{_}, r}:
      Bounds.levels(r, k, ls)

# the lets bs around o, whose Selfs for k are ls when live; the result knows its own
def Bounds.done(live: Bool, +bs: List<&2, Bound>, o: Kr.Ker, +k: U32, ls: List<&2, U32>) -> Res:
  match live:
    case True{}:
      Res.ker{Bounds.wrap(bs, o), Some{Selfs{k, Bounds.levels(bs, k, ls)}}}
    case False{}:
      Res.ker{Bounds.wrap(bs, o), None{}}

# the environment e, where each of the lets bs is the next level
def Lets.levels(bs: T.Term, +d: U32, e: T.Term) -> T.Term:
  match bs:
    case T.Bind{_, i, v, r}:
      Lets.levels(r, U32.add(d, 1), T.Env.bind(i, T.Lvr{d, v}, e))
    case _:
      e

# Arguments
# ---------

type Passed is Data:
  Passed{ps: List<&2, Pass>, A: T.Term}

def Passed.ps(p: Passed) -> List<&2, Pass>:
  match p:
    case Passed{ps, _}:
      ps

def Passed.A(p: Passed) -> T.Term:
  match p:
    case Passed{_, A}:
      A

def Value.of(m: Maybe<&2, T.Term>, A: T.Term, k: U32) -> S.C(Maybe<&2, T.Term>):
  match m:
    case Some{+c}:
      S.C.bind(Unit, Maybe<&2, T.Term>, I.Arg.ask(I.Col.raw(c), I.Col.norm(c), A, k), u => S.C.pure(Maybe<&2, T.Term>, Some{c}))
    case None{}:
      S.C.throw(Maybe<&2, T.Term>, S.Exn.out{True{}, "a template argument that depends on a run-time value"})

# whether another of n parameters of k, of the type A, is specialized, and its column
def Value.at(n: Nat, x: T.Term, A: T.Term, k: U32, s: Sc.Scope) -> S.C(Maybe<&2, T.Term>):
  match n:
    case 0n:
      S.C.pure(Maybe<&2, T.Term>, None{})
    case 1n+_:
      S.C.bind(Maybe<&2, T.Term>, Maybe<&2, T.Term>, Sc.C.col(x, s), m => Value.of(m, A, k))

def Fun.need(m: Maybe<&2, S.Fun>) -> S.C(S.Fun):
  match m:
    case Some{f}:
      S.C.pure(S.Fun, f)
    case None{}:
      S.C.out(S.Fun, "an application past its head's known type")

def Term.is_lam(t: T.Term) -> Bool:
  match t:
    case T.Lam{_, _, _, _}:
      True{}
    case _:
      False{}

def Lam.body(m: Maybe<&2, S.Fun>, v: T.Term, A: T.Term, f: S.Fun -> S.C(T.Term)) -> S.C(T.Term):
  match m:
    case Some{g}:
      f(g)
    case None{}:
      Sc.C.typed(v, Some{A})

# a λ in a specialized argument has the type of its place, and so has its body
def Lam.typed(n: Nat, v: T.Term, +A: T.Term, +d: U32) -> S.C(T.Term):
  match n v:
    case 1n+n T.Lam{+q, +i, +e, +f}:
      do S.C<T.Term>:
        m : Maybe<&2, S.Fun> <- S.C.fun(A)
        Lam.body(m, T.Lam{q, i, e, f}, A, g => do S.C<T.Term>:
          b : T.Term <- S.C.seen(T.Term.at(i, T.Var{d}, e, f))
          c : T.Term <- Lam.typed(n, b, S.Fun.at(g, T.Var{d}), U32.add(d, 1))
          return T.Lam{q, d, T.Nul{}, c})
    case _ v:
      Sc.C.typed(v, Some{A})

# the normal form w of a specialized argument, of the type A
def Col.typed(+w: T.Term, +A: T.Term) -> S.C(T.Term):
  S.C.if(T.Term, Term.is_lam(w), u => Lam.typed(H.Fuel, w, A, 0), u => Sc.C.typed(w, Some{A}))

# the telescope A after the value v of a specialized argument, with the type of v
def Fun.after(m: Maybe<&2, S.Fun>, v: Maybe<&2, T.Term>, A: T.Term) -> S.C(T.Term):
  match m v:
    case Some{+f} Some{v}:
      S.C.bind(T.Term, T.Term, Col.typed(v, S.Fun.dom(f)), y => S.C.pure(T.Term, S.Fun.at(f, y)))
    case _ _:
      S.C.pure(T.Term, A)

# the arguments xs of k along the telescope A, whose first n parameters are specialized. B: A where the value of each such
# argument has its type, for what the solver has to judge (items.bend, Arg.ask)
def Args.open(xs: T.Term, A: T.Term, +B: T.Term, n: Nat, +k: U32, +s: Sc.Scope) -> S.C(Passed):
  match xs:
    case T.Arg{+x, r}:
      do S.C<Passed>:
        +n : Nat = n
        m : Maybe<&2, S.Fun> <- S.C.fun(A)
        +f : S.Fun <- Fun.need(m)
        +g : Maybe<&2, S.Fun> <- S.C.if(Maybe<&2, S.Fun>, Nat.is_eq(n, 0n), u => S.C.pure(Maybe<&2, S.Fun>, None{}), u => S.C.fun(B))
        +X : T.Term = Maybe.default(&2, T.Term, Fun.opt(g), T.Hol{})
        +c : Maybe<&2, T.Term> <- Value.at(n, x, X, k, s)
        +v : Maybe<&2, T.Term> = Maybe.map(&2, T.Term, T.Term, c => I.Col.norm(c), c)
        C : T.Term <- Fun.after(g, v, B)
        +p : Passed <- Args.open(r, S.Fun.at(f, Maybe.default(&2, T.Term, v, x)), C, Nat.sub(n, 1n), k, s)
        return Passed{Con{Pass{S.Fun.quan(f), Maybe.default(&2, T.Term, Maybe.map(&2, T.Term, T.Term, c => T.At{I.Col.raw(c), X}, c), x), S.Fun.dom(f), v}, Passed.ps(p)}, Passed.A(p)}
    case _:
      S.C.pure(Passed, Passed{Nil{}, A})

def Pass.cols(ps: List<&2, Pass>) -> T.Term:
  match ps:
    case Nil{}:
      T.End{}
    case Con{Pass{_, _, _, v}, r}:
      T.Arg{Maybe.default(&2, T.Term, v, T.Nul{}), Pass.cols(r)}

def Pass.any(ps: List<&2, Pass>) -> Bool:
  I.Cols.any(Pass.cols(ps))

def Quans.pair(f: Maybe<&2, S.Fun>, g: Maybe<&2, S.Fun>, both: S.Fun -> S.Fun -> S.C(Bool)) -> S.C(Bool):
  match f g:
    case Some{f} Some{g}:
      both(f)(g)
    case None{} None{}:
      S.C.pure(Bool, True{})
    case _ _:
      S.C.pure(Bool, False{})

# whether two function types have the same quantities all the way down
def Quans.same(n: Nat, X: T.Term, A: T.Term, +d: U32) -> S.C(Bool):
  match n:
    case 0n:
      S.C.pure(Bool, False{})
    case 1n+n:
      do S.C<Bool>:
        f : Maybe<&2, S.Fun> <- S.C.fun(X)
        g : Maybe<&2, S.Fun> <- S.C.fun(A)
        Quans.pair(f, g, f => g => do S.C<Bool>:
          +f : S.Fun = f
          +g : S.Fun = g
          S.C.if(Bool, T.Quan.is_eq(S.Fun.quan(f), S.Fun.quan(g)),
            u => Quans.same(n, S.Fun.at(f, T.Var{d}), S.Fun.at(g, T.Var{d}), U32.add(d, 1)), u => S.C.pure(Bool, False{})))

# whether X, the type that a term has if somebody knows it, has the quantities of A, the type of its place. When
# it does not, the term goes out as it is, and the solver refuses it
def Has.same(X: Maybe<&2, T.Term>, A: T.Term, d: U32) -> S.C(Bool):
  match X:
    case None{}:
      S.C.pure(Bool, True{})
    case Some{X}:
      Quans.same(H.Fuel, X, A, d)

# Words
# -----

def Bit.of(t: T.Term) -> Maybe<&2, U32>:
  match t:
    case T.Ctr{+k, T.End{}}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(k, X.K.True), Some{1}, Bool.pick(Maybe<&2, U32>, U32.is_eq(k, X.K.False), Some{0}, None{}))
    case _:
      None{}

def Bits.if(c: Bool, v: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match c:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the lowest bit b under the others
def Bits.join(b: Maybe<&2, U32>, r: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match b:
    case Some{b}:
      Maybe.map(&2, U32, U32, v => U32.add(b, U32.shln(v, 1n)), r(Unit{}))
    case None{}:
      None{}

# the number that n bits write, the lowest one first
def Word.value(n: Nat, t: T.Term, +h: H.Heap) -> Maybe<&2, U32>:
  match n t:
    case 0n T.Ctr{k, T.End{}}:
      Bool.pick(Maybe<&2, U32>, U32.is_eq(k, X.K.WNil), Some{0}, None{})
    case 1n+n T.Ctr{k, T.Arg{b, T.Arg{r, T.End{}}}}:
      +m = Bit.of(H.Term.strip(h, b))
      Bits.join(Bool.pick(Maybe<&2, U32>, U32.is_eq(k, X.K.WCon), m, None{}), u => Word.value(n, H.Term.strip(h, r), h))
    case _ _:
      None{}

def Term.word(t: T.Term, +h: H.Heap) -> Maybe<&2, U32>:
  match t:
    case T.Ctr{+k, T.Arg{w, T.End{}}}:
      Bits.if(Bool.or(U32.is_eq(k, X.K.U32), U32.is_eq(k, X.K.F32)), u => Word.value(32n, H.Term.strip(h, w), h))
    case _:
      None{}

def Own.data(m: Maybe<&2, T.Own>) -> S.C(U32):
  match m:
    case Some{T.Own{_, d}}:
      S.C.pure(U32, d)
    case None{}:
      S.C.out(U32, "an unknown constructor")

# the datatype of the constructor k
def Ctr.data(k: U32) -> S.C(U32):
  S.C.bind(T.Book, U32, S.C.book, b => Own.data(T.Book.own(b, k)))

def Con.need(m: Maybe<&2, T.Con>) -> S.C(T.Con):
  match m:
    case Some{c}:
      S.C.pure(T.Con, c)
    case None{}:
      S.C.out(T.Con, "an unknown constructor")

# a constructor, and the datatype that it is of
type Ctr is Data:
  Ctr{c: T.Con, f: C.Data_}

def Ctr.con(x: Ctr) -> T.Con:
  match x:
    case Ctr{c, _}:
      c

def Ctr.fam(x: Ctr) -> C.Data_:
  match x:
    case Ctr{_, f}:
      f

# the constructor k, and its datatype
def Ctr.with(+k: U32) -> S.C(Ctr):
  do S.C<Ctr>:
    d : U32 <- Ctr.data(k)
    +f : C.Data_ <- C.C.fam(d, Nil{}, k)
    c : T.Con <- Con.need(C.Cons.find(C.Fam.cs(f), k))
    return Ctr{c, f}

# the constructor k
def Ctr.find(+k: U32) -> S.C(T.Con):
  S.C.bind(Ctr, T.Con, Ctr.with(k), x => S.C.pure(T.Con, Ctr.con(x)))

def Params.none(n: Nat) -> T.Term:
  match n:
    case 0n:
      T.End{}
    case 1n+n:
      T.Arg{T.Var{T.Var.none}, Params.none(n)}

def Params.of(t: T.Term, n: Nat) -> T.Term:
  match t:
    case T.Adt{_, xs, _}:
      xs
    case _:
      Params.none(n)

# the parameters of a constructor's datatype, which has n, at the type A
def Params.at(A: Maybe<&2, T.Term>, n: Nat) -> S.C(T.Term):
  match A n:
    case Some{A} 1n+n:
      S.C.bind(T.Term, T.Term, S.C.wnf(A), t => S.C.pure(T.Term, Params.of(t, 1n+n)))
    case _ n:
      S.C.pure(T.Term, Params.none(n))

# Choices
# -------

def Type.or(a: Maybe<&2, T.Term>, b: Maybe<&2, T.Term>) -> Maybe<&2, T.Term>:
  match a b:
    case Some{t} _:
      Some{t}
    case None{} b:
      b

# whether a match on f has no arm to write
def Fun.done(m: Maybe<&2, S.Fun>) -> S.C(Bool):
  match m:
    case Some{f}:
      Sc.C.no_ctr_left(S.Fun.dom(f))
    case None{}:
      S.C.pure(Bool, True{})

def Term.is_eql(t: T.Term) -> Bool:
  match t:
    case T.Eql{_, _, _}:
      True{}
    case _:
      False{}

def Term.is_many(t: T.Term) -> Bool:
  match t:
    case T.Lam{q, _, _, _}:
      T.Quan.is_many(q)
    case _:
      False{}

# whether t takes its type from its place
def Term.is_bare(t: T.Term) -> Bool:
  match t:
    case T.Ctr{_, _}:
      True{}
    case t:
      Sc.Term.is_node(t)

# whether t gives its type to a body in it
def Term.has_body(t: T.Term) -> Bool:
  match t:
    case T.Let{_, _, _}:
      True{}
    case T.Rwt{_, _, _}:
      True{}
    case _:
      False{}

# the body of the λ t at x
def Lam.at(t: T.Term, x: T.Term) -> T.Term:
  match t:
    case T.Lam{_, i, e, f}:
      T.Term.at(i, x, e, f)
    case t:
      T.Ap{t, x}

# whether a λ that copies its variable must build it again: its type is neither Data nor an equation
def Lam.twice(m: Maybe<&2, S.Fun>, twice: Bool, +s: Sc.Scope) -> S.C(Bool):
  match m twice:
    case Some{+f} True{}:
      S.C.if(Bool, T.Quan.is_eq(S.Fun.quan(f), T.Q1{}), u => do S.C<Bool>:
        k : U32 <- Sc.C.kind(S.Fun.dom(f), s)
        S.C.if(Bool, U32.is_eq(k, 1), u => do S.C<Bool>:
          A : T.Term <- S.C.wnf(S.Fun.dom(f))
          +A : T.Term = A
          j : U32 <- Sc.C.kind(A, s)
          return Bool.not(Bool.or(Term.is_eql(A), U32.is_eq(j, 2))), u => S.C.pure(Bool, False{})), u => S.C.pure(Bool, False{}))
    case _ _:
      S.C.pure(Bool, False{})

def Ref.name(t: T.Term) -> U32:
  match t:
    case T.Ref{k}:
      k
    case _:
      X.K.none

def Passed.of(A: Maybe<&2, T.Term>, xs: T.Term, n: Nat, k: U32, s: Sc.Scope) -> S.C(Passed):
  match A xs:
    case Some{+A} xs:
      Args.open(xs, A, A, n, k, s)
    case None{} T.Arg{_, _}:
      S.C.out(Passed, "an application past its head's known type")
    case None{} _:
      S.C.pure(Passed, Passed{Nil{}, T.End{}})

def Exn.again(x: S.Exn, f: Unit -> S.C(Res)) -> S.C(Res):
  match x:
    case S.Exn.again{}:
      f(Unit{})
    case x:
      S.C.throw(Res, x)

# the key of the word v of the type k. No name of a source starts with a byte that small
def Word.key(k: U32, v: U32) -> X.Bytes:
  K.tag(6, K.num(k, K.num(v, Nil{})))

def Cons.names(cs: List<&2, T.Con>) -> S.C(List<&2, U32>):
  match cs:
    case Nil{}:
      S.C.pure(List<&2, U32>, Nil{})
    case Con{T.Cst{k, _, _}, r}:
      do S.C<List<&2, U32>>:
        j : U32 <- I.Name.tt(k)
        js : List<&2, U32> <- Cons.names(r)
        return Con{j, js}

# the variables of the binders ps, as arguments
def Bins.args(ps: List<&2, Kr.Ker.Bin>) -> List<&2, Kr.Ker.Arg>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Kr.Ker.Bin.of{q, l, _}, r}:
      Con{Kr.Ker.Arg.of{q, Kr.Ker.var{l}}, Bins.args(r)}

# the levels of those of 1
def Bins.ones(ps: List<&2, Kr.Ker.Bin>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Kr.Ker.Bin.of{T.Q1{}, l, _}, r}:
      Con{l, Bins.ones(r)}
    case Con{_, r}:
      Bins.ones(r)

def Levels.args(ls: List<&2, U32>) -> List<&2, Kr.Ker.Arg>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, r}:
      Con{Kr.Ker.Arg.of{T.Q1{}, Kr.Ker.var{l}}, Levels.args(r)}

def Equ.opt(t: T.Term) -> Maybe<&2, C.Equ>:
  match t:
    case T.Eql{a, b, X}:
      Some{C.Equ{a, b, X}}
    case _:
      None{}

# the type of a rewrite's body at the motive P, whose evidence proves the equation
def Equ.body(m: Maybe<&2, C.Equ>, P: T.Term) -> Maybe<&2, T.Term>:
  match m:
    case Some{C.Equ{a, _, _}}:
      Some{T.Ap{T.Ap{P, a}, T.Rfl{}}}
    case None{}:
      None{}

# the equation that a type is
def Equ.of(A: Maybe<&2, T.Term>) -> S.C(Maybe<&2, C.Equ>):
  match A:
    case Some{A}:
      S.C.bind(T.Term, Maybe<&2, C.Equ>, S.C.wnf(A), t => S.C.pure(Maybe<&2, C.Equ>, Equ.opt(t)))
    case None{}:
      S.C.pure(Maybe<&2, C.Equ>, None{})

def Equ.type(m: Maybe<&2, C.Equ>) -> Maybe<&2, T.Term>:
  match m:
    case Some{C.Equ{_, _, X}}:
      Some{X}
    case None{}:
      None{}

# the equation with its second side at x
def Equ.at(m: Maybe<&2, C.Equ>, x: T.Term) -> Maybe<&2, T.Term>:
  match m:
    case Some{C.Equ{a, _, X}}:
      Some{T.Eql{a, x, X}}
    case None{}:
      None{}

# n places with no specialized argument
def Cols.none(xs: T.Term) -> T.Term:
  match xs:
    case T.Arg{_, r}:
      T.Arg{T.Nul{}, Cols.none(r)}
    case _:
      T.End{}
