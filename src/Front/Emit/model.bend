import Base
import ../../Compiler/Names/impl.bend as Nm
import ../Term/impl.bend as T
import ../Text/impl.bend as X
import ../Eval/heap.bend as H
import ../Eval/key.bend as K
import ../Check/state.bend as S
import ../Check/compare.bend as Q
import ../Check/impl.bend as C
import ./eta.bend as E

# Models
# ======
#
# A def with no body goes out with some term of its type, which the kernel checks and never unfolds: model,
# model_at and fit of bend/bend2/safe.ts, which say how the search goes.

# what is left of the work, how deep a round goes, and whether the round left out a way
type Probe is Data:
  Probe{left: U32, depth: U32, cut: Bool}

type Found is Data:
  Found{t: Maybe<&2, T.Term>, p: Probe}

def Probe.is_out(p: Probe, n: Nat) -> Bool:
  match p:
    case Probe{left, depth, _}:
      Bool.or(U32.is_zero(left), U32.is_gt(U32.from_nat(n), depth))

def Probe.cut(p: Probe) -> Probe:
  match p:
    case Probe{left, depth, _}:
      Probe{left, depth, True{}}

def Probe.less(p: Probe, +n: U32) -> Probe:
  match p:
    case Probe{+left, depth, cut}:
      Probe{Bool.pick(U32, U32.is_lt(left, n), 0, U32.sub(left, n)), depth, cut}

# a live variable at hand, and its type
type Hand is Data:
  Hand{i: U32, A: T.Term}

type Job is Data:
  Job.type{A: T.Term}
  Job.of{F: T.Term}
  # the constructors cs, for the type F, whose key is k
  Job.ctrs{cs: List<&2, T.Con>, F: T.Term, xs: T.Term, k: X.Bytes}
  # the fields of the constructor c along U, with the ones before
  Job.fields{U: T.Term, xs: T.Term, c: U32, k: X.Bytes}

def Hands.find(hs: List<&2, Hand>, +F: T.Term, +d: U32) -> S.C(Maybe<&2, T.Term>):
  match hs:
    case Nil{}:
      S.C.pure(Maybe<&2, T.Term>, None{})
    case Con{Hand{i, A}, r}:
      do S.C<Maybe<&2, T.Term>>:
        same : Bool <- Q.Term.compare(False{}, A, F, d)
        S.C.if(Maybe<&2, T.Term>, same, u => S.C.pure(Maybe<&2, T.Term>, Some{T.Var{i}}), u => Hands.find(r, F, d))

def Keys.has(ks: List<&2, X.Bytes>, +k: X.Bytes) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, r}:
      E.Bool.or_else(Nm.Name.same(j, k), u => Keys.has(r, k))

def Hands.add(q: T.Quan, i: U32, A: T.Term, hs: List<&2, Hand>) -> List<&2, Hand>:
  match q:
    case T.Q0{}:
      hs
    case _:
      List.append(&2, Hand, hs, [Hand{i, A}])

def Found.or(m: Maybe<&2, T.Term>, p: Probe, no: Probe -> S.C(Found)) -> S.C(Found):
  match m:
    case Some{t}:
      S.C.pure(Found, Found{Some{t}, p})
    case None{}:
      no(p)

def Found.then(f: Found, yes: T.Term -> Probe -> S.C(Found)) -> S.C(Found):
  match f:
    case Found{Some{t}, p}:
      yes(t)(p)
    case Found{None{}, p}:
      S.C.pure(Found, Found{None{}, p})

def Found.else(f: Found, no: Probe -> S.C(Found)) -> S.C(Found):
  match f:
    case Found{t, p}:
      Found.or(t, p, no)

def Cons.left(t: Maybe<&2, T.Tld>, r: List<&2, U32>) -> Maybe<&2, List<&2, T.Con>>:
  match t:
    case Some{T.Dat{_, _, _, cs, _, _}}:
      Some{C.Cons.left(cs, r)}
    case _:
      None{}

def Unit.model(t: Maybe<&2, T.Tld>) -> Maybe<&2, T.Term>:
  match t:
    case Some{T.Dat{0n, _, _, _, _, _}}:
      Some{T.Adt{X.K.Unit, T.End{}, Nil{}}}
    case _:
      None{}

def Eql.model(same: Bool, F: T.Term) -> Maybe<&2, T.Term>:
  match same:
    case True{}:
      Some{T.Ann{T.Rfl{}, F}}
    case False{}:
      None{}

def Found.t(f: Found) -> Maybe<&2, T.Term>:
  match f:
    case Found{t, _}:
      t

def Found.p(f: Found) -> Probe:
  match f:
    case Found{_, p}:
      p

# the constructor c with all its fields xs, the last one first, or one field more
def Model.field(m: Maybe<&2, S.Fun>, xs: T.Term, c: U32, pb: Probe, more: S.Fun -> S.C(Found)) -> S.C(Found):
  match m:
    case Some{f}:
      more(f)
    case None{}:
      S.C.pure(Found, Found{Some{T.Ctr{c, T.Term.rev(xs, T.End{})}}, pb})

# proj: a live variable comes before the constructors. path: the datatypes on the way, and hs: the variables
def Model.go(n: Nat, j: Job, +d: U32, +path: List<&2, X.Bytes>, +hs: List<&2, Hand>, +proj: Bool, +pb: Probe) -> S.C(Found):
  match n j:
    case 0n _:
      S.C.pure(Found, Found{None{}, Probe.cut(pb)})
    case 1n+p Job.type{A}:
      S.C.if(Found, Probe.is_out(pb, Nat.add(List.length(&2, X.Bytes, path), U32.to_nat(d))), u => S.C.pure(Found, Found{None{}, Probe.cut(pb)}),
        u => S.C.bind(T.Term, Found, S.C.wnf(A), F => Model.go(p, Job.of{F}, d, path, hs, proj, Probe.less(pb, 1))))
    case 1n+_ Job.of{T.Typ{_}}:
      S.C.bind(Maybe<&2, T.Tld>, Found, S.C.tld(X.K.Unit), t => S.C.pure(Found, Found{Unit.model(t), pb}))
    case 1n+p Job.of{T.All{+q, +i, +A, +e, +B}}:
      do S.C<Found>:
        +r : Found <- Model.go(p, Job.type{T.Term.at(i, T.Var{d}, e, B)}, U32.add(d, 1), path, Hands.add(q, d, A, hs), proj, pb)
        Found.then(r, t => p => do S.C<Found>:
          u : T.Term <- S.C.lower(t, U32.add(d, 1))
          return Found{Some{T.Ann{T.Lam{T.Q1{}, d, T.Nul{}, u}, T.All{q, i, A, e, B}}}, p})
    case 1n++p Job.of{T.Adt{+k, +xs, +r}}:
      do S.C<Found>:
        +F : T.Term = T.Adt{k, xs, r}
        +t : Maybe<&2, T.Tld> <- S.C.tld(k)
        w : T.Term <- S.C.lower(F, d)
        +key : X.Bytes = K.Term.key(E.Term.free(w, d, True{}), Nil{})
        +pc : Probe = Probe.less(pb, U32.mul(8, U32.from_nat(List.length(&2, Word(8n), key))))
        h : Maybe<&2, T.Term> <- S.C.if(Maybe<&2, T.Term>, proj, u => Hands.find(hs, F, d), u => S.C.pure(Maybe<&2, T.Term>, None{}))
        Found.or(h, pc, +pc => do S.C<Found>:
          +s : Found <- S.C.if(Found, Keys.has(path, key), u => S.C.pure(Found, Found{None{}, pc}),
            u => Model.go(p, Job.ctrs{Maybe.default(&2, List<&2, T.Con>, Cons.left(t, r), Nil{}), F, xs, key}, d, path, hs, proj, pc))
          Found.else(s, p => S.C.bind(Maybe<&2, T.Term>, Found, Hands.find(hs, F, d), m => S.C.pure(Found, Found{m, p}))))
    case 1n+_ Job.of{T.Eql{+a, +b, +X}}:
      S.C.bind(Bool, Found, Q.Term.compare(False{}, a, b, d), same => S.C.pure(Found, Found{Eql.model(same, T.Eql{a, b, X}), pb}))
    case 1n+_ Job.of{F}:
      S.C.bind(Maybe<&2, T.Term>, Found, Hands.find(hs, F, d), m => S.C.pure(Found, Found{m, pb}))
    case 1n+_ Job.ctrs{Nil{}, _, _, _}:
      S.C.pure(Found, Found{None{}, pb})
    case 1n++p Job.ctrs{Con{T.Cst{c, _, A}, cs}, +F, +xs, +key}:
      do S.C<Found>:
        U : T.Term <- S.C.fill(xs, A)
        +r : Found <- Model.go(p, Job.fields{U, T.End{}, c, key}, d, path, hs, proj, pb)
        Found.or(Maybe.map(&2, T.Term, T.Term, t => T.Ann{t, F}, Found.t(r)), Found.p(r), pc => Model.go(p, Job.ctrs{cs, F, xs, key}, d, path, hs, proj, pc))
    case 1n++p Job.fields{U, +xs, +c, +key}:
      do S.C<Found>:
        F : T.Term <- S.C.wnf(U)
        Model.field(S.Term.fun(F), xs, c, pb, f => do S.C<Found>:
          +g : S.Fun = f
          +r : Found <- Model.go(p, Job.type{S.Fun.dom(g)}, d, List.append(&2, X.Bytes, path, [key]), Nil{}, proj, pb)
          Found.then(r, x => pc => do S.C<Found>:
            +y : T.Term = x
            Model.go(p, Job.fields{S.Fun.at(g, y), T.Arg{y, xs}, c, key}, d, path, hs, proj, pc)))

# Rounds
# ------

def Probe.next(p: Probe) -> Probe:
  match p:
    case Probe{left, depth, _}:
      Probe{left, U32.mul(depth, 2), False{}}

def Probe.goes_on(p: Probe) -> Bool:
  match p:
    case Probe{left, _, cut}:
      Bool.and(cut, Bool.not(U32.is_zero(left)))

def Maybe.first(cut: Bool, old: Maybe<&2, T.Term>, new: Maybe<&2, T.Term>) -> Maybe<&2, T.Term>:
  match cut old:
    case True{} Some{t}:
      Some{t}
    case _ _:
      new

def Probe.is_cut(p: Probe) -> Bool:
  match p:
    case Probe{_, _, cut}:
      cut

# rounds of a greater depth each, until one leaves nothing out. m: what the rounds before found
def Model.rounds(n: Nat, +A: T.Term, +proj: Bool, +m: Maybe<&2, T.Term>, pb: Probe) -> S.C(Maybe<&2, T.Term>):
  match n:
    case 0n:
      S.C.pure(Maybe<&2, T.Term>, m)
    case 1n+p:
      do S.C<Maybe<&2, T.Term>>:
        +r : Found <- Model.go(H.Fuel, Job.type{A}, 0, Nil{}, Nil{}, proj, pb)
        +w : Maybe<&2, T.Term> = Maybe.first(Probe.is_cut(Found.p(r)), m, Found.t(r))
        S.C.if(Maybe<&2, T.Term>, Probe.goes_on(Found.p(r)), u => Model.rounds(p, A, proj, w, Probe.next(Found.p(r))), u => S.C.pure(Maybe<&2, T.Term>, w))

def Model.by(A: T.Term, proj: Bool) -> S.C(Maybe<&2, T.Term>):
  Model.rounds(32n, A, proj, None{}, Probe{4194304, 8, False{}})

def Maybe.else(m: Maybe<&2, T.Term>, no: Unit -> S.C(Maybe<&2, T.Term>)) -> S.C(Maybe<&2, T.Term>):
  match m:
    case Some{t}:
      S.C.pure(Maybe<&2, T.Term>, Some{t})
    case None{}:
      no(Unit{})

# whether the def t can stand for the type A: it has a body that was checked
def Def.fits(t: Maybe<&2, T.Tld>, A: T.Term) -> S.C(Bool):
  match t:
    case Some{T.Def{_, 0n, _, B, Some{_}, False{}, _, _, _, _}}:
      Q.Term.compare(False{}, B, A, 0)
    case _:
      S.C.pure(Bool, False{})

def Defs.find(ks: List<&2, U32>, +A: T.Term) -> S.C(Maybe<&2, T.Term>):
  match ks:
    case Nil{}:
      S.C.pure(Maybe<&2, T.Term>, None{})
    case Con{+k, r}:
      do S.C<Maybe<&2, T.Term>>:
        t : Maybe<&2, T.Tld> <- S.C.tld(k)
        ok : Bool <- Def.fits(t, A)
        S.C.if(Maybe<&2, T.Term>, ok, u => S.C.pure(Maybe<&2, T.Term>, Some{T.Ref{k}}), u => Defs.find(r, A))

# the book is read with its models, or without them
def Models.show(on: Bool) -> S.C(Unit):
  s => S.Got{S.St.at(s, 4294967295, on), Unit{}}

def Defs.all(s: S.St) -> List<&2, U32>:
  match s:
    case S.St{_, T.Book{_, _, o, _}, _, _, _, S.Insts{_, _, _, all}, _}:
      List.append(&2, U32, List.reverse(&2, U32, o), List.reverse(&2, U32, all))

# a term of the type A, if one is found
def Model.find(+A: T.Term) -> S.C(Maybe<&2, T.Term>):
  do S.C<Maybe<&2, T.Term>>:
    Models.show(True{})
    a : Maybe<&2, T.Term> <- Model.by(A, False{})
    b : Maybe<&2, T.Term> <- Maybe.else(a, u => Model.by(A, True{}))
    c : Maybe<&2, T.Term> <- Maybe.else(b, u => S.C.bind(S.St, Maybe<&2, T.Term>, S.C.get, s => Defs.find(Defs.all(s), A)))
    Models.show(False{})
    return c

# x as code of the template k at the type A, when it fits there
def Model.fit(k: U32, x: T.Term, A: T.Term) -> S.C(Maybe<&2, T.Term>):
  do S.C<Maybe<&2, T.Term>>:
    Models.show(True{})
    r : Maybe<&2, T.Term> <- S.C.catch(Maybe<&2, T.Term>,
      S.C.bind(C.Res, Maybe<&2, T.Term>, C.Check.go(H.Fuel, C.Job.check{x, T.Q1{}, A}, C.Place.text(k)), r => S.C.pure(Maybe<&2, T.Term>, Some{C.Res.tm(r)})),
      x => S.C.pure(Maybe<&2, T.Term>, None{}))
    Models.show(False{})
    return r
