import Base
import ./store.bend as S
import ./eval.bend as E
import ./conv.bend as C

# Check
# =====
#
# The rules of bendtt.lean ("Checker"). A type stays a term with the values of its variables, and
# the values go in only when a part of it is compared or computed. A def of 500 binders then does
# not make its type 500 times.

# Types
# -----

# the type of the variable v: a term, and the values of its variables
type Ty is Data:
  Ty{v: U32, t: U32, e: List<&2, U32>}

# the binders around a term: how many there are, the value and the type of each variable, the
# innermost first. The value is a free variable, or one with a value
type Cx is Data:
  Cx{l: U32, e: List<&2, U32>, ts: List<&2, Ty>}

# the type of a call, when its argument is known
type Cod is Data:
  # p with the argument as its first value. named: p needs it
  Cod.at{named: Bool, p: U32, e: List<&2, U32>}
  # the argument is the first part x of a pair whose parts are at q: a ∀ at r on b, and then k
  Cod.fst{q: U32, r: U32, b: U32, e: List<&2, U32>, k: Cod}
  # the argument is the second part of the pair of x: k of the pair
  Cod.snd{q: U32, x: U32, k: Cod}

# the type that a term must have
type Ex is Data:
  Ex.ty{t: U32, e: List<&2, U32>}
  Ex.fun{q: U32, d: U32, e: List<&2, U32>, k: Cod}

# a type in its weak head, or no type: t is 0
type Got is Type:
  Got{s: S.St, t: U32, e: List<&2, U32>}

type Fun is Type:
  # q: 4, no quantity of a row, when the type is no ∀
  Fun{s: S.St, q: U32, d: U32, e: List<&2, U32>, k: Cod}

type Want is Type:
  Want{s: S.St, y: Ex}

type Job is Type:
  # the type that a term has, or any term but 0 when a check holds
  Job.done{s: S.St, t: U32, e: List<&2, U32>}
  Job.infer{s: S.St, c: Cx, t: U32}
  Job.check{s: S.St, c: Cx, t: U32, y: Ex}
  # the type that t has fits y
  Job.any{s: S.St, c: Cx, t: U32, y: Ex}
  # t is of y in c, and then t2 is of y2 in c2
  Job.both{s: S.St, c: Cx, t: U32, y: Ex, c2: Cx, t2: U32, y2: Ex}
  # the type is r, when t is of y; and when t2 is of y2 too
  Job.one{s: S.St, c: Cx, t: U32, y: Ex, r: U32}
  Job.give{s: S.St, c: Cx, t: U32, y: Ex, c2: Cx, t2: U32, y2: Ex, r: U32, e: List<&2, U32>}
  Job.eql{s: S.St, c: Cx, a: U32, b: U32, t: U32}
  # a call of f on x at q; and one whose function is a ∀ on d with e, and p after it
  Job.call{s: S.St, c: Cx, q: U32, f: U32, x: U32}
  Job.arg{s: S.St, c: Cx, x: U32, named: Bool, d: U32, p: U32, e: List<&2, U32>}
  Job.let{s: S.St, c: Cx, q: U32, v: U32, f: U32, y: Ex}
  # a rewrite by r with the motive p; and the check of p in c2, where r is of {a == b : _}
  Job.rwt{s: S.St, c: Cx, r: U32, p: U32, f: U32, y: Ex}
  Job.motive{s: S.St, c: Cx, c2: Cx, p: U32, f: U32, r: U32, a: U32, b: U32, y: Ex}
  # the check of t, and then the fact that t has the type u: both are of the book or its arena (eval.bend, Facts)
  Job.fact{s: S.St, c: Cx, t: U32, y: Ex, u: U32}

# Types and their weak heads
# --------------------------

def Got.of(r: S.St & U32) -> Got:
  (s, t) = r
  Got{s, t, Nil{}}

def Weak.next(r: S.St & U32) -> S.St & U32:
  (s, t) = r
  E.Weak.of(s, t)

# way: 0 t is a weak head as it is, 1 its values go in first
def Got.go(way: Nat, s: S.St, t: U32, e: List<&2, U32>) -> Got:
  match way:
    case 0n:
      Got{s, t, e}
    case _:
      Got.of(Weak.next(E.Inst.of(s, t, e)))

# whether a term of the kind k is the weak head of a type
def Kind.is_type(+k: U32) -> Bool:
  Bool.or(Bool.and(U32.is_gt(k, 16), U32.is_lt(k, 22)), Bool.and(U32.is_gt(k, 8), U32.is_lt(k, 17)))

# the weak head of the type t with the values e
def Got.type(s: S.St, +t: U32, e: List<&2, U32>) -> Got:
  Got.go(Bool.pick(Nat, Kind.is_type(S.Ref.kind(t)), 0n, 1n), s, t, e)

def Cod.is_named(k: Cod) -> Bool:
  match k:
    case Cod.at{named, _, _}:
      named
    case Cod.fst{_, _, _, _, _}:
      True{}
    case Cod.snd{_, _, k}:
      Cod.is_named(k)

def Cod.tup(named: Bool, r: S.St & U32, q: U32, x: U32) -> S.St & U32:
  match named r:
    case True{} r:
      (s, y) = r
      S.Mk.tup(s, q, x, y)
    case False{} r:
      (s, _) = r
      (s, S.RFL())

# the type k for the argument x
def Cod.go(k: Cod, r: S.St & U32) -> Want:
  match k:
    case Cod.at{_, p, e}:
      (s, x) = r
      Want{s, Ex.ty{p, Con{x, e}}}
    case Cod.fst{q, r1, b, e, k}:
      (s, +x) = r
      Want{s, Ex.fun{r1, b, Con{x, e}, Cod.snd{q, x, k}}}
    case Cod.snd{q, x, +k}:
      Cod.go(k, Cod.tup(Cod.is_named(k), r, q, x))

def Cod.of(s: S.St, k: Cod, x: U32) -> Want:
  Cod.go(k, (s, x))

def Fun.view(v: S.View, +e: List<&2, U32>) -> Fun:
  match v:
    case S.View{s, +m, a, b, _}:
      Fun{s, S.Quan.of(m), a, e, Cod.at{S.Mask.named(m), b, e}}

def Fun.if(is_all: Bool, s: S.St, t: U32, e: List<&2, U32>) -> Fun:
  match is_all:
    case True{}:
      Fun.view(S.Row.view(s, t), e)
    case False{}:
      Fun{s, 4, S.RFL(), Nil{}, Cod.at{False{}, S.RFL(), Nil{}}}

def Fun.got(g: Got) -> Fun:
  match g:
    case Got{s, +t, e}:
      Fun.if(S.Ref.is(t, S.K.ALL()), s, t, e)

# the type y as a ∀
def Fun.of(s: S.St, y: Ex) -> Fun:
  match y:
    case Ex.ty{t, e}:
      Fun.got(Got.type(s, t, e))
    case Ex.fun{q, d, e, k}:
      Fun{s, q, d, e, k}

# the type y in its weak head; but one that is a ∀ already gives 0
def Got.want(s: S.St, y: Ex) -> Got:
  match y:
    case Ex.ty{t, e}:
      Got.type(s, t, e)
    case Ex.fun{_, _, _, _}:
      Got{s, 0, Nil{}}

def Real.all(r: S.St & U32, q: U32, d: U32) -> S.St & U32:
  (s, b) = r
  # the bit of a named variable
  S.Mk.two(s, S.K.ALL(), U32.or(q, 67108864), d, b, 1)

def Real.bind(r: S.St & U32, +l: U32) -> S.St & U32:
  (s, t) = r
  E.Pick.of(s, t, S.Ref.free(l), l)

# the values e go into d, and then the type of the call, at the level l, into a binder
type Real is Type:
  Real.done{s: S.St, t: U32}
  Real.of{s: S.St, l: U32, y: Ex}
  Real.fun{s: S.St, l: U32, q: U32, d: U32, k: Cod}

def Real.is(r: S.St & U32) -> Real:
  (s, t) = r
  Real.done{s, t}

def Real.dom.if(fits: Bool, s: S.St, l: U32, q: U32, d: U32, k: Cod) -> Real:
  match fits:
    case True{}:
      Real.fun{s, l, q, d, k}
    case False{}:
      Real.done{S.St.halt(s), d}

def Real.dom(r: S.St & U32, +l: U32, q: U32, k: Cod) -> Real:
  (s, d) = r
  Real.dom.if(U32.is_lt(l, S.LEVELS()), s, l, q, d, k)

def Real.start(s: S.St, l: U32, y: Ex) -> Real:
  match y:
    case Ex.ty{t, e}:
      Real.is(E.Inst.of(s, t, e))
    case Ex.fun{q, d, e, k}:
      Real.dom(E.Inst.of(s, d, e), l, q, k)

def Real.cod(w: Want, l: U32) -> Real:
  match w:
    case Want{s, y}:
      Real.of{s, U32.inc(l), y}

def Real.go(n: Nat, r: Real) -> S.St & U32:
  match n r:
    case 0n Real.done{s, _}:
      (S.St.halt(s), S.RFL())
    case 0n Real.of{s, _, _}:
      (S.St.halt(s), S.RFL())
    case 0n Real.fun{s, _, _, _, _}:
      (S.St.halt(s), S.RFL())
    case 1n+_ Real.done{s, t}:
      (s, t)
    case 1n+p Real.of{s, l, y}:
      Real.go(p, Real.start(s, l, y))
    case 1n+p Real.fun{s, +l, q, d, k}:
      Real.all(Real.bind(Real.go(p, Real.cod(Cod.of(s, k, S.Ref.free(l)), l)), l), q, d)

# the type y as a term; l: a level above those of its variables
def Real.term(s: S.St, +l: U32, y: Ex) -> S.St & U32:
  Real.go(S.Steps.of(l), Real.of{s, l, y})

# Results
# -------

def Job.no(s: S.St) -> Job:
  Job.done{s, 0, Nil{}}

def Job.is(r: S.St & Bool) -> Job:
  (s, ok) = r
  Job.done{s, Bool.pick(U32, ok, 1, 0), Nil{}}

def Job.if(ok: Bool, s: S.St, t: U32) -> Job:
  match ok:
    case True{}:
      Job.done{s, t, Nil{}}
    case False{}:
      Job.no(s)

def Kind.of(+q: U32, k: U32) -> U32:
  Bool.pick(U32, U32.is_zero(q), S.T1(), Bool.pick(U32, U32.is_eq(q, 1), k, S.T2()))

# a closed type
def Ex.of(t: U32) -> Ex:
  Ex.ty{t, Nil{}}

# the context with a new variable, whose type is t with e
def Cx.bind(c: Cx, t: U32, e: List<&2, U32>) -> Cx:
  match c:
    case Cx{+l, vs, ts}:
      +v = S.Ref.free(l)
      Cx{U32.inc(l), Con{v, vs}, Con{Ty{v, t, e}, ts}}

# the same with the value x
def Cx.let(c: Cx, +x: U32, t: U32, e: List<&2, U32>) -> Cx:
  match c:
    case Cx{l, vs, ts}:
      Cx{U32.inc(l), Con{x, vs}, Con{Ty{x, t, e}, ts}}

def Cx.e(c: Cx) -> List<&2, U32>:
  match c:
    case Cx{_, e, _}:
      e

def Cx.l(c: Cx) -> U32:
  match c:
    case Cx{l, _, _}:
      l

# the context for a term with no index
def Cx.closed(c: Cx) -> Cx:
  match c:
    case Cx{l, _, ts}:
      Cx{l, Nil{}, ts}

def Cx.inst(s: S.St, c: Cx, t: U32) -> S.St & U32:
  E.Inst.of(s, t, Cx.e(c))

# The type of a term
# ------------------

def Types.get.go(ts: List<&2, Ty>, z: Bool, +i: U32) -> Ty:
  match ts z:
    case Nil{} _:
      Ty{0, 0, Nil{}}
    case Con{t, _} True{}:
      t
    case Con{_, rest} False{}:
      +j = U32.sub(i, 1)
      Types.get.go(rest, U32.is_zero(j), j)

def Types.get(ts: List<&2, Ty>, +i: U32) -> Ty:
  Types.get.go(ts, U32.is_zero(i), i)

def Job.type(s: S.St, t: Ty) -> Job:
  match t:
    case Ty{_, t, e}:
      Job.done{s, t, e}

def Job.same.if(same: Bool, s: S.St, t: U32, e: List<&2, U32>) -> Job:
  match same:
    case True{}:
      Job.done{s, t, e}
    case False{}:
      Job.no(s)

def Job.same(s: S.St, y: Ty, x: U32) -> Job:
  match y:
    case Ty{v, t, e}:
      Job.same.if(U32.is_eq(v, x), s, t, e)

# the type of the variable x, which is of the level i. Another variable of that level, of a context that is
# past, has none
def Job.level(s: S.St, c: Cx, i: U32, x: U32) -> Job:
  match c:
    case Cx{l, _, ts}:
      Job.same(s, Types.get(ts, U32.sub(l, U32.inc(i))), x)

def Job.index(s: S.St, c: Cx, i: U32) -> Job:
  match c:
    case Cx{_, _, ts}:
      Job.type(s, Types.get(ts, i))

def Infer.def(g: E.Got) -> Job:
  match g:
    case E.Got{s, x, _}:
      Job.done{s, x, Nil{}}

# t of the kind k has a row
# way: Infer.way of its kind
def Infer.row(way: Nat, v: S.View, +c: Cx, t0: U32) -> Job:
  match way v:
    case 2n S.View{s, m, f, x, _}:
      Job.call{s, c, S.Quan.of(m), f, x}
    case 3n S.View{s, m, +a, b, _}:
      Job.give{
        s, c, a, Ex.of(Kind.of(S.Quan.of(m), S.T1())), Cx.bind(c, a, Cx.e(c)), b, Ex.of(S.T1()), S.T1(), Nil{}}
    case 4n S.View{s, _, q, _, _}:
      Job.one{s, c, q, Ex.of(S.QS()), S.T1()}
    case 6n S.View{s, _, x, +t, _}:
      +e = Cx.e(c)
      Job.give{s, c, t, Ex.of(S.T1()), c, x, Ex.ty{t, e}, t, e}
    case 8n S.View{s, _, l, _, _}:
      Job.level(s, c, l, t0)
    case 9n S.View{s, _, a, b, _}:
      Job.give{s, c, a, Ex.of(S.QS()), c, b, Ex.of(S.QS()), S.QS(), Nil{}}
    case 10n S.View{s, _, a, b, t}:
      Job.eql{s, c, a, b, t}
    case _ S.View{s, _, _, _, _}:
      Job.no(s)

# the kind k, the most frequent first: 0 VAR, 1 REF, 2 APP and APL, 3 ALL, 4 TYP, 5 FVR, 6 ANN, 7 ENU,
# 8 FLT, 9 MIN, 10 EQL, 11 none or a kind with no row (EFQ, LAB, RFL), 12 the others
def Infer.way(+k: U32) -> Nat:
  S.Kind.way(k, 3429372459, 3167472841, 195513397, 12n)

def Infer.go(way: Nat, s: S.St, +t: U32, +c: Cx) -> Job:
  match way:
    case 0n:
      Job.index(s, c, S.Ref.at(t))
    case 1n:
      Infer.def(E.Def.type(s, S.Ref.at(t)))
    case 5n:
      Job.level(s, c, S.Ref.at(t), t)
    case 7n:
      Job.done{s, S.T2(), Nil{}}
    case 11n:
      Job.no(s)
    case w:
      Infer.row(w, S.Row.view(s, t), c, t)

def Infer.if(over: Bool, s: S.St, c: Cx, +t: U32) -> Job:
  match over:
    case True{}:
      Job.no(s)
    case False{}:
      Infer.go(Infer.way(S.Ref.kind(t)), s, t, c)

# there is room for no more binders
def Cx.is_deep(c: Cx) -> Bool:
  Bool.not(U32.is_lt(Cx.l(c), S.LEVELS()))

# one step less
def Infer.of(s: S.St, +c: Cx, t: U32) -> Job:
  match s:
    case S.St{rows, +left, o}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      Infer.if(Bool.or(U32.is_zero(l), Cx.is_deep(c)), S.St{rows, l, o}, c, t)

# Whether a term has a type
# -------------------------

# fields of the type of a pair, or of a λ-match on one. q: 4, no quantity of a row, when the type is no Σ
type Sig is Type:
  Sig{s: S.St, q: U32, named: Bool, a: U32, b: U32, e: List<&2, U32>}

def Sig.view(v: S.View, e: List<&2, U32>) -> Sig:
  match v:
    case S.View{s, +m, a, b, _}:
      Sig{s, S.Quan.of(m), S.Mask.named(m), a, b, e}

def Sig.if(is_sig: Bool, s: S.St, t: U32, e: List<&2, U32>) -> Sig:
  match is_sig:
    case True{}:
      Sig.view(S.Row.view(s, t), e)
    case False{}:
      Sig{s, 4, False{}, S.RFL(), S.RFL(), Nil{}}

def Sig.of(g: Got) -> Sig:
  match g:
    case Got{s, +t, e}:
      Sig.if(S.Ref.is(t, S.K.SIG()), s, t, e)

# the binder's domain d must be Data when q is 2: then its values may be used many times. An enum is
def Job.bind.dom(r: S.St & U32, +c: Cx, c2: Cx, t: U32, y: Ex) -> Job:
  (s, d) = r
  Job.both{s, Cx.closed(c), d, Ex.of(S.T2()), c2, t, y}

def Job.bind.if(asks: Bool, s: S.St, c: Cx, d: U32, e: List<&2, U32>, c2: Cx, t: U32, y: Ex) -> Job:
  match asks:
    case True{}:
      Job.bind.dom(Weak.next(E.Inst.of(s, d, e)), c, c2, t, y)
    case False{}:
      Job.check{s, c2, t, y}

def Job.bind(s: S.St, q: U32, c: Cx, +d: U32, e: List<&2, U32>, c2: Cx, t: U32, y: Ex) -> Job:
  Job.bind.if(Bool.and(U32.is_gt(q, 1), Bool.not(S.Ref.is(d, S.K.ENU()))), s, c, d, e, c2, t, y)

def Quan.is_live(+q: U32) -> Bool:
  Bool.and(U32.is_gt(q, 0), U32.is_lt(q, 3))

def Lam.want(w: Want, q: U32, +c: Cx, f: U32, +d: U32, +e: List<&2, U32>) -> Job:
  match w:
    case Want{s, y}:
      Job.bind(s, q, c, d, e, Cx.bind(c, d, e), f, y)

def Lam.if(ok: Bool, s: S.St, q: U32, +c: Cx, f: U32, d: U32, e: List<&2, U32>, k: Cod) -> Job:
  match ok:
    case True{}:
      Lam.want(Cod.of(s, k, S.Ref.free(Cx.l(c))), q, c, f, d, e)
    case False{}:
      Job.no(s)

def Lam.fun(y: Fun, +q: U32, c: Cx, f: U32) -> Job:
  match y:
    case Fun{s, +p, d, e, k}:
      Lam.if(Bool.and(U32.is_lt(p, 3), U32.is_eq(U32.min(p, 1), U32.min(q, 1))), s, q, c, f, d, e, k)

# a Σ is of the kind g
def Sig.kind(r: S.St & U32, q: U32, +c: Cx, +a: U32, b: U32) -> Job:
  (s, +g) = r
  Job.both{s, c, a, Ex.of(Kind.of(q, g)), Cx.bind(c, a, Cx.e(c)), b, Ex.of(g)}

def Sig.kind.if(is_typ: Bool, s: S.St, g: U32, e: List<&2, U32>, q: U32, c: Cx, a: U32, b: U32) -> Job:
  match is_typ:
    case True{}:
      Sig.kind(E.Inst.of(s, g, e), q, c, a, b)
    case False{}:
      Job.no(s)

def Sig.kind.got(g: Got, q: U32, c: Cx, a: U32, b: U32) -> Job:
  match g:
    case Got{s, +t, e}:
      Sig.kind.if(S.Ref.is(t, S.K.TYP()), s, t, e, q, c, a, b)

# the term t of c, or 0 when it is not needed
def Cx.value(named: Bool, s: S.St, c: Cx, t: U32) -> S.St & U32:
  match named:
    case True{}:
      Cx.inst(s, c, t)
    case False{}:
      (s, S.RFL())

def Tup.parts(r: S.St & U32, +c: Cx, a: U32, b: U32, d: U32, p: U32, +e: List<&2, U32>) -> Job:
  (s, x) = r
  Job.both{s, c, a, Ex.ty{d, e}, c, b, Ex.ty{p, Con{x, e}}}

def Tup.if(ok: Bool, s: S.St, named: Bool, +c: Cx, +a: U32, b: U32, d: U32, p: U32, e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      Tup.parts(Cx.value(named, s, c, a), c, a, b, d, p, e)
    case False{}:
      Job.no(s)

def Tup.sig(g: Sig, q: U32, c: Cx, a: U32, b: U32) -> Job:
  match g:
    case Sig{s, r, named, d, p, e}:
      Tup.if(U32.is_eq(q, r), s, named, c, a, b, d, p, e)

# n successors of x: (.Succ, (x, ())) many times. One round is enough when the type of the field is the
# type of all, which is u, with no index, and the type of () does not name the field (named): else each round has
# another type for its ()

def Has.enum(is_enum: Bool, s: S.St, t: U32, k: U32) -> S.St & Bool:
  match is_enum:
    case True{}:
      S.Labels.has(s, t, k)
    case False{}:
      (s, False{})

# whether the type is an enum with the label of the name k
def Has.label(g: Got, k: U32) -> S.St & Bool:
  match g:
    case Got{s, +t, _}:
      Has.enum(S.Ref.is(t, S.K.ENU()), s, t, k)

def Suc.less(r: S.St & U32, c: Cx, y: Ex) -> Job:
  (s, x) = r
  Job.check{s, c, x, y}

def Suc.over(over: Bool, s: S.St, c: Cx, n: U32, x: U32, y: Ex) -> Job:
  match over:
    case True{}:
      Job.check{s, c, x, y}
    case False{}:
      Suc.less(S.Mk.suc(s, U32.sub(n, 1), x), c, y)

def Suc.field(g: Got, c: Cx, named: Bool, +n: U32, x: U32, u: U32) -> Job:
  match g:
    case Got{s, +t, e}:
      Suc.over(Bool.or(U32.is_eq(n, 1), Bool.and(Bool.not(named), Bool.and(U32.is_eq(t, u), S.Ref.is_closed(t)))), s, c, n, x, Ex.ty{t, e})

def Suc.unit.if(ok: Bool, s: S.St, c: Cx, named: Bool, n: U32, x: U32, u: U32, d: U32, e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      Suc.field(Got.type(s, d, e), c, named, n, x, u)
    case False{}:
      Job.no(s)

def Suc.unit(r: S.St & Bool, c: Cx, named: Bool, n: U32, x: U32, u: U32, d: U32, e: List<&2, U32>) -> Job:
  (s, ok) = r
  Suc.unit.if(ok, s, c, named, n, x, u, d, e)

def Suc.value(r: S.St & U32, c: Cx, named: Bool, n: U32, x: U32, u: U32, d: U32, p: U32, +e: List<&2, U32>) -> Job:
  (s, v) = r
  # the name of ()
  Suc.unit(Has.label(Got.type(s, p, Con{v, e}), 4), c, named, n, x, u, d, e)

# the field: n - 1 successors of x
def Suc.inner(r: S.St & U32, named: Bool, c: Cx) -> S.St & U32:
  (s, x) = r
  Cx.value(named, s, c, x)

def Suc.rest.if(ok: Bool, s: S.St, +named: Bool, +c: Cx, +n: U32, +x: U32, u: U32, d: U32, p: U32, e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      Suc.value(Suc.inner(S.Mk.suc(s, U32.sub(n, 1), x), named, c), c, named, n, x, u, d, p, e)
    case False{}:
      Job.no(s)

def Suc.rest(g: Sig, c: Cx, n: U32, x: U32, u: U32) -> Job:
  match g:
    case Sig{s, q, named, d, p, e}:
      Suc.rest.if(U32.is_eq(q, 1), s, named, c, n, x, u, d, p, e)

def Suc.tag.if(ok: Bool, s: S.St, c: Cx, n: U32, x: U32, u: U32, p: U32, e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      Suc.rest(Sig.of(Got.type(s, p, Con{S.Lab.succ(), e})), c, n, x, u)
    case False{}:
      Job.no(s)

def Suc.tag(r: S.St & Bool, c: Cx, n: U32, x: U32, u: U32, p: U32, e: List<&2, U32>) -> Job:
  (s, ok) = r
  Suc.tag.if(ok, s, c, n, x, u, p, e)

def Suc.if(ok: Bool, s: S.St, c: Cx, n: U32, x: U32, u: U32, d: U32, p: U32, +e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      # the name of .Succ
      Suc.tag(Has.label(Got.type(s, d, e), 5), c, n, x, u, p, e)
    case False{}:
      Job.no(s)

def Suc.sig(g: Sig, c: Cx, n: U32, x: U32, u: U32) -> Job:
  match g:
    case Sig{s, q, _, d, p, e}:
      Suc.if(U32.is_eq(q, 1), s, c, n, x, u, d, p, e)

def Suc.got(g: Got, c: Cx, n: U32, x: U32) -> Job:
  match g:
    case Got{s, +t, e}:
      Suc.sig(Sig.of(Got{s, t, e}), c, n, x, t)

# λ-matches. D: the type of what they match on

def Prj.if(ok: Bool, s: S.St, +q: U32, +r: U32, c: Cx, h: U32, a: U32, b: U32, +e: List<&2, U32>, k: Cod) -> Job:
  match ok:
    case True{}:
      Job.check{s, c, h, Ex.fun{S.Quan.fld(q, r), a, e, Cod.fst{q, r, b, e, k}}}
    case False{}:
      Job.no(s)

def Prj.sig(g: Sig, +r: U32, c: Cx, h: U32, k: Cod) -> Job:
  match g:
    case Sig{s, +q, _, a, b, e}:
      Prj.if(Bool.and(U32.is_lt(q, 3), Quan.is_live(r)), s, q, r, c, h, a, b, e, k)

def Prj.fun(y: Fun, c: Cx, h: U32) -> Job:
  match y:
    case Fun{s, r, d, e, k}:
      Prj.sig(Sig.of(Got.type(s, d, e)), r, c, h, k)

# the first arm h has the type y. ks: the labels of the other arm m
def Mat.arms(w: Want, ks: U32, r: U32, +c: Cx, h: U32, m: U32, k: Cod) -> Job:
  match w:
    case Want{s, y}:
      Job.both{s, c, h, y, c, m, Ex.fun{r, ks, Nil{}, k}}

def Mat.rest(r: S.St & U32, j: U32, q: U32, c: Cx, h: U32, m: U32, +k: Cod) -> Job:
  (s, ks) = r
  Mat.arms(Cod.of(s, k, S.Ref.lab(j)), ks, q, c, h, m, k)

def Mat.if(ok: Bool, s: S.St, ks: U32, +j: U32, q: U32, c: Cx, h: U32, m: U32, k: Cod) -> Job:
  match ok:
    case True{}:
      Mat.rest(S.Labels.erase(s, ks, j), j, q, c, h, m, k)
    case False{}:
      Job.no(s)

def Mat.has(r: S.St & Bool, ks: U32, j: U32, +q: U32, c: Cx, h: U32, m: U32, k: Cod) -> Job:
  (s, ok) = r
  Mat.if(Bool.and(ok, Quan.is_live(q)), s, ks, j, q, c, h, m, k)

def Mat.got(g: Got, +j: U32, q: U32, c: Cx, h: U32, m: U32, k: Cod) -> Job:
  match g:
    case Got{s, +t, _}:
      Mat.has(Has.enum(S.Ref.is(t, S.K.ENU()), s, t, j), t, j, q, c, h, m, k)

def Mat.fun(y: Fun, j: U32, c: Cx, h: U32, m: U32) -> Job:
  match y:
    case Fun{s, q, d, e, k}:
      Mat.got(Got.type(s, d, e), j, q, c, h, m, k)

def Efq.got(g: Got, q: U32) -> Job:
  match g:
    case Got{s, t, _}:
      Job.if(Bool.and(U32.is_eq(t, S.EMPTY()), Quan.is_live(q)), s, 1)

def Efq.fun(y: Fun) -> Job:
  match y:
    case Fun{s, q, d, e, _}:
      Efq.got(Got.type(s, d, e), q)

# Equations

# the sides of an equation on t. ok: the type is one
type Eql is Type:
  Eql{s: S.St, ok: Bool, a: U32, b: U32, t: U32, e: List<&2, U32>}

def Eql.view(v: S.View, e: List<&2, U32>) -> Eql:
  match v:
    case S.View{s, _, a, b, t}:
      Eql{s, True{}, a, b, t, e}

def Eql.if(is_eql: Bool, s: S.St, t: U32, e: List<&2, U32>) -> Eql:
  match is_eql:
    case True{}:
      Eql.view(S.Row.view(s, t), e)
    case False{}:
      Eql{s, False{}, S.RFL(), S.RFL(), S.RFL(), Nil{}}

def Eql.of(g: Got) -> Eql:
  match g:
    case Got{s, +t, e}:
      Eql.if(S.Ref.is(t, S.K.EQL()), s, t, e)

def Rfl.b(r: S.St & U32, l: U32, a: U32) -> Job:
  (s, b) = r
  Job.is(C.Conv.of(s, l, a, b))

def Rfl.a(r: S.St & U32, l: U32, b: U32, e: List<&2, U32>) -> Job:
  (s, a) = r
  Rfl.b(E.Inst.of(s, b, e), l, a)

def Rfl.if(ok: Bool, s: S.St, l: U32, a: U32, b: U32, +e: List<&2, U32>) -> Job:
  match ok:
    case True{}:
      Rfl.a(E.Inst.of(s, a, e), l, b, e)
    case False{}:
      Job.no(s)

def Rfl.eql(q: Eql, l: U32) -> Job:
  match q:
    case Eql{s, ok, a, b, _, e}:
      Rfl.if(ok, s, l, a, b, e)

# r is of {a == b : t}, and t is a type of terms with no index. The motive p has a variable x: t, and one
# that is {a == x : t}

def Rwt.bind(r: S.St & U32, +c: Cx, w: U32, p: U32, f: U32, a: U32, b: U32, t: U32, y: Ex) -> Job:
  (s, h) = r
  Job.motive{s, c, Cx.bind(Cx.bind(c, t, Nil{}), h, Nil{}), p, f, w, a, b, y}

def Rwt.t(r: S.St & U32, +c: Cx, w: U32, p: U32, f: U32, +a: U32, b: U32, y: Ex) -> Job:
  (s, +t) = r
  Rwt.bind(S.Mk.three(s, S.K.EQL(), a, S.Ref.free(Cx.l(c)), t, 0), c, w, p, f, a, b, t, y)

def Rwt.b(r: S.St & U32, c: Cx, w: U32, p: U32, f: U32, a: U32, t: U32, e: List<&2, U32>, y: Ex) -> Job:
  (s, b) = r
  Rwt.t(E.Inst.of(s, t, e), c, w, p, f, a, b, y)

def Rwt.a(r: S.St & U32, c: Cx, w: U32, p: U32, f: U32, b: U32, t: U32, +e: List<&2, U32>, y: Ex) -> Job:
  (s, a) = r
  Rwt.b(E.Inst.of(s, b, e), c, w, p, f, a, t, e, y)

def Rwt.if(ok: Bool, s: S.St, c: Cx, w: U32, p: U32, f: U32, a: U32, b: U32, t: U32, +e: List<&2, U32>, y: Ex) -> Job:
  match ok:
    case True{}:
      Rwt.a(E.Inst.of(s, a, e), c, w, p, f, b, t, e, y)
    case False{}:
      Job.no(s)

def Rwt.eql(q: Eql, c: Cx, w: U32, p: U32, f: U32, y: Ex) -> Job:
  match q:
    case Eql{s, ok, a, b, t, e}:
      Rwt.if(ok, s, c, w, p, f, a, b, t, e, y)

def Fits.t(r: S.St & U32, l: U32, u: U32) -> S.St & Bool:
  (s, t) = r
  C.Fits.of(s, l, u, t)

def Fits.u(r: S.St & U32, +l: U32, y: Ex) -> S.St & Bool:
  (s, u) = r
  Fits.t(Real.term(s, l, y), l, u)

# whether the type t with e fits y
def Fits.ty(s: S.St, l: U32, t: U32, e: List<&2, U32>, y: Ex) -> S.St & Bool:
  Fits.u(E.Inst.of(s, t, e), l, y)

# A call whose head is a λ or a λ-match, on a variable: its function takes that variable of the type y

def Elim.at(r: S.St & U32, c: Cx, f: U32, q: U32, d: U32, e: List<&2, U32>) -> Job:
  (s, +p) = r
  Job.check{s, c, f, Ex.fun{q, d, e, Cod.at{Bool.not(S.Ref.is_closed(p)), p, Nil{}}}}

def Elim.if(same: Bool, r: S.St & U32, c: Cx, f: U32, q: U32, d: U32, e: List<&2, U32>) -> Job:
  match same r:
    case True{} r:
      Elim.at(r, c, f, q, d, e)
    case False{} r:
      (s, _) = r
      Job.no(s)

def Elim.type(y: Ty, r: S.St & U32, c: Cx, f: U32, q: U32, v: U32) -> Job:
  match y:
    case Ty{x, d, e}:
      Elim.if(U32.is_eq(x, v), r, c, f, q, d, e)

def Elim.pick(r: S.St & U32, v: U32) -> S.St & U32:
  (s, t) = r
  E.Pick.of(s, t, v, 4294967295)

# v: the variable, and i: its index
def Elim.go(s: S.St, c: Cx, f: U32, q: U32, +v: U32, +i: U32, y: Ex) -> Job:
  match c:
    case Cx{+l, +vs, +ts}:
      Elim.type(Types.get(ts, i), Elim.pick(Real.term(s, l, y), v), Cx{l, vs, ts}, f, q, v)

def Cx.nth(c: Cx, i: U32) -> U32:
  E.Env.get(Cx.e(c), i)

def Elim.level(v: S.View, +c: Cx, f: U32, q: U32, x: U32, y: Ex) -> Job:
  match v:
    case S.View{s, _, l, _, _}:
      Elim.go(s, c, f, q, x, U32.sub(Cx.l(c), U32.inc(l)), y)

# way: 0 x is an index, 1 a free variable, 2 one with a value
def Elim.of(way: Nat, s: S.St, +c: Cx, f: U32, q: U32, +x: U32, y: Ex) -> Job:
  match way:
    case 0n:
      +i = S.Ref.at(x)
      Elim.go(s, c, f, q, Cx.nth(c, i), i, y)
    case 1n:
      Elim.go(s, c, f, q, x, U32.sub(Cx.l(c), U32.inc(S.Ref.at(x))), y)
    case _:
      Elim.level(S.Row.view(s, x), c, f, q, x, y)

def Any.if(node: Bool, s: S.St, c: Cx, t: U32, m: U32, f: U32, +x: U32, y: Ex) -> Job:
  match node:
    case True{}:
      Elim.of(Bool.pick(Nat, S.Ref.is(x, S.K.VAR()), 0n, Bool.pick(Nat, S.Ref.is(x, S.K.FVR()), 1n, 2n)), s, c, f, S.Quan.of(m), x, y)
    case False{}:
      Job.any{s, c, t, y}

# t of the kind k has a row
# way: Check.way of its kind
def Check.row(way: Nat, v: S.View, +c: Cx, +t: U32, y: Ex) -> Job:
  match way v:
    case 0n S.View{s, m, a, _, _}:
      Lam.fun(Fun.of(s, y), S.Quan.of(m), c, a)
    case 1n S.View{s, _, a, b, d}:
      Mat.fun(Fun.of(s, y), a, c, b, d)
    case 2n S.View{s, m, f, +x, _}:
      Any.if(S.Ref.is_node(t, x), s, c, t, m, f, x, y)
    case 3n S.View{s, m, a, b, _}:
      Tup.sig(Sig.of(Got.want(s, y)), S.Quan.of(m), c, a, b)
    case 5n S.View{s, m, a, b, _}:
      Job.let{s, c, S.Quan.of(m), a, b, y}
    case 6n S.View{s, _, a, b, _}:
      Suc.got(Got.want(s, y), c, a, b)
    case 7n S.View{s, _, a, _, _}:
      Prj.fun(Fun.of(s, y), c, a)
    case 8n S.View{s, _, a, b, f}:
      Job.rwt{s, c, a, b, f, y}
    case 9n S.View{s, m, a, b, _}:
      Sig.kind.got(Got.want(s, y), S.Quan.of(m), c, a, b)
    case _ S.View{s, _, _, _, _}:
      Job.any{s, c, t, y}

# the kind k, the most frequent first: 0 LAM, 1 MAT, 2 APL, 3 TUP, 4 a kind with no row that is
# inferred (REF, FVR, ENU, VAR), 5 LET, 6 SUC, 7 PRJ, 8 RWT, 9 SIG, 10 EFQ, 11 LAB, 12 RFL, 13 none,
# 14 the others
def Check.way(+k: U32) -> Nat:
  S.Kind.way(k, 2246984429, 3057260302, 1290070500, 14n)

def Check.go(way: Nat, s: S.St, +t: U32, +c: Cx, y: Ex) -> Job:
  match way:
    case 4n:
      Job.any{s, c, t, y}
    case 10n:
      Efq.fun(Fun.of(s, y))
    case 11n:
      Job.is(Has.label(Got.want(s, y), S.Ref.at(t)))
    case 12n:
      Rfl.eql(Eql.of(Got.want(s, y)), Cx.l(c))
    case 13n:
      Job.no(s)
    case w:
      Check.row(w, S.Row.view(s, t), c, t, y)

def Check.if(over: Bool, s: S.St, c: Cx, +t: U32, y: Ex) -> Job:
  match over:
    case True{}:
      Job.no(s)
    case False{}:
      Check.go(Check.way(S.Ref.kind(t)), s, t, c, y)

# one step less
def Check.of(s: S.St, +c: Cx, t: U32, y: Ex) -> Job:
  match s:
    case S.St{rows, +left, o}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      Check.if(Bool.or(U32.is_zero(l), Cx.is_deep(c)), S.St{rows, l, o}, c, t, y)

# What follows a result. t is 0 when it is none
# ---------------------------------------------

def Both.if(none: Bool, s: S.St, c: Cx, t: U32, y: Ex) -> Job:
  match none:
    case True{}:
      Job.no(s)
    case False{}:
      Job.check{s, c, t, y}

def Both.next(g: Got, c: Cx, t: U32, y: Ex) -> Job:
  match g:
    case Got{s, r, _}:
      Both.if(U32.is_zero(r), s, c, t, y)

def Give.if(none: Bool, s: S.St, r: U32, e: List<&2, U32>) -> Got:
  match none:
    case True{}:
      Got{s, 0, Nil{}}
    case False{}:
      Got{s, r, e}

def Give.of(g: Got, r: U32, e: List<&2, U32>) -> Got:
  match g:
    case Got{s, t, _}:
      Give.if(U32.is_zero(t), s, r, e)

def Eql.next.if(none: Bool, s: S.St, +c: Cx, a: U32, b: U32, +t: U32) -> Job:
  match none:
    case True{}:
      Job.no(s)
    case False{}:
      +e = Cx.e(c)
      Job.give{s, c, a, Ex.ty{t, e}, c, b, Ex.ty{t, e}, S.T2(), Nil{}}

def Eql.next(g: Got, c: Cx, a: U32, b: U32, t: U32) -> Job:
  match g:
    case Got{s, r, _}:
      Eql.next.if(U32.is_zero(r), s, c, a, b, t)

def Call.if(ok: Bool, s: S.St, c: Cx, x: U32, d: U32, e: List<&2, U32>, k: Cod) -> Job:
  match ok k:
    case True{} Cod.at{named, p, _}:
      Job.arg{s, c, x, named, d, p, e}
    case _ _:
      Job.no(s)

# the function of a call has the type y
def Call.fun(y: Fun, q: U32, c: Cx, x: U32) -> Job:
  match y:
    case Fun{s, p, d, e, k}:
      Call.if(U32.is_eq(p, q), s, c, x, d, e, k)

def Call.next(g: Got, c: Cx, q: U32, x: U32) -> Job:
  match g:
    case Got{s, t, e}:
      Call.fun(Fun.got(Got.type(s, t, e)), q, c, x)

def Arg.ann(r: S.St & U32, x: U32) -> S.St & U32:
  (s, d) = r
  S.Mk.two(s, S.K.ANN(), 0, x, d, 0)

# a λ or a λ-match goes into a type with its own type d
def Arg.if(takes: Bool, s: S.St, x: U32, d: U32, e: List<&2, U32>) -> S.St & U32:
  match takes:
    case True{}:
      Arg.ann(E.Inst.of(s, d, e), x)
    case False{}:
      (s, x)

def Arg.value(r: S.St & U32, d: U32, e: List<&2, U32>) -> S.St & U32:
  (s, +x) = r
  Arg.if(S.Ref.takes(x), s, x, d, e)

def Arg.type(r: S.St & U32, p: U32, e: List<&2, U32>) -> Got:
  (s, x) = r
  Got{s, p, Con{x, e}}

# way: 0 the argument has not its type, 1 the type p needs its value, 2 it does not
def Arg.go(way: Nat, s: S.St, c: Cx, x: U32, d: U32, p: U32, +e: List<&2, U32>) -> Got:
  match way:
    case 0n:
      Got{s, 0, Nil{}}
    case 1n:
      Arg.type(Arg.value(Cx.inst(s, c, x), d, e), p, e)
    case _:
      Got{s, p, Con{S.RFL(), e}}

def Arg.next(g: Got, c: Cx, x: U32, named: Bool, d: U32, p: U32, e: List<&2, U32>) -> Got:
  match g:
    case Got{s, r, _}:
      Arg.go(Bool.pick(Nat, U32.is_zero(r), 0n, Bool.pick(Nat, named, 1n, 2n)), s, c, x, d, p, e)

def Got.is(r: S.St & Bool) -> Got:
  (s, ok) = r
  Got{s, Bool.pick(U32, ok, 1, 0), Nil{}}

def Any.fits(ok: Bool, s: S.St, l: U32, t: U32, e: List<&2, U32>, y: Ex) -> Got:
  match ok:
    case True{}:
      Got.is(Fits.ty(s, l, t, e, y))
    case False{}:
      Got{s, 0, Nil{}}

def Any.next(g: Got, l: U32, y: Ex) -> Got:
  match g:
    case Got{s, +t, e}:
      Any.fits(Bool.not(U32.is_zero(t)), s, l, t, e, y)

# v has the type t with e
def Let.at(r: S.St & U32, q: U32, +c: Cx, +t: U32, +e: List<&2, U32>, f: U32, y: Ex) -> Job:
  (s, x) = r
  Job.bind(s, q, c, t, e, Cx.let(c, x, t, e), f, y)

def Let.bind(r: S.St & U32, q: U32, c: Cx, d: U32, +t: U32, +e: List<&2, U32>, f: U32, y: Ex) -> Job:
  (s, x) = r
  Let.at(S.Mk(s, S.K.FLT(), 0, d, x, 0, 0), q, c, t, e, f, y)

def Let.if(none: Bool, s: S.St, q: U32, +c: Cx, v: U32, t: U32, e: List<&2, U32>, f: U32, y: Ex) -> Job:
  match none:
    case True{}:
      Job.no(s)
    case False{}:
      Let.bind(Cx.inst(s, c, v), q, c, Cx.l(c), t, e, f, y)

def Let.next(g: Got, q: U32, c: Cx, v: U32, f: U32, y: Ex) -> Job:
  match g:
    case Got{s, +t, e}:
      Let.if(U32.is_zero(t), s, q, c, v, t, e, f, y)

def Rwt.next(g: Got, c: Cx, w: U32, p: U32, f: U32, y: Ex) -> Job:
  match g:
    case Got{s, t, e}:
      Rwt.eql(Eql.of(Got.type(s, t, e)), c, w, p, f, y)

def Rwt.last.if(ok: Bool, s: S.St, +c: Cx, p: U32, f: U32, a: U32) -> Job:
  match ok:
    case True{}:
      Job.check{s, c, f, Ex.ty{p, Con{S.RFL(), Con{a, Cx.e(c)}}}}
    case False{}:
      Job.no(s)

def Rwt.last(r: S.St & Bool, c: Cx, p: U32, f: U32, a: U32) -> Job:
  (s, ok) = r
  Rwt.last.if(ok, s, c, p, f, a)

def Motive.fits(r: S.St & U32, +c: Cx, +p: U32, f: U32, a: U32, b: U32, y: Ex) -> Job:
  (s, w) = r
  Rwt.last(Fits.ty(s, Cx.l(c), p, Con{w, Con{b, Cx.e(c)}}, y), c, p, f, a)

def Motive.if(none: Bool, s: S.St, +c: Cx, p: U32, f: U32, w: U32, a: U32, b: U32, y: Ex) -> Job:
  match none:
    case True{}:
      Job.no(s)
    case False{}:
      Motive.fits(Cx.inst(s, c, w), c, p, f, a, b, y)

def Motive.next(g: Got, c: Cx, p: U32, f: U32, w: U32, a: U32, b: U32, y: Ex) -> Job:
  match g:
    case Got{s, r, _}:
      Motive.if(U32.is_zero(r), s, c, p, f, w, a, b, y)

# Facts of all defs
# -----------------
#
# A term of the book or of its arena with no index has a type of the book or of its arena whatever the binders are, so
# the check of one def keeps it for the next ones

# the type of a fact for t and y, or 0
def Fact.type(+t: U32, y: Ex) -> Ex & U32:
  match y:
    case Ex.ty{+u, e}:
      (Ex.ty{u, e}, Bool.pick(U32, Bool.and(E.Fact.is_far(t), E.Fact.is_far(u)), u, 0))
    case Ex.fun{q, d, e, k}:
      (Ex.fun{q, d, e, k}, 0)

# a fact of a type is kept from the empty context alone: there a closed term is typed in any context
def Fact.at(top: Bool, s: S.St, c: Cx, t: U32, y: Ex, u: U32) -> Job:
  match top:
    case True{}:
      Job.fact{s, c, t, y, u}
    case False{}:
      Check.of(s, c, t, y)

def Fact.known.if(none: Bool, s: S.St, +c: Cx, t: U32, y: Ex, u: U32) -> Job:
  match none:
    case True{}:
      Fact.at(U32.is_zero(Cx.l(c)), s, c, t, y, u)
    case False{}:
      Job.done{s, 1, Nil{}}

def Fact.known(r: S.St & U32, c: Cx, t: U32, y: Ex, u: U32) -> Job:
  (s, +v) = r
  Fact.known.if(U32.is_zero(v), s, c, t, y, u)

def Fact.ask.if(none: Bool, s: S.St, c: Cx, +t: U32, y: Ex, +u: U32) -> Job:
  match none:
    case True{}:
      Check.of(s, c, t, y)
    case False{}:
      Fact.known(E.Fact.get(s, E.FACT.type(), t, u), c, t, y, u)

# the check of t, or what is known of it
def Fact.ask(r: Ex & U32, s: S.St, c: Cx, +t: U32) -> Job:
  (y, +u) = r
  Fact.ask.if(U32.is_zero(u), s, c, t, y, u)

def Fact.kept.if(none: Bool, s: S.St, r: U32, e: List<&2, U32>, +t: U32, +u: U32) -> Got:
  match none:
    case True{}:
      Got{s, r, e}
    case False{}:
      Got{E.Fact.put(s, E.FACT.type(), t, u, 1), r, e}

def Fact.kept(g: Got, +t: U32, +u: U32) -> Got:
  match g:
    case Got{s, +r, e}:
      Fact.kept.if(U32.is_zero(r), s, r, e, t, u)

def Job.halt(j: Job) -> Got:
  match j:
    case Job.done{s, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.infer{s, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.check{s, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.any{s, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.both{s, _, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.one{s, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.give{s, _, _, _, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.eql{s, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.call{s, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.arg{s, _, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.let{s, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.rwt{s, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.motive{s, _, _, _, _, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}
    case Job.fact{s, _, _, _, _}:
      Got{S.St.halt(s), 0, Nil{}}

def Job.run(n: Nat, j: Job) -> Got:
  match n j:
    case 0n j:
      Job.halt(j)
    case 1n+_ Job.done{s, t, e}:
      Got{s, t, e}
    case 1n+p Job.infer{s, c, t}:
      Job.run(p, Infer.of(s, c, t))
    case 1n+p Job.check{s, c, +t, y}:
      Job.run(p, Fact.ask(Fact.type(t, y), s, c, t))
    case 1n+p Job.fact{s, c, +t, y, +u}:
      Fact.kept(Job.run(p, Check.of(s, c, t, y)), t, u)
    case 1n+p Job.any{s, +c, t, y}:
      Any.next(Job.run(p, Job.infer{s, c, t}), Cx.l(c), y)
    case 1n++p Job.both{s, c, t, y, c2, t2, y2}:
      Job.run(p, Both.next(Job.run(p, Job.check{s, c, t, y}), c2, t2, y2))
    case 1n+p Job.one{s, c, t, y, r}:
      Give.of(Job.run(p, Job.check{s, c, t, y}), r, Nil{})
    case 1n+p Job.give{s, c, t, y, c2, t2, y2, r, e}:
      Give.of(Job.run(p, Job.both{s, c, t, y, c2, t2, y2}), r, e)
    case 1n++p Job.eql{s, +c, a, b, +t}:
      Job.run(p, Eql.next(Job.run(p, Job.check{s, c, t, Ex.of(S.T1())}), c, a, b, t))
    case 1n++p Job.call{s, +c, q, f, x}:
      Job.run(p, Call.next(Job.run(p, Job.infer{s, c, f}), c, q, x))
    case 1n+p Job.arg{s, +c, +x, named, +d, q, +e}:
      Arg.next(Job.run(p, Job.check{s, c, x, Ex.ty{d, e}}), c, x, named, d, q, e)
    case 1n++p Job.let{s, +c, q, +v, f, y}:
      Job.run(p, Let.next(Job.run(p, Job.infer{s, c, v}), q, c, v, f, y))
    case 1n++p Job.rwt{s, +c, +r, q, f, y}:
      Job.run(p, Rwt.next(Job.run(p, Job.infer{s, c, r}), c, r, q, f, y))
    case 1n++p Job.motive{s, c, c2, +q, f, r, a, b, y}:
      Job.run(p, Motive.next(Job.run(p, Job.check{s, c2, q, Ex.of(S.T1())}), c, q, f, r, a, b, y))

def Got.ok(g: Got) -> S.St & Bool:
  match g:
    case Got{s, t, _}:
      (s, Bool.not(U32.is_zero(t)))

# whether the term t, which needs no index, has the type y, which needs none
def Check(s: S.St, +t: U32, y: U32) -> S.St & Bool:
  Got.ok(Job.run(S.Steps.of(t), Job.check{s, Cx{0, Nil{}, Nil{}}, t, Ex.of(y)}))
