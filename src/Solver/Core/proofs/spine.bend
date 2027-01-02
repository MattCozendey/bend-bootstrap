import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ../eval.bend as E
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ../../../Shared/proofs/sums.bend as U
import ./subst_bits.bend as Bi
import ./subst_join.bend as Jo
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as Ac
import ./store_parts.bend as Sto
import ../../../Shared/proofs/u32.bend as U3
import ./terms.bend as Te

# Calls
# =====
#
# A call as a head and its arguments (E.Spine). The kernel's term of it: Calls(ys, H).

type Call is Data:
  Call{q: Bk.Quan, x: Bk.Term}

# the calls of T on ys, the first one inside
def Calls(ys: List<&2, Call>, T: Bk.Term) -> Bk.Term:
  match ys:
    case Nil{}:
      T
    case Con{Call{q, x}, rest}:
      Calls(rest, Bk.Term.App{q, T, x})

# T needs no index, when tight says so
def Tights(tight: Bool, -T: Bk.Term) -> Data:
  match tight:
    case True{}:
      Sl.Tight(T)
    case False{}:
      Unit

# the numbers xs stand for the arguments ys
type Args.Of<-c: St.Ctx, -w: Mg.Rows, -tight: Bool, -xs: E.Args, -ys: List<&2, Call>> is Data:
  Args.nil{e: {xs == E.Args.nil{} : E.Args}, h: {ys == Nil{} : List<&2, Call>}}
  Args.arg{
    q: U32, x: U32, rest: E.Args, X: Bk.Term, more: List<&2, Call>, e: {xs == E.Args.arg{q, x, rest} : E.Args},
    px: St.Is(c, w, x, X), tx: Tights(tight, X), hq: {S.Mask.keep(q) == q : U32}, p: Args.Of<c, w, tight, rest, more>,
    h: {ys == Con{Call{Mg.Quan.of(q), X}, more} : List<&2, Call>}}

# and none of them needs an index (Tights(True{}, X) is Sl.Tight(X))
def Args.Is(-c: St.Ctx, -w: Mg.Rows, -xs: E.Args, -ys: List<&2, Call>) -> Data:
  Args.Of<c, w, True{}, xs, ys>

def args_later(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, +a: St.Later<w, m, w2, m2>, -tight: Bool, -xs: E.Args, -ys: List<&2, Call>, p: Args.Of<c, w, tight, xs, ys>) -> Args.Of<c, w2, tight, xs, ys>:
  match p:
    case Args.nil{_, _}:
      p
    case Args.arg{+q, +x, +rest, +X, +more, e, px, tx, hq, p, h}:
      Args.arg{q, x, rest, X, more, e, Sl.is_later(c, w, m, w2, m2, a, x, X, px), tx, hq, args_later(c, w, m, w2, m2, a, tight, rest, more, p), h}

# r is a head and its arguments, which stand for T; the state is the same. call: whether the head is a call yet,
# which it is only when the walk had no step left
type Opened<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -tight: Bool, -r: E.Spine, -T: Bk.Term> is Data:
  Opened{
    h: U32, xs: E.Args, call: Bool, H: Bk.Term, ys: List<&2, Call>, e: {r == E.Spine{St.st(m), h, xs, call} : E.Spine},
    ec: {E.Ref.is_call(h) == call : Bool}, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>,
    eq: {Calls(ys, H) == T : Bk.Term}}

def spine_of(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, -tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>
) -> Opened<c, w, m, tight, E.Spine.of(St.st(m), h, xs), Calls(ys, H)>:
  Opened{h, xs, E.Ref.is_call(h), H, ys, {==}, {==}, ph, th, pa, {==}}

# An application is a call
# ------------------------

# a term of the kind kd takes an argument, or is a call whose head does
def Head.takes(+kd: U32) -> Bool:
  Bool.or(U32.is_lt(U32.sub(kd, 9), 4), U32.is_eq(kd, S.K.APL()))

def Tk(t: U32) -> Bool:
  Head.takes(S.Ref.kind(t))

type Called<-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term> is Data:
  Called{
    m: U32, a: U32, b: U32, e: U32, F: Bk.Term, X: Bk.Term, r: Mg.Rowed<w, t, m, a, b, e, T>, pf: St.Is(c, w, a, F), px: St.Is(c, w, b, X),
    hk: {Tk(a) == Tk(t) : Bool}, eq: {T == Bk.Term.App{Mg.Quan.of(m), F, X} : Bk.Term}}

def called_go(-c: St.Ctx, -w: Mg.Rows, -t: U32, -T: Bk.Term, k: Nat, ek: {U.U(k) == S.Ref.kind(t) : U32}, h: K.Yes(U32.is_lt(U32.sub(U.U(k), 1), 2)), v: Mg.Viewed(St.Ctx.N(c), w, t, Mg.Form(k), k, T)) -> Called<c, w, t, T>:
  match k:
    case 0n:
      K.ff(Called<c, w, t, T>, h)
    case 1n:
      Mg.View2{m, +a, b, e, F, X, r, pf, px, o, eq} = v
      Called{m, a, b, e, F, X, r, pf, px, (%ek : {Tk(a) == Head.takes(_) : Bool}; K.not.t(Tk(a), o)), eq}
    case 2n:
      Mg.View2{m, +a, b, e, F, X, r, pf, px, o, eq} = v
      Called{m, a, b, e, F, X, r, pf, px, (%ek : {Tk(a) == Head.takes(_) : Bool}; o), eq}
    case 3n:
      K.ff(Called<c, w, t, T>, h)
    case 4n:
      K.ff(Called<c, w, t, T>, h)
    case 5n:
      K.ff(Called<c, w, t, T>, h)
    case 6n:
      K.ff(Called<c, w, t, T>, h)
    case 7n:
      K.ff(Called<c, w, t, T>, h)
    case 8n:
      K.ff(Called<c, w, t, T>, h)
    case 9n:
      K.ff(Called<c, w, t, T>, h)
    case 10n:
      K.ff(Called<c, w, t, T>, h)
    case 11n:
      K.ff(Called<c, w, t, T>, h)
    case 12n:
      K.ff(Called<c, w, t, T>, h)
    case 13n:
      K.ff(Called<c, w, t, T>, h)
    case 14n:
      K.ff(Called<c, w, t, T>, h)
    case 15n:
      K.ff(Called<c, w, t, T>, h)
    case 16n:
      K.ff(Called<c, w, t, T>, h)
    case 17n:
      K.ff(Called<c, w, t, T>, h)
    case 18n:
      K.ff(Called<c, w, t, T>, h)
    case 19n:
      K.ff(Called<c, w, t, T>, h)
    case 20n:
      K.ff(Called<c, w, t, T>, h)
    case 21n:
      K.ff(Called<c, w, t, T>, h)
    case 22n:
      K.ff(Called<c, w, t, T>, h)
    case 23n:
      K.ff(Called<c, w, t, T>, h)
    case 24n+_:
      Empty.absurd(Called<c, w, t, T>, v)

def called(-c: St.Ctx, -w: Mg.Rows, +t: U32, +T: Bk.Term, h: K.Yes(E.Ref.is_call(t)), p: St.Is(c, w, t, T)) -> Called<c, w, t, T>:
  called_go(c, w, t, T, Mg.Knd(t), Equal.sym(U32, S.Ref.kind(t), U.U(Mg.Knd(t)), Equal.sym(U32, U32.from_nat(U32.to_nat(Te.and.of2(t))), Te.and.of2(t), U3.back(Te.and.of2(t)))), (%Equal.sym(U32, U32.from_nat(U32.to_nat(Te.and.of2(t))), Te.and.of2(t), U3.back(Te.and.of2(t))) : K.Yes(U32.is_lt(U32.sub(_, 1), 2)); h), Mg.Is.view.at(St.Ctx.N(c), w, t, T, p))

def next_app(
  -c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>,
  th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>,
  k: Called<c, w, h, H>
) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  match k:
    case Called{+mm, +a, +b, cc, +A, +B, r, pA, pB, hk, +eq}:
      -t2 = Mg.App.of(mm, A, B)
      -t1 = E.Spine.of(St.st(m), a, E.Args.arg{S.Quan.of(mm), b, xs})
      +tq = {%eq : Tights(tight, _); th : Tights(tight, t2)}
      %Equal.sym(S.View, S.Row.view(St.st(m), h), St.View.st(m, mm, a, b, cc), St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : Opened<c, w, m, tight, E.Spine.next(_, xs), Calls(ys, H)>
      %Equal.sym(Bk.Term, H, t2, eq) : Opened<c, w, m, tight, t1, Calls(ys, _)>
      %Sto.quan_quan(mm) : Opened<c, w, m, tight, t1, Calls(ys, Bk.Term.App{Mg.Quan.up(U32.to_nat(_)), A, B})>
      spine_of(c, w, m, tight, a, E.Args.arg{S.Quan.of(mm), b, xs}, A, Con{Call{Mg.Quan.of(S.Quan.of(mm)), B}, ys}, pA, By.bool(tight, tight2 => @h2: Tights(tight2, t2) -> Tights(tight2, A), h2 => K.le.zero(Mg.Term.loose(A), K.most_l(Mg.Term.loose(A), Mg.Term.loose(B), 0n, (%Equal.sym(Nat, Nat.max(Mg.Term.loose(A), Mg.Term.loose(B)), 0n, h2) : K.Yes(Nat.is_le(_, 0n)); {==}))), h2 => Unit{})(tq),
        Args.arg{S.Quan.of(mm), b, xs, B, ys, {==}, pB, By.bool(tight, tight3 => @h3: Tights(tight3, t2) -> Tights(tight3, B), h3 => K.le.zero(Mg.Term.loose(B), K.most_r(Mg.Term.loose(A), Mg.Term.loose(B), 0n, (%Equal.sym(Nat, Nat.max(Mg.Term.loose(A), Mg.Term.loose(B)), 0n, h3) : K.Yes(Nat.is_le(_, 0n)); {==}))), h3 => Unit{})(tq), Bi.keep_quan(mm), pa, {==}})

# only an application is a call
def open_go(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +tight: Bool, -r: E.Spine, -T: Bk.Term, o: Opened<c, w, m, tight, r, T>) -> Opened<c, w, m, tight, E.Spine.open(n, r), T>:
  match n o:
    case 0n o:
      o
    case 1n+p Opened{+h, +xs, False{}, +H, +ys, e, ec, ph, th, pa, eq}:
      %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, False{}}, e) : Opened<c, w, m, tight, E.Spine.open(1n+p, _), T>
      Opened{h, xs, False{}, H, ys, {==}, ec, ph, th, pa, eq}
    case 1n+p Opened{+h, +xs, True{}, +H, +ys, e, ec, ph, th, pa, eq}:
      %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, True{}}, e) : Opened<c, w, m, tight, E.Spine.open(1n+p, _), T>
      %eq : Opened<c, w, m, tight, E.Spine.open(p, E.Spine.next(S.Row.view(St.st(m), h), xs)), _>
      open_go(p, c, w, m, ok, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H), next_app(c, w, m, ok, tight, h, xs, H, ys, th, pa, called(c, w, h, H, ec, ph)))

# the head of the call h on xs, and all its arguments
def spine_open(
  n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>,
  ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>
) -> Opened<c, w, m, tight, E.Spine.open(n, E.Spine.of(St.st(m), h, xs)), Calls(ys, H)>:
  open_go(n, c, w, m, ok, tight, E.Spine.of(St.st(m), h, xs), Calls(ys, H), spine_of(c, w, m, tight, h, xs, H, ys, ph, th, pa))

def app_eq(-m: St.M, -T: Bk.Term, -q: Bk.Quan, -F: Bk.Term, -H: Bk.Term, -X: Bk.Term, a: St.May<m, {F == H : Bk.Term}>, b: St.May<m, {T == Bk.Term.App{q, F, X} : Bk.Term}>) -> St.May<m, {T == Bk.Term.App{q, H, X} : Bk.Term}>:
  match a b:
    case St.May.dead{_} _:
      a
    case St.May.yes{_} St.May.dead{_}:
      b
    case St.May.yes{e} St.May.yes{f}:
      St.May.yes{%e : {T == Bk.Term.App{q, _, X} : Bk.Term}; f}

# F, which H is while there are steps, on X
def app_ran(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: S.St & U32, -q: Bk.Quan, -F: Bk.Term, -H: Bk.Term, -X: Bk.Term,
  tf: Sl.Tight(F), tx: Sl.Tight(X), a: St.May<m1, {F == H : Bk.Term}>, g: Sl.made(c, w1, m1, r, Bk.Term.App{q, F, X})
) -> St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == Bk.Term.App{q, H, X} : Bk.Term}>:
  match g:
    case St.Ran{w2, +m2, +t, +T, e, ok, +l2, pt, ol, p, b}:
      St.Ran{w2, m2, t, T, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), pt, ol, {\{Sl.Made.is: e2 => (%Equal.sym(Bk.Term, T, Bk.Term.App{q, F, X}, e2) : Sl.Tight(_); %Equal.sym(Nat, Mg.Term.loose(F), 0n, tf) : {Nat.max(_, Mg.Term.loose(X)) == 0n : Nat}; tx); \{Sl.Made.rfl: e2 => (%Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e2) : Sl.Tight(_); {==}); \{}}} : @p2: Sl.Made<T, Bk.Term.App{q, F, X}> -> Sl.Tight(T)}(p),
        app_eq(m2, T, q, F, H, X, Sl.may_later(w1, m1, w2, m2, {F == H : Bk.Term}, l2, a), b)}

# r is H so far
def close_go(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), -xs: E.Args, -ys: List<&2, Call>, -r: S.St & U32, -H: Bk.Term, pa: Args.Is(c, w, xs, ys), g: St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == H : Bk.Term}>) -> St.Ran<c, w, m, E.Spine.close(xs, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>:
  match pa g:
    case Args.nil{e, h} g:
      %Equal.sym(E.Args, xs, E.Args.nil{}, e) : St.Ran<c, w, m, E.Spine.close(_, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>
      %Equal.sym(List<&2, Call>, ys, Nil{}, h) : St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == Calls(_, H) : Bk.Term}>
      g
    case Args.arg{+q, +x, rest, +X, more, e, +px, +tx, +hq, p, h} St.Ran{w1, +m1, +t, +F, er, +ok, +la, pt, _, tf, a}:
      %Equal.sym(E.Args, xs, E.Args.arg{q, x, rest}, e) : St.Ran<c, w, m, E.Spine.close(_, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>
      %Equal.sym(List<&2, Call>, ys, Con{Call{Mg.Quan.of(q), X}, more}, h) : St.Ran<c, w, m, E.Spine.close(E.Args.arg{q, x, rest}, r), R => Sl.Tight(R), R => {R == Calls(_, H) : Bk.Term}>
      %Equal.sym(S.St & U32, r, (St.st(m1), t), er) : St.Ran<c, w, m, E.Spine.close(E.Args.arg{q, x, rest}, _), R => Sl.Tight(R), R => {R == Calls(more, Bk.Term.App{Mg.Quan.of(q), H, X}) : Bk.Term}>
      close_go(c, w, m, hc, rest, more, S.Mk.app(St.st(m1), q, t, x), Bk.Term.App{Mg.Quan.of(q), H, X}, p,
        app_ran(c, w, m, w1, m1, la, S.Mk.app(St.st(m1), q, t, x), Mg.Quan.of(q), F, H, X, tf, tx, a,
          Sl.mk_app(c, w1, m1, ok, q, t, x, F, X, hq, pt, Sl.is_later(c, w, m, w1, m1, la, x, X, px), Jo.old(c, hc, t), Jo.old(c, hc, x))))
