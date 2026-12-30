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
import ./subst_terms.bend as Tm
import ./subst_bits.bend as Bi
import ./subst_join.bend as Jo
import ./kind_view.bend as Kv

# Calls
# =====
#
# A call as a head and its arguments (E.Spine). The kernel's term of it: Calls(ys, H).

type Call is Data:
  Call{q: Bk.Quan, x: Bk.Term}

# the calls of T on ys, the first one inside
def Calls(ys: List<&2, Call>, T: Bk.Term) -> Bk.Term:
  match ys:
    case Nil{}: T
    case Con{Call{q, x}, rest}: Calls(rest, Bk.Term.App{q, T, x})

# T needs no index, when tight says so
def Tights(tight: Bool, -T: Bk.Term) -> Data:
  match tight:
    case True{}: Sl.Tight(T)
    case False{}: Unit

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
    case Args.nil{e, h}: Args.nil{e, h}
    case Args.arg{+q, +x, +rest, +X, +more, e, px, tx, hq, p, h}: Args.arg{q, x, rest, X, more, e, Sl.is_later(c, w, m, w2, m2, a, x, X, px), tx, hq, args_later(c, w, m, w2, m2, a, tight, rest, more, p), h}

# r is a head and its arguments, which stand for T; the state is the same. call: whether the head is a call yet,
# which it is only when the walk had no step left
type Opened<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -tight: Bool, -r: E.Spine, -T: Bk.Term> is Data:
  Opened{
    h: U32, xs: E.Args, call: Bool, H: Bk.Term, ys: List<&2, Call>, e: {r == E.Spine{St.st(m), h, xs, call} : E.Spine},
    ec: {E.Ref.is_call(h) == call : Bool}, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>,
    eq: {Calls(ys, H) == T : Bk.Term}}

def spine_of(-c: St.Ctx, -w: Mg.Rows, +m: St.M, -tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>) -> Opened<c, w, m, tight, E.Spine.of(St.st(m), h, xs), Calls(ys, H)>:
  Opened{h, xs, E.Ref.is_call(h), H, ys, {==}, {==}, ph, th, pa, {==}}

# the parts of a call need no index
def tights_l(tight: Bool, -q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, h: Tights(tight, Bk.Term.App{q, A, B})) -> Tights(tight, A):
  match tight:
    case True{}: K.le.zero(Mg.Term.loose(A), Tm.most_l(Mg.Term.loose(A), Mg.Term.loose(B), 0n, (%Equal.sym(Nat, Mg.Most(Mg.Term.loose(A), Mg.Term.loose(B)), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))
    case False{}: Unit{}

def tights_r(tight: Bool, -q: Bk.Quan, +A: Bk.Term, +B: Bk.Term, h: Tights(tight, Bk.Term.App{q, A, B})) -> Tights(tight, B):
  match tight:
    case True{}: K.le.zero(Mg.Term.loose(B), Tm.most_r(Mg.Term.loose(A), Mg.Term.loose(B), 0n, (%Equal.sym(Nat, Mg.Most(Mg.Term.loose(A), Mg.Term.loose(B)), 0n, h) : {Nat.is_le(_, 0n) == True{} : Bool}; {==})))
    case False{}: Unit{}

def next_app(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>, th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>, +mm: U32, +a: U32, +b: U32, -cc: U32, +A: Bk.Term, +B: Bk.Term, r: Mg.Rowed<w, h, mm, a, b, cc, H>, pA: St.Is(c, w, a, A), pB: St.Is(c, w, b, B), +eq: {H == Bk.Term.App{Mg.Quan.of(mm), A, B} : Bk.Term}) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  +tq = {%eq : Tights(tight, _); th : Tights(tight, Bk.Term.App{Mg.Quan.of(mm), A, B})}
  %Equal.sym(S.View, S.Row.view(St.st(m), h), S.View{St.st(m), mm, a, b, cc}, St.view_is(c, w, m, ok, h, mm, a, b, cc, H, r)) : Opened<c, w, m, tight, E.Spine.next(_, xs), Calls(ys, H)>
  %Equal.sym(Bk.Term, H, Bk.Term.App{Mg.Quan.of(mm), A, B}, eq) : Opened<c, w, m, tight, E.Spine.of(St.st(m), a, E.Args.arg{S.Quan.of(mm), b, xs}), Calls(ys, _)>
  %Bi.quan_quan(mm) : Opened<c, w, m, tight, E.Spine.of(St.st(m), a, E.Args.arg{S.Quan.of(mm), b, xs}), Calls(ys, Bk.Term.App{Mg.Quan.up(U32.to_nat(_)), A, B})>
  spine_of(c, w, m, tight, a, E.Args.arg{S.Quan.of(mm), b, xs}, A, Con{Call{Mg.Quan.of(S.Quan.of(mm)), B}, ys}, pA, tights_l(tight, Mg.Quan.of(mm), A, B, tq), Args.arg{S.Quan.of(mm), b, xs, B, ys, {==}, pB, tights_r(tight, Mg.Quan.of(mm), A, B, tq), Bi.keep_quan(mm), pa, {==}})

def next_v1(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>, ok: St.Ok<c, w, m>, th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>, v: Mg.View2<St.Ctx.N(c), w, h, 1n, H>) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  match v:
    case Mg.View2{mm, a, b, cc, A, B, r, pA, pB, ok2, eq}: next_app(c, w, m, ok, tight, h, xs, H, ys, th, pa, mm, a, b, cc, A, B, r, pA, pB, eq)

def next_v2(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>, ok: St.Ok<c, w, m>, th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>, v: Mg.View2<St.Ctx.N(c), w, h, 2n, H>) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  match v:
    case Mg.View2{mm, a, b, cc, A, B, r, pA, pB, ok2, eq}: next_app(c, w, m, ok, tight, h, xs, H, ys, th, pa, mm, a, b, cc, A, B, r, pA, pB, eq)

# only an application is a call
def next_at_v(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>, th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>, -k: Nat, vw: Kv.KView<k>, hc: {U32.is_lt(U32.sub(U.U(k), 1), 2) == True{} : Bool}, v: Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(k), k, H)) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  match vw:
    case Kv.KV.f3{w0, _}: Kv.elim_k3(k, k0 => St.Ok<c, w, m> -> Tights(tight, H) -> Args.Of<c, w, tight, xs, ys> -> {U32.is_lt(U32.sub(U.U(k0), 1), 2) == True{} : Bool} -> Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(k0), k0, H) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, w0, ok0 => th0 => pa0 => _ => v0 => next_v1(c, w, m, tight, h, xs, H, ys, ok0, th0, pa0, v0), ok0 => th0 => pa0 => _ => v0 => next_v2(c, w, m, tight, h, xs, H, ys, ok0, th0, pa0, v0), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), _ => _ => _ => hc => _ => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc))(ok, th, pa, hc, v)
    case Kv.KV.f0{w0, _}: Kv.elim_k0(k, k0 => {U32.is_lt(U32.sub(U.U(k0), 1), 2) == True{} : Bool} -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, w0, hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc))(hc)
    case Kv.KV.f1{w0, _}: Kv.elim_k1(k, k0 => {U32.is_lt(U32.sub(U.U(k0), 1), 2) == True{} : Bool} -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, w0, hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc))(hc)
    case Kv.KV.f2{w0, _}: Kv.elim_k2(k, k0 => {U32.is_lt(U32.sub(U.U(k0), 1), 2) == True{} : Bool} -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, w0, hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc))(hc)
    case Kv.KV.f4{e, _}: Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, (%e : {U32.is_lt(U32.sub(U.U(_), 1), 2) == True{} : Bool}; hc))
    case Kv.KV.f5{w0, _}: Kv.elim_k5(k, k0 => {U32.is_lt(U32.sub(U.U(k0), 1), 2) == True{} : Bool} -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, w0, hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc), hc => Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, hc))(hc)
    case Kv.KV.f6{e, _}: Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, (%e : {U32.is_lt(U32.sub(U.U(_), 1), 2) == True{} : Bool}; hc))
    case Kv.KV.f7{w0, _}:
      match w0:
        case Kv.K7.k0{e}: Tm.no(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, (%e : {U32.is_lt(U32.sub(U.U(_), 1), 2) == True{} : Bool}; hc))
        case Kv.K7.k24{j, e}: Empty.absurd(Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>, (%e : Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(_), _, H); v))

def next_at(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, -H: Bk.Term, +ys: List<&2, Call>, th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>, +k: Nat, hc: {U32.is_lt(U32.sub(U.U(k), 1), 2) == True{} : Bool}, v: Mg.Viewed(St.Ctx.N(c), w, h, Mg.Form(k), k, H)) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  next_at_v(c, w, m, ok, tight, h, xs, H, ys, th, pa, k, Kv.k_view(k), hc, v)

# one argument of the call h
def spine_next(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>, hc: {E.Ref.is_call(h) == True{} : Bool}, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>) -> Opened<c, w, m, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H)>:
  next_at(c, w, m, ok, tight, h, xs, H, ys, th, pa, Mg.Knd(h), (%Bi.kind_u(h) : {U32.is_lt(U32.sub(_, 1), 2) == True{} : Bool}; hc), Mg.Is.view.at(St.Ctx.N(c), w, h, H, ph))

def open_go(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +tight: Bool, -r: E.Spine, -T: Bk.Term, o: Opened<c, w, m, tight, r, T>) -> Opened<c, w, m, tight, E.Spine.open(n, r), T>:
  match n o:
    case 0n o: o
    case 1n+p Opened{+h, +xs, False{}, +H, +ys, e, ec, ph, th, pa, eq}: %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, False{}}, e) : Opened<c, w, m, tight, E.Spine.open(1n+p, _), T>; Opened{h, xs, False{}, H, ys, {==}, ec, ph, th, pa, eq}
    case 1n+p Opened{+h, +xs, True{}, +H, +ys, e, ec, ph, th, pa, eq}: %Equal.sym(E.Spine, r, E.Spine{St.st(m), h, xs, True{}}, e) : Opened<c, w, m, tight, E.Spine.open(1n+p, _), T>; %eq : Opened<c, w, m, tight, E.Spine.open(p, E.Spine.next(S.Row.view(St.st(m), h), xs)), _>; open_go(p, c, w, m, ok, tight, E.Spine.next(S.Row.view(St.st(m), h), xs), Calls(ys, H), spine_next(c, w, m, ok, tight, h, xs, H, ys, ec, ph, th, pa))

# the head of the call h on xs, and all its arguments
def spine_open(n: Nat, -c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +tight: Bool, +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>, ph: St.Is(c, w, h, H), th: Tights(tight, H), pa: Args.Of<c, w, tight, xs, ys>) -> Opened<c, w, m, tight, E.Spine.open(n, E.Spine.of(St.st(m), h, xs)), Calls(ys, H)>:
  open_go(n, c, w, m, ok, tight, E.Spine.of(St.st(m), h, xs), Calls(ys, H), spine_of(c, w, m, tight, h, xs, H, ys, ph, th, pa))

def app_tight(-T: Bk.Term, -q: Bk.Quan, -F: Bk.Term, -X: Bk.Term, tf: Sl.Tight(F), tx: Sl.Tight(X), p: Sl.Made<T, Bk.Term.App{q, F, X}>) -> Sl.Tight(T):
  match p:
    case Sl.Made.is{e}: %Equal.sym(Bk.Term, T, Bk.Term.App{q, F, X}, e) : Sl.Tight(_); %Equal.sym(Nat, Mg.Term.loose(F), 0n, tf) : {Mg.Most(_, Mg.Term.loose(X)) == 0n : Nat}; tx
    case Sl.Made.rfl{e}: %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Sl.Tight(_); {==}

def app_eq(-m: St.M, -T: Bk.Term, -q: Bk.Quan, -F: Bk.Term, -H: Bk.Term, -X: Bk.Term, a: St.May<m, {F == H : Bk.Term}>, b: St.May<m, {T == Bk.Term.App{q, F, X} : Bk.Term}>) -> St.May<m, {T == Bk.Term.App{q, H, X} : Bk.Term}>:
  match a b:
    case St.May.dead{e} _: St.May.dead{e}
    case St.May.yes{_} St.May.dead{e}: St.May.dead{e}
    case St.May.yes{e} St.May.yes{f}: St.May.yes{%e : {T == Bk.Term.App{q, _, X} : Bk.Term}; f}

# F, which H is while there are steps, on X
def app_ran(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w1: Mg.Rows, -m1: St.M, +la: St.Later<w, m, w1, m1>, -r: S.St & U32, -q: Bk.Quan, -F: Bk.Term, -H: Bk.Term, -X: Bk.Term, tf: Sl.Tight(F), tx: Sl.Tight(X), a: St.May<m1, {F == H : Bk.Term}>, g: Sl.made(c, w1, m1, r, Bk.Term.App{q, F, X})) -> St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == Bk.Term.App{q, H, X} : Bk.Term}>:
  match g:
    case St.Ran{w2, +m2, +t, +T, e, ok, +l2, pt, ol, p, b}: St.Ran{w2, m2, t, T, e, ok, Sl.later_trans(w, m, w1, m1, w2, m2, la, l2), pt, ol, app_tight(T, q, F, X, tf, tx, p), app_eq(m2, T, q, F, H, X, Sl.may_later(w1, m1, w2, m2, {F == H : Bk.Term}, l2, a), b)}

# r is H so far
def close_go(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +hc: Su.Checks(c), -xs: E.Args, -ys: List<&2, Call>, -r: S.St & U32, -H: Bk.Term, pa: Args.Is(c, w, xs, ys), g: St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == H : Bk.Term}>) -> St.Ran<c, w, m, E.Spine.close(xs, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>:
  match pa g:
    case Args.nil{e, h} g: %Equal.sym(E.Args, xs, E.Args.nil{}, e) : St.Ran<c, w, m, E.Spine.close(_, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>; %Equal.sym(List<&2, Call>, ys, Nil{}, h) : St.Ran<c, w, m, r, R => Sl.Tight(R), R => {R == Calls(_, H) : Bk.Term}>; g
    case Args.arg{+q, +x, rest, +X, more, e, +px, +tx, +hq, p, h} St.Ran{w1, +m1, +t, +F, er, +ok, +la, pt, ol, tf, a}: %Equal.sym(E.Args, xs, E.Args.arg{q, x, rest}, e) : St.Ran<c, w, m, E.Spine.close(_, r), R => Sl.Tight(R), R => {R == Calls(ys, H) : Bk.Term}>; %Equal.sym(List<&2, Call>, ys, Con{Call{Mg.Quan.of(q), X}, more}, h) : St.Ran<c, w, m, E.Spine.close(E.Args.arg{q, x, rest}, r), R => Sl.Tight(R), R => {R == Calls(_, H) : Bk.Term}>; %Equal.sym(S.St & U32, r, (St.st(m1), t), er) : St.Ran<c, w, m, E.Spine.close(E.Args.arg{q, x, rest}, _), R => Sl.Tight(R), R => {R == Calls(more, Bk.Term.App{Mg.Quan.of(q), H, X}) : Bk.Term}>; close_go(c, w, m, hc, rest, more, S.Mk.app(St.st(m1), q, t, x), Bk.Term.App{Mg.Quan.of(q), H, X}, p, app_ran(c, w, m, w1, m1, la, S.Mk.app(St.st(m1), q, t, x), Mg.Quan.of(q), F, H, X, tf, tx, a, Sl.mk_app(c, w1, m1, ok, q, t, x, F, X, hq, pt, Sl.is_later(c, w, m, w1, m1, la, x, X, px), Jo.old(c, hc, t), Jo.old(c, hc, x))))

# h on the arguments xs
def spine_close(-c: St.Ctx, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +hc: Su.Checks(c), +h: U32, +xs: E.Args, +H: Bk.Term, +ys: List<&2, Call>, ph: St.Is(c, w, h, H), th: Sl.Tight(H), pa: Args.Is(c, w, xs, ys)) -> St.Ran<c, w, m, E.Spine.close(xs, (St.st(m), h)), R => Sl.Tight(R), R => {R == Calls(ys, H) :
  Bk.Term}>: close_go(c, w, m, hc, xs, ys, (St.st(m), h), H, pa, St.Ran{w, m, h, H, {==}, ok, Sl.later_refl(w, m), ph, Jo.old(c, hc, h), th, St.May.yes{{==}}})
