import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../eval.bend as E
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./spine.bend as Sp
import ./live_theory.bend as Lt
import ./live_rel.bend as R
import ./live_comp.bend as Cp
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou

# Whether a call may be there
# ===========================

# Calls of the kernel
# -------------------

def Args(ys: List<&2, Sp.Call>, zs: List<&2, Ev.Arg>) -> List<&2, Ev.Arg>:
  match ys:
    case Nil{}:
      zs
    case Con{Sp.Call{q, x}, rest}:
      Con{Ev.Arg{q, x}, Args(rest, zs)}

def calls_args(ys: List<&2, Sp.Call>, -T: Bk.Term, -zs: List<&2, Ev.Arg>) -> {Ev.Term.args(Sp.Calls(ys, T), zs) == Ev.Term.args(T, Args(ys, zs)) : List<&2, Ev.Arg>}:
  match ys:
    case Nil{}:
      {==}
    case Con{Sp.Call{q, x}, rest}:
      calls_args(rest, Bk.Term.App{q, T, x}, zs)

def calls_head(ys: List<&2, Sp.Call>, -T: Bk.Term) -> {Ev.Term.head(Sp.Calls(ys, T)) == Ev.Term.head(T) : Bk.Term}:
  match ys:
    case Nil{}:
      {==}
    case Con{Sp.Call{q, x}, rest}:
      calls_head(rest, Bk.Term.App{q, T, x})

def calls_below(ys: List<&2, Sp.Call>, +T: Bk.Term, h: R.Tr(Mg.Term.below(Sp.Calls(ys, T), 0n))) -> R.Tr(Mg.Term.below(T, 0n)):
  match ys:
    case Nil{}:
      h
    case Con{Sp.Call{+q, +x}, rest}:
      K.and.l(Mg.Term.below(T, 0n), Mg.Term.below(x, 0n), calls_below(rest, Bk.Term.App{q, T, x}, h))

def live_nat(+a: U32) -> R.Bl(S.Quan.live(a), Ev.Quan.live(Mg.Quan.up(U32.to_nat(a)))):
  {\{Zero: e2 => +f2 => (%Cp.quan_eq(a, 0n, R.u_to(a), e2) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.up(0n))); {==}); \{Succ: \{Zero: e2 => +f2 => (%Cp.quan_eq(a, 1n, R.u_to(a), e2) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.up(1n))); {==}); \{Succ: +k => e2 => +f2 => (%Cp.quan_eq(a, 2n+k, R.u_to(a), e2) : R.Bl(S.Quan.live(_), True{}); %Equal.sym(Bool, U32.is_zero(U.U(2n+k)), False{}, U321.succ.zero(1n+k, f2)) : R.Bl(Bool.not(_), True{}); {==}); \{}}}; \{}}} : @n2: Nat -> @e2: {U32.to_nat(a) == n2 : Nat} -> @+f2: R.Tr(N.fits(32n, n2)) -> R.Bl(S.Quan.live(a), Ev.Quan.live(Mg.Quan.up(n2)))}(U32.to_nat(a), {==}, Dou.fits.u32(a))

# Columns
# -------

def Bools() -> Data:
  List<&2, Bool>

def Drop(j: Nat, xs: Bools) -> Bools:
  match j xs:
    case 0n xs:
      xs
    case 1n+p Nil{}:
      xs
    case 1n+p Con{_, rest}:
      Drop(p, rest)

def drop_at(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> {Lv.Cols.at(xs, j) == Some{c} : Maybe<&2, Bool>}:
  match j xs:
    case 0n Nil{}:
      %Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), xs, Con{c, r}, h) : {None{} == _ : Maybe<&2, Bool>}
      {==}
    case 0n Con{x, rest}:
      Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), Con{x, rest}, Con{c, r}, h)
    case 1n+p Nil{}:
      Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), xs, Con{c, r}, h)
    case 1n+p Con{_, rest}:
      drop_at(p, rest, c, r, h)

def tail(xs: Bools) -> Bools:
  match xs:
    case Nil{}:
      xs
    case Con{_, rest}:
      rest

def drop_next(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> {Drop(1n+j, xs) == r : Bools}:
  match j xs:
    case 0n Nil{}:
      Equal.cong(Bools, Bools, tail, xs, Con{c, r}, h)
    case 0n Con{_, _}:
      Equal.cong(Bools, Bools, tail, xs, Con{c, r}, h)
    case 1n+p Nil{}:
      Equal.cong(Bools, Bools, tail, xs, Con{c, r}, h)
    case 1n+p Con{_, rest}:
      drop_next(p, rest, c, r, h)

def IsCon(xs: Bools) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

def drop_le(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> R.Tr(Nat.is_le(1n+j, List.length(&2, Bool, xs))):
  match j xs:
    case 0n Nil{}:
      K.ff(R.Tr(False{}), Equal.cong(Bools, Bool, IsCon, xs, Con{c, r}, h))
    case 0n Con{_, rest}:
      K.le.of_zero(List.length(&2, Bool, rest))
    case 1n+p Nil{}:
      K.ff(R.Tr(False{}), Equal.cong(Bools, Bool, IsCon, xs, Con{c, r}, h))
    case 1n+p Con{_, rest}:
      drop_le(p, rest, c, r, h)

def inc_to(+a: U32, +h: R.Tr(N.fits(32n, 1n+U32.to_nat(a)))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  +n = U32.to_nat(a)
  %R.u_to(a) : {U32.to_nat(U32.inc(_)) == 1n+n : Nat}
  U321.to.from(1n+n, h)

# Arguments
# ---------

def Ord(way: Nat) -> Cmp:
  match way:
    case 0n:
      EQ{}
    case 1n:
      LT{}
    case _:
      GT{}

def Eo(-a: Cmp, -b: Cmp) -> Data:
  {a == b : Cmp}

type Argd<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Order, -V: Cmp> is Data:
  Argd{-w2: Mg.Rows, m2: St.M, way: Nat, bad: L.Path, e: {r == L.Order{St.st(m2), way, bad} : L.Order}, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, q: St.May<m2, Eo(V, Ord(way))>}

def fit_ord(way: Nat, -bad: L.Path) -> Eo(Lv.Walked.cmp(Cp.Fit(Cp.Md.cmp{}, way, bad)), Ord(way)):
  match way:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+k:
      {==}

def comp_arg(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Order, -G: Lv.Guard, +j: U32, -g: L.Guard, -X: Bk.Term, +eg: {R.pt(L.Guard.pat(g, j)) == Lv.Guard.pat(G, U32.to_nat(j)) : Lv.Pat},
  z: Cp.Compd<c, w, m, r, Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Md.cmp{}>) -> Argd<c, w, m, r, Lv.Pat.cmp(Lv.Guard.pat(G, U32.to_nat(j)), G, U32.to_nat(j), Nil{}, X)>:
  match z:
    case Cp.Compd{w2, +m2, +way, bad, e, _, ok, la, q}:
      Argd{w2, m2, way, bad, e, ok, la, Cp.may_map(m2, Cp.We(Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Fit(Cp.Md.cmp{}, way, bad)), Eo(Lv.Pat.cmp(Lv.Guard.pat(G, U32.to_nat(j)), G, U32.to_nat(j), Nil{}, X), Ord(way)),
        h => (%eg : Eo(Lv.Pat.cmp(_, G, U32.to_nat(j), Nil{}, X), Ord(way)); Equal.trans(Cmp, Lv.Pat.cmp(R.pt(L.Guard.pat(g, j)), G, U32.to_nat(j), Nil{}, X), Lv.Walked.cmp(Cp.Fit(Cp.Md.cmp{}, way, bad)), Ord(way), Equal.cong(Lv.Walked, Cmp, Lv.Walked.cmp, Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Fit(Cp.Md.cmp{}, way, bad), h), fit_ord(way, bad))), q)}

# what a way of L.Down says
def Dq(way: Nat, -ys: List<&2, Sp.Call>, -G: Lv.Guard, -j: Nat) -> Data:
  match way:
    case 0n:
      Eo(Lv.Arg.descend(Args(ys, Nil{}), G, j), LT{})
    case 1n:
      Unit
    case _:
      Empty

def dq_way(way: Nat, -ys: List<&2, Sp.Call>, -G: Lv.Guard, -j: Nat, d: Dq(way, ys, G, j)) -> Eo(Lv.Arg.descend.pick(Ord(way), u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{}):
  match way:
    case 0n:
      d
    case 1n:
      {==}
    case 2n+k:
      Empty.absurd(Eo(GT{}, LT{}), d)

def said_if(-w: Mg.Rows, -m: St.M, -A: Data, -B: Data, -D: Data, b: Bool, f: A -> B -> D, a: St.May<m, A>, q: St.If<b, St.May<m, B>>) -> St.If<b, St.May<m, D>>:
  match a q:
    case a St.If.no{_}:
      q
    case St.May.dead{_} St.If.yes{_}:
      St.If.yes{a}
    case St.May.yes{_} St.If.yes{St.May.dead{_}}:
      q
    case St.May.yes{a} St.If.yes{St.May.yes{b}}:
      St.If.yes{St.May.yes{f(a, b)}}

def down_dead(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Q: Data, -s: S.St, z: Sl.Halted<c, w, m, s>) -> St.Said<c, w, m, (s, False{}), Q>:
  match z:
    case Sl.Halted{m2, e, ok, la, _}:
      %Equal.sym(S.St, s, St.st(m2), e) : St.Said<c, w, m, (_, False{}), Q>
      St.Said{w, m2, False{}, {==}, ok, la, St.If.no{{==}}}

def down_fits(+j: Nat, +xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}, f: R.Tr(N.fits(32n, List.length(&2, Bool, xs)))) -> R.Tr(N.fits(32n, 1n+j)):
  N.fits.le(32n, 1n+j, List.length(&2, Bool, xs), drop_le(j, xs, c, r, h), f)

type Cons<-c: St.Ctx, -w: Mg.Rows, -q: U32, -x: U32, -rest: E.Args, -ys: List<&2, Sp.Call>> is Data:
  Cons{X: Bk.Term, more: List<&2, Sp.Call>, px: St.Is(c, w, x, X), p: Sp.Args.Of<c, w, False{}, rest, more>, h: {ys == Con{Sp.Call{Mg.Quan.of(q), X}, more} : List<&2, Sp.Call>}}

def arg_q(xs: E.Args) -> U32:
  match xs:
    case E.Args.nil{}:
      0
    case E.Args.arg{q, _, _}:
      q

def arg_x(xs: E.Args) -> U32:
  match xs:
    case E.Args.nil{}:
      0
    case E.Args.arg{_, x, _}:
      x

def arg_rest(xs: E.Args) -> E.Args:
  match xs:
    case E.Args.nil{}:
      xs
    case E.Args.arg{_, _, rest}:
      rest

def arg_some(xs: E.Args) -> Bool:
  match xs:
    case E.Args.nil{}:
      False{}
    case E.Args.arg{_, _, _}:
      True{}

def args_cons(-c: St.Ctx, -w: Mg.Rows, -q: U32, -x: U32, -rest: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, E.Args.arg{q, x, rest}, ys>) -> Cons<c, w, q, x, rest, ys>:
  match pa:
    case Sp.Args.nil{e, _}:
      K.ft(Cons<c, w, q, x, rest, ys>, Equal.cong(E.Args, Bool, arg_some, E.Args.arg{q, x, rest}, E.Args.nil{}, e))
    case Sp.Args.arg{q2, x2, rest2, X, more, +e, px, _, _, p, h}:
      %Equal.sym(U32, q, q2, Equal.cong(E.Args, U32, arg_q, E.Args.arg{q, x, rest}, E.Args.arg{q2, x2, rest2}, e)) : Cons<c, w, _, x, rest, ys>
      %Equal.sym(U32, x, x2, Equal.cong(E.Args, U32, arg_x, E.Args.arg{q, x, rest}, E.Args.arg{q2, x2, rest2}, e)) : Cons<c, w, q2, _, rest, ys>
      %Equal.sym(E.Args, rest, rest2, Equal.cong(E.Args, E.Args, arg_rest, E.Args.arg{q, x, rest}, E.Args.arg{q2, x2, rest2}, e)) : Cons<c, w, q2, x2, _, ys>
      Cons{X, more, px, p, h}

def down_arg(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -q: U32, -x: U32, -rest: E.Args, -ys: List<&2, Sp.Call>, -G: Lv.Guard, -j: Nat, -F: L.Down -> S.St & Bool, -more: Bools, -r: L.Order, z: Cons<c, w, q, x, rest, ys>,
  a: @X: Bk.Term -> @px: St.Is(c, w, x, X) -> Argd<c, w, m, r, Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X})>,
  k: @ys2: List<&2, Sp.Call> -> @p2: Sp.Args.Of<c, w, False{}, rest, ys2> -> @-w2: Mg.Rows -> @m2: St.M -> @ok: St.Ok<c, w2, m2> -> @la: St.Later<w, m, w2, m2> -> @way: Nat -> St.Said<c, w2, m2, F(L.Down{way, St.st(m2), rest, more}), Dq(way, ys2, G, 1n+j)>
) -> St.Said<c, w, m, F(L.Down.next(r, rest, more)), Dq(0n, ys, G, j)>:
  match z:
    case Cons{+X, +ys2, px, p, h}:
      %Equal.sym(List<&2, Sp.Call>, ys, Con{Sp.Call{Mg.Quan.of(q), X}, ys2}, h) : St.Said<c, w, m, F(L.Down.next(r, rest, more)), Dq(0n, _, G, j)>
      {\{Argd: w22 => +m22 => +way2 => bad => e => ok3 => +la3 => q3 => (%Equal.sym(L.Order, r, L.Order{St.st(m22), way2, bad}, e) : St.Said<c, w, m, F(L.Down.next(_, rest, more)), Eo(Lv.Arg.descend.pick(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), u => Lv.Arg.descend(Args(ys2, Nil{}), G, 1n+j)), LT{})>; {\{St.Said: w3 => +m3 => +b => e2 => ok2 => +la2 => q2 => St.Said{w3, m3, b, e2, ok2, Sl.later_trans(w, m, w22, m22, w3, m3, la3, la2), said_if(w3, m3, Eo(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), Ord(way2)), Dq(way2, ys2, G, 1n+j), Eo(Lv.Arg.descend.pick(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), u => Lv.Arg.descend(Args(ys2, Nil{}), G, 1n+j)), LT{}), b, h2 => d => (%Equal.sym(Cmp, Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), Ord(way2), h2) : Eo(Lv.Arg.descend.pick(_, u2 => Lv.Arg.descend(Args(ys2, Nil{}), G, 1n+j)), LT{}); dq_way(way2, ys2, G, 1n+j, d)), Sl.may_later(w22, m22, w3, m3, Eo(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), Ord(way2)), la2, q3), q2)}; \{}} : @z2: St.Said<c, w22, m22, F(L.Down{way2, St.st(m22), rest, more}), Dq(way2, ys2, G, 1n+j)> -> St.Said<c, w, m, F(L.Down{way2, St.st(m22), rest, more}), Eo(Lv.Arg.descend.pick(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), u => Lv.Arg.descend(Args(ys2, Nil{}), G, 1n+j)), LT{})>}(k(ys2, p)(w22, m22, ok3, la3, way2))); \{}} : @z3: Argd<c, w, m, r, Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X})> -> St.Said<c, w, m, F(L.Down.next(r, rest, more)), Eo(Lv.Arg.descend.pick(Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), u3 => Lv.Arg.descend(Args(ys2, Nil{}), G, 1n+j)), LT{})>}(a(X, px))

def down(n: Nat, way: Nat, xs: E.Args, cols: Bools, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +fa: R.Tr(N.fits(32n, List.length(&2, Bool, L.Guard.cols(g)))), +j: U32, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, xs, ys>,
  +hd: {Drop(U32.to_nat(j), L.Guard.cols(g)) == cols : Bools}
) -> St.Said<c, w, m, L.Down.go(n, L.Down{way, St.st(m), xs, cols}, g, l, j), Dq(way, ys, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j))>:
  match n way xs cols:
    case 0n way xs cols:
      down_dead(c, w, m, Dq(way, ys, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n+p 1n xs cols:
      St.Said{w, m, True{}, {==}, ok, Sl.later_refl(w, m), St.If.yes{St.May.yes{Unit{}}}}
    case 1n+p 2n+way xs cols:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p 0n E.Args.nil{} cols:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p 0n E.Args.arg{_, _, _} Nil{}:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p 0n E.Args.arg{+q, +x, +rest} Con{+col, +more}:
      down_arg(c, w, m, q, x, rest, ys, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), d => L.Down.go(p, d, g, l, U32.inc(j)), more,
        L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), args_cons(c, w, q, x, rest, ys, pa),
        X => px => (%{\{L.Guard: _ => _ => _ => _ => _ => {==}; \{}} : @g2: L.Guard -> Eo(Lv.Arg.cmp.of(Lv.Cols.at(L.Guard.cols(g2), U32.to_nat(j)), Ev.Quan.live(Mg.Quan.of(q)), u4 => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, k), U32.to_nat(j), Nil{}, X)), Lv.Arg.cmp(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g2, k), U32.to_nat(j), Ev.Arg{Mg.Quan.of(q), X}))}(g) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), _>; %Equal.sym(Maybe<&2, Bool>, Lv.Cols.at(L.Guard.cols(g), U32.to_nat(j)), Some{col}, drop_at(U32.to_nat(j), L.Guard.cols(g), col, more, hd)) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), Lv.Arg.cmp.of(_, Ev.Quan.live(Mg.Quan.of(q)), u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>; %live_nat(S.Quan.of(q)) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), Lv.Arg.cmp.of(Some{col}, _, u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>; {\{True: \{True: comp_arg(c, w, m, L.Comp.run(S.Steps.of(j), L.Comp.piece{St.st(m), L.Guard.pat(g, j), L.Path.nil{}, x}, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), j, g, X, R.gd_pat(St.Ctx.N(c), St.Ctx.ds(c), i, g, k, j), Cp.comp(S.Steps.of(j), Cp.Jb.piece{L.Guard.pat(g, j), L.Path.nil{}, x, X}, c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, px)); \{False: Argd{w, m, 2n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}; \{}}}; \{False: \{True: Argd{w, m, 2n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}; \{False: Argd{w, m, 0n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}; \{}}}; \{}}} : @col2: Bool -> @live2: Bool -> Argd<c, w, m, L.Down.arg(L.Bool.same(col2, live2), live2, St.st(m), x, g, l, j), Lv.Arg.cmp.of(Some{col2}, live2, u3 => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>}(col, S.Quan.live(S.Quan.of(q)))),
        ys2 => p2 => w2 => +m2 => ok2 => la => way =>
          (%inc_to(j, down_fits(U32.to_nat(j), L.Guard.cols(g), col, more, hd, fa)) : St.Said<c, w2, m2, L.Down.go(p, L.Down{way, St.st(m2), rest, more}, g, l, U32.inc(j)), Dq(way, ys2, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), _)>;
            down(p, way, rest, more, c, i, hc, no, g, k, l, hu, ho, fa, U32.inc(j), w2, m2, ok2, ys2, Sp.args_later(c, w, m, w2, m2, la, False{}, rest, ys2, p2), (%Equal.sym(Nat, U32.to_nat(U32.inc(j)), 1n+U32.to_nat(j), inc_to(j, down_fits(U32.to_nat(j), L.Guard.cols(g), col, more, hd, fa))) : {Drop(_, L.Guard.cols(g)) == more : Bools}; drop_next(U32.to_nat(j), L.Guard.cols(g), col, more, hd)))))
