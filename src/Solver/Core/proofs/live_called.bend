import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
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

# Quantities
# ----------

def live_go(n: Nat, -a: U32, u: {U.U(U32.to_nat(a)) == a : U32}, e: {U32.to_nat(a) == n : Nat}, +f: R.Tr(N.fits(32n, n))) -> R.Bl(S.Quan.live(a), Ev.Quan.live(Mg.Quan.up(n))):
  match n:
    case 0n:
      %Cp.quan_eq(a, 0n, u, e) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.up(0n)))
      {==}
    case 1n+0n:
      %Cp.quan_eq(a, 1n, u, e) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.up(1n)))
      {==}
    case 1n+1n++k:
      %Cp.quan_eq(a, 2n+k, u, e) : R.Bl(S.Quan.live(_), True{})
      %Equal.sym(Bool, U32.is_zero(U.U(2n+k)), False{}, Ix.succ.zero(1n+k, f)) : R.Bl(Bool.not(_), True{})
      {==}

def live_nat(+a: U32) -> R.Bl(S.Quan.live(a), Ev.Quan.live(Mg.Quan.up(U32.to_nat(a)))):
  live_go(U32.to_nat(a), a, R.u_to(a), {==}, A.fits.u32(a))

# Columns
# -------

def Bools() -> Data:
  List<&2, Bool>

def Drop(j: Nat, xs: Bools) -> Bools:
  match j xs:
    case 0n xs:
      xs
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{x, rest}:
      Drop(p, rest)

def drop_at(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> {Lv.Cols.at(xs, j) == Some{c} : Maybe<&2, Bool>}:
  match j xs:
    case 0n Nil{}:
      %Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), Nil{}, Con{c, r}, h) : {None{} == _ : Maybe<&2, Bool>}
      {==}
    case 0n Con{x, rest}:
      Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), Con{x, rest}, Con{c, r}, h)
    case 1n+p Nil{}:
      Equal.cong(Bools, Maybe<&2, Bool>, x => Lv.Cols.at(x, 0n), Nil{}, Con{c, r}, h)
    case 1n+p Con{x, rest}:
      drop_at(p, rest, c, r, h)

def tail(xs: Bools) -> Bools:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      rest

def drop_next(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> {Drop(1n+j, xs) == r : Bools}:
  match j xs:
    case 0n Nil{}:
      Equal.cong(Bools, Bools, tail, Nil{}, Con{c, r}, h)
    case 0n Con{x, rest}:
      Equal.cong(Bools, Bools, tail, Con{x, rest}, Con{c, r}, h)
    case 1n+p Nil{}:
      Equal.cong(Bools, Bools, tail, Nil{}, Con{c, r}, h)
    case 1n+p Con{x, rest}:
      drop_next(p, rest, c, r, h)

def IsCon(xs: Bools) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      True{}

def drop_le(j: Nat, xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}) -> R.Tr(Nat.is_le(1n+j, List.length(&2, Bool, xs))):
  match j xs:
    case 0n Nil{}:
      K.ff(R.Tr(False{}), Equal.cong(Bools, Bool, IsCon, Nil{}, Con{c, r}, h))
    case 0n Con{x, rest}:
      K.le.of_zero(List.length(&2, Bool, rest))
    case 1n+p Nil{}:
      K.ff(R.Tr(False{}), Equal.cong(Bools, Bool, IsCon, Nil{}, Con{c, r}, h))
    case 1n+p Con{x, rest}:
      drop_le(p, rest, c, r, h)

def inc_to(+a: U32, +h: R.Tr(N.fits(32n, 1n+U32.to_nat(a)))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  +n = U32.to_nat(a)
  %R.u_to(a) : {U32.to_nat(U32.inc(_)) == 1n+n : Nat}
  Ix.to.from(1n+n, h)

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

def comp_ord(-G: Lv.Guard, +j: U32, -g: L.Guard, -X: Bk.Term, -way: Nat, -bad: L.Path, eg: {R.pt(L.Guard.pat(g, j)) == Lv.Guard.pat(G, U32.to_nat(j)) : Lv.Pat}, eo: Eo(Lv.Walked.cmp(Cp.Fit(Cp.Md.cmp{}, way, bad)), Ord(way)), h: Cp.We(Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Fit(Cp.Md.cmp{}, way, bad))) ->
  Eo(Lv.Pat.cmp(Lv.Guard.pat(G, U32.to_nat(j)), G, U32.to_nat(j), Nil{}, X), Ord(way)):
  %eg : Eo(Lv.Pat.cmp(_, G, U32.to_nat(j), Nil{}, X), Ord(way))
  Equal.trans(Cmp, Lv.Pat.cmp(R.pt(L.Guard.pat(g, j)), G, U32.to_nat(j), Nil{}, X), Lv.Walked.cmp(Cp.Fit(Cp.Md.cmp{}, way, bad)), Ord(way),
    Equal.cong(Lv.Walked, Cmp, Lv.Walked.cmp, Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Fit(Cp.Md.cmp{}, way, bad), h), eo)

def comp_arg(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Order, -G: Lv.Guard, +j: U32, -g: L.Guard, -X: Bk.Term, +eg: {R.pt(L.Guard.pat(g, j)) == Lv.Guard.pat(G, U32.to_nat(j)) : Lv.Pat},
  z: Cp.Compd<c, w, m, r, Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Md.cmp{}>) -> Argd<c, w, m, r, Lv.Pat.cmp(Lv.Guard.pat(G, U32.to_nat(j)), G, U32.to_nat(j), Nil{}, X)>:
  match z:
    case Cp.Compd{w2, +m2, +way, bad, e, wl, ok, la, q}:
      Argd{w2, m2, way, bad, e, ok, la, Cp.may_map(m2, Cp.We(Lv.Pat.walk(R.pt(L.Guard.pat(g, j)), 1n, Lv.Walk.cmp{}, G, U32.to_nat(j), Nil{}, X), Cp.Fit(Cp.Md.cmp{}, way, bad)), Eo(Lv.Pat.cmp(Lv.Guard.pat(G, U32.to_nat(j)), G, U32.to_nat(j), Nil{}, X), Ord(way)),
        h => comp_ord(G, j, g, X, way, bad, eg, fit_ord(way, bad), h), q)}

def arg_go(col: Bool, live: Bool, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +j: U32, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X)) ->
  Argd<c, w, m, L.Down.arg(L.Bool.same(col, live), live, St.st(m), x, g, l, j), Lv.Arg.cmp.of(Some{col}, live, u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>:
  match col live:
    case True{} True{}:
      comp_arg(c, w, m, L.Comp.run(S.Steps.of(j), L.Comp.piece{St.st(m), L.Guard.pat(g, j), L.Path.nil{}, x}, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), j, g, X, R.gd_pat(St.Ctx.N(c), St.Ctx.ds(c), i, g, k, j),
        Cp.comp(S.Steps.of(j), Cp.Jb.piece{L.Guard.pat(g, j), L.Path.nil{}, x, X}, c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, px))
    case True{} False{}:
      Argd{w, m, 2n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}
    case False{} True{}:
      Argd{w, m, 2n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}
    case False{} False{}:
      Argd{w, m, 0n, L.Path.nil{}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}

def arg_open(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -k: Nat, -j: Nat, -q: Bk.Quan, -X: Bk.Term) ->
  Eo(Lv.Arg.cmp.of(Lv.Cols.at(L.Guard.cols(g), j), Ev.Quan.live(q), u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(N, ds, i, g, k), j), R.gd(N, ds, i, g, k), j, Nil{}, X)), Lv.Arg.cmp(R.gd(N, ds, i, g, k), j, Ev.Arg{q, X})):
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      {==}

# the kernel's comparison of the argument x at the column j, whose liveness is col
def arg_is(-c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), +j: U32, -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +q: U32, +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X),
  +col: Bool, -r: Bools, h: {Drop(U32.to_nat(j), L.Guard.cols(g)) == Con{col, r} : Bools}
) -> Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), Lv.Arg.cmp(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Ev.Arg{Mg.Quan.of(q), X})>:
  %arg_open(St.Ctx.N(c), St.Ctx.ds(c), i, g, k, U32.to_nat(j), Mg.Quan.of(q), X) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), _>
  %Equal.sym(Maybe<&2, Bool>, Lv.Cols.at(L.Guard.cols(g), U32.to_nat(j)), Some{col}, drop_at(U32.to_nat(j), L.Guard.cols(g), col, r, h)) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), Lv.Arg.cmp.of(_, Ev.Quan.live(Mg.Quan.of(q)), u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>
  %live_nat(S.Quan.of(q)) : Argd<c, w, m, L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), Lv.Arg.cmp.of(Some{col}, _, u => Lv.Pat.cmp(Lv.Guard.pat(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j)), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Nil{}, X))>
  arg_go(col, S.Quan.live(S.Quan.of(q)), c, i, hc, no, g, k, l, hu, ho, j, w, m, ok, x, X, px)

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

def dq_go(way: Nat, -V: Cmp, -ys: List<&2, Sp.Call>, -G: Lv.Guard, -j: Nat, h: Eo(V, Ord(way)), d: Dq(way, ys, G, j)) -> Eo(Lv.Arg.descend.pick(V, u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{}):
  %Equal.sym(Cmp, V, Ord(way), h) : Eo(Lv.Arg.descend.pick(_, u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{})
  dq_way(way, ys, G, j, d)

def said_if(-w: Mg.Rows, -m: St.M, -A: Data, -B: Data, -D: Data, b: Bool, f: A -> B -> D, a: St.May<m, A>, q: St.If<b, St.May<m, B>>) -> St.If<b, St.May<m, D>>:
  match a q:
    case a St.If.no{e}:
      St.If.no{e}
    case St.May.dead{e} St.If.yes{q}:
      St.If.yes{St.May.dead{e}}
    case St.May.yes{a} St.If.yes{St.May.dead{e}}:
      St.If.yes{St.May.dead{e}}
    case St.May.yes{a} St.If.yes{St.May.yes{b}}:
      St.If.yes{St.May.yes{f(a, b)}}

# r in a later state, where A held before
def said_up(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -r: S.St & Bool, -A: Data, -B: Data, -D: Data, f: A -> B -> D, la: St.Later<w, m, w2, m2>, a: St.May<m2, A>, z: St.Said<c, w2, m2, r, B>) -> St.Said<c, w, m, r, D>:
  match z:
    case St.Said{w3, +m3, +b, e, ok, +la2, q}:
      St.Said{w3, m3, b, e, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), said_if(w3, m3, A, B, D, b, f, Sl.may_later(w2, m2, w3, m3, A, la2, a), q)}

def down_then(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Order, -V: Cmp, -xs: E.Args, -cols: Bools, -F: L.Down -> S.St & Bool, -ys: List<&2, Sp.Call>, -G: Lv.Guard, -j: Nat, z: Argd<c, w, m, r, V>,
  k: @-w2: Mg.Rows -> @m2: St.M -> @ok: St.Ok<c, w2, m2> -> @la: St.Later<w, m, w2, m2> -> @way: Nat -> St.Said<c, w2, m2, F(L.Down{way, St.st(m2), xs, cols}), Dq(way, ys, G, j)>
) -> St.Said<c, w, m, F(L.Down.next(r, xs, cols)), Eo(Lv.Arg.descend.pick(V, u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{})>:
  match z:
    case Argd{w2, +m2, +way, bad, e, ok, +la, q}:
      %Equal.sym(L.Order, r, L.Order{St.st(m2), way, bad}, e) : St.Said<c, w, m, F(L.Down.next(_, xs, cols)), Eo(Lv.Arg.descend.pick(V, u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{})>
      said_up(c, w, m, w2, m2, F(L.Down{way, St.st(m2), xs, cols}), Eo(V, Ord(way)), Dq(way, ys, G, j), Eo(Lv.Arg.descend.pick(V, u => Lv.Arg.descend(Args(ys, Nil{}), G, j)), LT{}),
        h => d => dq_go(way, V, ys, G, j, h, d), la, q, k(w2, m2, ok, la, way))

def down_dead(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -Q: Data, -s: S.St, z: Sl.Halted<c, w, m, s>) -> St.Said<c, w, m, (s, False{}), Q>:
  match z:
    case Sl.Halted{m2, e, ok, la, dead}:
      %Equal.sym(S.St, s, St.st(m2), e) : St.Said<c, w, m, (_, False{}), Q>
      St.Said{w, m2, False{}, {==}, ok, la, St.If.no{{==}}}

def down_fits(+j: Nat, +xs: Bools, -c: Bool, -r: Bools, h: {Drop(j, xs) == Con{c, r} : Bools}, f: R.Tr(N.fits(32n, List.length(&2, Bool, xs)))) -> R.Tr(N.fits(32n, 1n+j)):
  N.fits.le(32n, 1n+j, List.length(&2, Bool, xs), drop_le(j, xs, c, r, h), f)

def down_next(+j: U32, +xs: Bools, -c: Bool, -r: Bools, +h: {Drop(U32.to_nat(j), xs) == Con{c, r} : Bools}, f: R.Tr(N.fits(32n, List.length(&2, Bool, xs)))) -> {Drop(U32.to_nat(U32.inc(j)), xs) == r : Bools}:
  %Equal.sym(Nat, U32.to_nat(U32.inc(j)), 1n+U32.to_nat(j), inc_to(j, down_fits(U32.to_nat(j), xs, c, r, h, f))) : {Drop(_, xs) == r : Bools}
  drop_next(U32.to_nat(j), xs, c, r, h)

type Cons<-c: St.Ctx, -w: Mg.Rows, -q: U32, -x: U32, -rest: E.Args, -ys: List<&2, Sp.Call>> is Data:
  Cons{X: Bk.Term, more: List<&2, Sp.Call>, px: St.Is(c, w, x, X), p: Sp.Args.Of<c, w, False{}, rest, more>, h: {ys == Con{Sp.Call{Mg.Quan.of(q), X}, more} : List<&2, Sp.Call>}}

def arg_q(xs: E.Args) -> U32:
  match xs:
    case E.Args.nil{}:
      0
    case E.Args.arg{q, x, rest}:
      q

def arg_x(xs: E.Args) -> U32:
  match xs:
    case E.Args.nil{}:
      0
    case E.Args.arg{q, x, rest}:
      x

def arg_rest(xs: E.Args) -> E.Args:
  match xs:
    case E.Args.nil{}:
      E.Args.nil{}
    case E.Args.arg{q, x, rest}:
      rest

def arg_some(xs: E.Args) -> Bool:
  match xs:
    case E.Args.nil{}:
      False{}
    case E.Args.arg{q, x, rest}:
      True{}

def args_cons(-c: St.Ctx, -w: Mg.Rows, -q: U32, -x: U32, -rest: E.Args, -ys: List<&2, Sp.Call>, pa: Sp.Args.Of<c, w, False{}, E.Args.arg{q, x, rest}, ys>) -> Cons<c, w, q, x, rest, ys>:
  match pa:
    case Sp.Args.nil{e, h}:
      K.ft(Cons<c, w, q, x, rest, ys>, Equal.cong(E.Args, Bool, arg_some, E.Args.arg{q, x, rest}, E.Args.nil{}, e))
    case Sp.Args.arg{q2, x2, rest2, X, more, +e, px, tx, hq, p, h}:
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
      down_then(c, w, m, r, Lv.Arg.cmp(G, j, Ev.Arg{Mg.Quan.of(q), X}), rest, more, F, ys2, G, 1n+j, a(X, px), k(ys2, p))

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
    case 1n+p 0n E.Args.arg{q, x, rest} Nil{}:
      St.Said{w, m, False{}, {==}, ok, Sl.later_refl(w, m), St.If.no{{==}}}
    case 1n+p 0n E.Args.arg{+q, +x, +rest} Con{+col, +more}:
      down_arg(c, w, m, q, x, rest, ys, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), d => L.Down.go(p, d, g, l, U32.inc(j)), more,
        L.Down.arg(L.Bool.same(col, S.Quan.live(S.Quan.of(q))), S.Quan.live(S.Quan.of(q)), St.st(m), x, g, l, j), args_cons(c, w, q, x, rest, ys, pa),
        X => px => arg_is(c, i, hc, no, g, k, l, hu, ho, j, w, m, ok, q, x, X, px, col, more, hd),
        ys2 => p2 => w2 => +m2 => ok2 => la => way =>
          (%inc_to(j, down_fits(U32.to_nat(j), L.Guard.cols(g), col, more, hd, fa)) : St.Said<c, w2, m2, L.Down.go(p, L.Down{way, St.st(m2), rest, more}, g, l, U32.inc(j)), Dq(way, ys2, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), _)>;
            down(p, way, rest, more, c, i, hc, no, g, k, l, hu, ho, fa, U32.inc(j), w2, m2, ok2, ys2, Sp.args_later(c, w, m, w2, m2, la, False{}, rest, ys2, p2), down_next(j, L.Guard.cols(g), col, more, hd, fa))))
