import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/index.bend as Ix
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/Link/proofs/num_nat.bend as Nn
import ../../../Theory/proofs/free.bend as Fr
import ../../../Theory/proofs/free_typed.bend as FT
import ../store.bend as S
import ../eval.bend as E
import ../check.bend as Ch
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check_base.bend as B

# Contexts
# ========

def inc_nat(+l: U32, h: {U32.is_lt(l, 16777216) == True{} : Bool}) -> {U32.to_nat(U32.inc(l)) == 1n+U32.to_nat(l) : Nat}:
  Nn.inc.to(l, 16777216, h)

def pred_go(n: Nat, -l: U32, +e: {U.U(n) == l : U32}, f: {N.fits(32n, n) == True{} : Bool}, nz: {U32.is_zero(l) == False{} : Bool}) -> {n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  match n:
    case 0n:
      K.ft({0n == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}, (%Equal.sym(U32, 0, l, e) : {U32.is_zero(_) == False{} : Bool}; nz))
    case 1n++p:
      %e : {1n+p == 1n+U32.to_nat(U32.sub(_, 1)) : Nat}
      %Equal.sym(U32, U32.sub(U.U(1n+p), 1), U.U(p), Ix.succ.pred(p)) : {1n+p == 1n+U32.to_nat(_) : Nat}
      %Equal.sym(Nat, U32.to_nat(U.U(p)), p, Ix.to.from(p, N.fits.part(1n, 32n, p, f))) : {1n+p == 1n+_ : Nat}
      {==}

# one less
def pred(+l: U32, nz: {U32.is_zero(l) == False{} : Bool}) -> {U32.to_nat(l) == 1n+U32.to_nat(U32.sub(l, 1)) : Nat}:
  pred_go(U32.to_nat(l), l, Nn.from.to(l), A.fits.u32(l), nz)

# The parts of a context
# ----------------------

def cx_env(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs)) -> Su.Env(c, w, Ch.Cx.e(cx), xs):
  match cx p:
    case Ch.Cx{_, _, _} B.CxOf{nl, pv, pr, pt}:
      pv

def cx_len(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs)) -> {U32.to_nat(Ch.Cx.l(cx)) == FT.Cells.len(cs) : Nat}:
  match cx p:
    case Ch.Cx{_, _, _} B.CxOf{nl, pv, pr, pt}:
      nl

def cx_vals(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs)) -> B.Vals(xs, cs):
  match cx p:
    case Ch.Cx{_, _, _} B.CxOf{nl, pv, pr, pt}:
      pr

def Cx.ts(cx: Ch.Cx) -> List<&2, Ch.Ty>:
  match cx:
    case Ch.Cx{_, _, ts}:
      ts

def cx_tys(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs)) -> B.Tys(c, w, Cx.ts(cx), cs):
  match cx p:
    case Ch.Cx{_, _, _} B.CxOf{nl, pv, pr, pt}:
      pt

def cx_closed(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs)) -> B.CxIs(c, w, Ch.Cx.closed(cx), cs, Nil{}):
  match cx p:
    case Ch.Cx{_, _, _} B.CxOf{nl, pv, pr, pt}:
      B.CxOf{nl, Unit{}, Unit{}, pt}

# room for one binder more
def Room(-cx: Ch.Cx) -> Data:
  {U32.is_lt(Ch.Cx.l(cx), 16777216) == True{} : Bool}

# there is room for two
def Roomy(-cx: Ch.Cx) -> Data:
  {U32.is_lt(Ch.Cx.l(cx), S.LEVELS()) == True{} : Bool}

def room_most(+l: U32, h: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}) -> {U32.is_lt(l, 16777216) == True{} : Bool}:
  Q.lt.trans(l, S.LEVELS(), 16777216, h, {==})

def room_inc(+l: U32, h: {U32.is_lt(l, S.LEVELS()) == True{} : Bool}) -> {U32.is_lt(U32.inc(l), 16777216) == True{} : Bool}:
  Q.le.lt.trans(U32.inc(l), S.LEVELS(), 16777216, Nn.inc.le(l, S.LEVELS(), h), {==})

def room(+cx: Ch.Cx, h: Roomy(cx)) -> Room(cx):
  room_most(Ch.Cx.l(cx), h)

# the variable of the level l
def free_is(-c: St.Ctx, -w: Mg.Rows, +l: U32, -n: Nat, e: {U32.to_nat(l) == n : Nat}, h: {U32.is_lt(l, 16777216) == True{} : Bool}) -> St.Is(c, w, S.Ref.free(l), Fr.Term.free(n)):
  %e : St.Is(c, w, S.Ref.free(l), Fr.Term.free(_))
  Sl.is_free(c, w, l, h)

def cx_free(-c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs), h: Room(cx)) -> St.Is(c, w, S.Ref.free(Ch.Cx.l(cx)), Fr.Term.free(FT.Cells.len(cs))):
  match cx p:
    case Ch.Cx{+l, _, _} B.CxOf{nl, pv, pr, pt}:
      free_is(c, w, l, FT.Cells.len(cs), nl, h)

def cx_let(
  -c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, -cs: FT.Cells(), -xs: List<&2, Bk.Term>, p: B.CxIs(c, w, cx, cs, xs), h: Room(cx), +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +tx: Sl.Tight(X),
  +d: U32, +e: List<&2, U32>, +D: Bk.Term, pd: B.Valued<c, w, d, e, D>
) -> B.CxIs(c, w, Ch.Cx.let(cx, x, d, e), Con{FT.Cell{X, D}, cs}, Con{X, xs}):
  match cx p:
    case Ch.Cx{+l, _, _} B.CxOf{nl, pv, pr, pt}:
      B.CxOf{Equal.trans(Nat, U32.to_nat(U32.inc(l)), 1n+U32.to_nat(l), 1n+FT.Cells.len(cs), inc_nat(l, h), Equal.cong(Nat, Nat, n => 1n+n, U32.to_nat(l), FT.Cells.len(cs), nl)),
        Su.Both{Su.Both{px, tx}, pv}, Su.Both{{==}, pr}, Su.Both{B.TyOf{px, tx, pd}, pt}}

def cx_bind(
  -c: St.Ctx, -w: Mg.Rows, cx: Ch.Cx, +cs: FT.Cells(), -xs: List<&2, Bk.Term>, +p: B.CxIs(c, w, cx, cs, xs), +h: Room(cx),
  +d: U32, +e: List<&2, U32>, +D: Bk.Term, pd: B.Valued<c, w, d, e, D>
) -> B.CxIs(c, w, Ch.Cx.bind(cx, d, e), Con{FT.Cell{Fr.Term.free(FT.Cells.len(cs)), D}, cs}, Con{Fr.Term.free(FT.Cells.len(cs)), xs}):
  match cx:
    case Ch.Cx{+l, +vs, +ts}:
      cx_let(c, w, Ch.Cx{l, vs, ts}, cs, xs, p, h, S.Ref.free(l), Fr.Term.free(FT.Cells.len(cs)), cx_free(c, w, Ch.Cx{l, vs, ts}, cs, xs, p, h), {==}, d, e, D, pd)

# The type of a variable
# ----------------------

# y is no type, or that of the cell n
type Had<-c: St.Ctx, -w: Mg.Rows, -y: Ch.Ty, -cs: FT.Cells(), -n: Nat> is Data:
  Had.none{e: {y == Ch.Ty{0, 0, Nil{}} : Ch.Ty}, h: {FT.Cells.get(cs, n) == None{} : Maybe<FT.Cell>}}
  Had.some{v: U32, t: U32, e: List<&2, U32>, X: Bk.Term, T: Bk.Term, ey: {y == Ch.Ty{v, t, e} : Ch.Ty}, eg: {FT.Cells.get(cs, n) == Some{FT.Cell{X, T}} : Maybe<FT.Cell>}, p: B.TyOf<c, w, v, t, e, X, T>}

def had_more(-c: St.Ctx, -w: Mg.Rows, -y: Ch.Ty, -x: FT.Cell, -cs: FT.Cells(), -n: Nat, h: Had<c, w, y, cs, n>) -> Had<c, w, y, Con{x, cs}, 1n+n>:
  match h:
    case Had.none{e, h}:
      Had.none{e, h}
    case Had.some{v, t, e, X, T, ey, eg, p}:
      Had.some{v, t, e, X, T, ey, eg, p}

def had_here(-c: St.Ctx, -w: Mg.Rows, y: Ch.Ty, x: FT.Cell, -cs: FT.Cells(), p: B.TyIs(c, w, y, x)) -> Had<c, w, y, Con{x, cs}, 0n>:
  match y x p:
    case Ch.Ty{v, t, e} FT.Cell{X, T} p:
      Had.some{v, t, e, X, T, {==}, {==}, p}

def tys_get(
  -c: St.Ctx, -w: Mg.Rows, ts: List<&2, Ch.Ty>, cs: FT.Cells(), p: B.Tys(c, w, ts, cs), z: Bool, +i: U32, +ez: {U32.is_zero(i) == z : Bool}
) -> Had<c, w, Ch.Types.get.go(ts, z, i), cs, U32.to_nat(i)>:
  match ts cs p z:
    case Nil{} Nil{} _ _:
      Had.none{{==}, {==}}
    case Nil{} Con{_, _} p _:
      Empty.absurd(Had<c, w, Ch.Types.get.go(ts, z, i), cs, U32.to_nat(i)>, p)
    case Con{_, _} Nil{} p _:
      Empty.absurd(Had<c, w, Ch.Types.get.go(ts, z, i), cs, U32.to_nat(i)>, p)
    case Con{y, rest} Con{x, more} Su.Both{p, r} True{}:
      %Equal.sym(U32, i, 0, U.zero.eq(i, ez)) : Had<c, w, y, Con{x, more}, U32.to_nat(_)>
      had_here(c, w, y, x, more, p)
    case Con{y, +rest} Con{x, more} Su.Both{p, r} False{}:
      %Equal.sym(Nat, U32.to_nat(i), 1n+U32.to_nat(U32.sub(i, 1)), pred(i, ez)) : Had<c, w, Ch.Types.get.go(rest, U32.is_zero(U32.sub(i, 1)), U32.sub(i, 1)), Con{x, more}, _>
      had_more(c, w, Ch.Types.get.go(rest, U32.is_zero(U32.sub(i, 1)), U32.sub(i, 1)), x, more, U32.to_nat(U32.sub(i, 1)),
        tys_get(c, w, rest, more, r, U32.is_zero(U32.sub(i, 1)), U32.sub(i, 1), {==}))

# the value of the index n is the term of the cell n
def vals_get(xs: List<&2, Bk.Term>, cs: FT.Cells(), n: Nat, p: B.Vals(xs, cs), h: {Nat.is_le(1n+n, List.length(&2, Bk.Term, xs)) == True{} : Bool}, -X: Bk.Term, -T: Bk.Term, e: {FT.Cells.get(cs, n) == Some{FT.Cell{X, T}} : Maybe<FT.Cell>}) -> {Ev.Env.sub(xs, n) == X : Bk.Term}:
  match xs cs n p:
    case Nil{} _ _ _:
      K.ff({Ev.Env.sub(Nil{}, n) == X : Bk.Term}, h)
    case Con{_, _} Nil{} _ p:
      Empty.absurd({Ev.Env.sub(xs, n) == X : Bk.Term}, p)
    case Con{+x, _} Con{+y, _} 0n Su.Both{p, _}:
      %e : {x == FT.Cell.x(_) : Bk.Term}
      p
    case Con{_, rest} Con{_, more} 1n+j Su.Both{_, r}:
      vals_get(rest, more, j, r, h, X, T, e)

def Is.some(m: Maybe<FT.Cell>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def some_none(-G: Type, -y: FT.Cell, e: {Some{y} == None{} : Maybe<FT.Cell>}) -> G:
  K.ft(G, (%e : {True{} == Is.some(_) : Bool}; {==}))

# an index that has a value has a cell
def vals_in(xs: List<&2, Bk.Term>, cs: FT.Cells(), n: Nat, p: B.Vals(xs, cs), h: {Nat.is_le(1n+n, List.length(&2, Bk.Term, xs)) == True{} : Bool}, e: {FT.Cells.get(cs, n) == None{} : Maybe<FT.Cell>}) -> Empty:
  match xs cs n p:
    case Nil{} _ _ _:
      K.ff(Empty, h)
    case Con{_, _} Nil{} _ p:
      p
    case Con{_, _} Con{y, _} 0n _:
      some_none(Empty, y, e)
    case Con{_, rest} Con{_, more} 1n+j Su.Both{_, r}:
      vals_in(rest, more, j, r, h, e)
