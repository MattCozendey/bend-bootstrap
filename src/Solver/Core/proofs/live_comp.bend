import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/live.bend as Lv
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../store.bend as S
import ../live.bend as L
import ./meaning.bend as Mg
import ./array.bend as Ar
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./live_rel.bend as R

# How an argument compares to a column
# ====================================

# Kinds
# -----

def is_k(+x: U32, +k: U32) -> R.Bl(S.Ref.is(x, k), Nat.is_eq(Mg.Knd(x), U32.to_nat(k))):
  R.eq_u(S.Ref.kind(x), k)

# way: 0 X is the piece, 1 it is not, else nothing is known
def AtW(way: Nat, -b: Bool) -> Data:
  match way:
    case 0n:
      R.Tr(b)
    case 1n:
      R.Fa(b)
    case _:
      Unit

def at_w(a: Bool, -b: Bool, e: R.Bl(a, b)) -> AtW(Bool.pick(Nat, a, 0n, 1n), b):
  match a:
    case True{}:
      R.sym_b(True{}, b, e)
    case False{}:
      R.sym_b(False{}, b, e)

def At(+c: St.Ctx, i: Nat, g: L.Guard, k: Nat, j: U32, p: L.Path, X: Bk.Term) -> Bool:
  Lv.Guard.at(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), R.pth(p), X)

def var_piece(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, +g: L.Guard, +k: Nat, +l: U32, +j: U32, +p: L.Path, +v: U32, h: R.Under(g, k, l)) ->
  R.Bl(L.Tag.is(L.Guard.tag(g, l, v), j, p), Lv.Piece.is(Lv.Tags.at(Lv.Guard.tags(R.gd(N, ds, i, g, k)), U32.to_nat(v)), U32.to_nat(j), R.pth(p))):
  %R.tag_at(N, ds, i, g, k, l, v, h) : R.Bl(L.Tag.is(L.Guard.tag(g, l, v), j, p), Lv.Piece.is(_, U32.to_nat(j), R.pth(p)))
  R.tag_is(L.Guard.tag(g, l, v), j, p)

def at_var(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -k: Nat, -j: Nat, -p: R.Steps, -v: Nat) ->
  R.Bl(Lv.Piece.is(Lv.Tags.at(Lv.Guard.tags(R.gd(N, ds, i, g, k)), v), j, p), Lv.Guard.at(R.gd(N, ds, i, g, k), j, p, Bk.Term.Var{v})):
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      {==}

def at_lab(-c: St.Ctx, -i: Nat, +no: St.NamesOk<St.Ctx.N(c)>, g: L.Guard, -k: Nat, +l: U32, +x: U32, +j: U32, +p: L.Path, +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), hk: R.Tr(Mg.Names.has(St.Ctx.N(c), S.Ref.at(x)))) ->
  R.Bl(L.Is.go(1n, x, g, l, j, p), At(c, i, g, k, j, p, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(x))})):
  match g:
    case L.Guard{depth, tags, cols, n, +hits}:
      R.hits_has(c, no, hits, j, p, S.Ref.at(x), hk, ho)

def Cols(g: L.Guard) -> List<&2, Bool>:
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      cols

def Tags(g: L.Guard) -> List<&2, L.Tag>:
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      tags

# the parts of the guard of the kernel
def Open(+N: Mg.Names, ds: List<&2, Bk.Def>, i: Nat, +g: L.Guard, k: Nat) -> Lv.Guard:
  Lv.Guard{ds, i, L.Bools.turn(Cols(g), Nil{}), R.Nones(k, R.tgs(Tags(g))), R.hs(N, R.Ghits(g))}

def open_is(-N: Mg.Names, -ds: List<&2, Bk.Def>, -i: Nat, g: L.Guard, -k: Nat) -> {Open(N, ds, i, g, k) == R.gd(N, ds, i, g, k) : Lv.Guard}:
  match g:
    case L.Guard{depth, tags, cols, n, hits}:
      {==}

# the way of the kind k
def Way(+k: Nat, +x: U32, +g: L.Guard, +l: U32, +j: U32, +p: L.Path) -> Nat:
  Bool.pick(Nat, L.Is.go(Bool.pick(Nat, Nat.is_eq(k, 23n), 0n, Bool.pick(Nat, Nat.is_eq(k, 15n), 1n, 2n)), x, g, l, j, p), 0n, Bool.pick(Nat, Nat.is_eq(k, 4n), 2n, 1n))

def way_is(+x: U32, +g: L.Guard, +l: U32, +j: U32, +p: L.Path) -> {L.Piece.way(x, g, l, j, p) == Way(Mg.Knd(x), x, g, l, j, p) : Nat}:
  %is_k(x, 23) : {L.Piece.way(x, g, l, j, p) == Bool.pick(Nat, L.Is.go(Bool.pick(Nat, _, 0n, Bool.pick(Nat, Nat.is_eq(Mg.Knd(x), 15n), 1n, 2n)), x, g, l, j, p), 0n, Bool.pick(Nat, Nat.is_eq(Mg.Knd(x), 4n), 2n, 1n)) : Nat}
  %is_k(x, 15) : {L.Piece.way(x, g, l, j, p) == Bool.pick(Nat, L.Is.go(Bool.pick(Nat, S.Ref.is(x, 23), 0n, Bool.pick(Nat, _, 1n, 2n)), x, g, l, j, p), 0n, Bool.pick(Nat, Nat.is_eq(Mg.Knd(x), 4n), 2n, 1n)) : Nat}
  %is_k(x, 4) : {L.Piece.way(x, g, l, j, p) == Bool.pick(Nat, L.Is.go(Bool.pick(Nat, S.Ref.is(x, 23), 0n, Bool.pick(Nat, S.Ref.is(x, 15), 1n, 2n)), x, g, l, j, p), 0n, Bool.pick(Nat, _, 2n, 1n)) : Nat}
  {==}

def zero_u(-n: Nat, -a: U32, u: {U.U(n) == a : U32}, e: {n == 0n : Nat}) -> {0 == a : U32}:
  %e : {U.U(_) == a : U32}
  u

def nz_go(n: Nat, +a: U32, +e: {U32.to_nat(a) == n : Nat}, h: R.Fa(U32.is_zero(a))) -> R.Fa(Nat.is_eq(n, 0n)):
  match n:
    case 0n:
      K.ft(R.Fa(True{}), (%Equal.sym(U32, 0, a, zero_u(U32.to_nat(a), a, R.u_to(a), e)) : R.Fa(U32.is_zero(_)); h : R.Fa(U32.is_zero(0))))
    case 1n+p:
      {==}

def nz(+a: U32, h: R.Fa(U32.is_zero(a))) -> R.Fa(Nat.is_eq(U32.to_nat(a), 0n)):
  nz_go(U32.to_nat(a), a, {==}, h)

# a run of at least one successor is a pair
def sucs_open(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, h: R.Fa(Nat.is_eq(n, 0n))) -> {Mg.Sucs(n, s, u, X) == Mg.Suc(s, u, Mg.Sucs(Nat.sub(n, 1n), s, u, X)) : Bk.Term}:
  match n:
    case 0n:
      K.ft({X == Mg.Suc(s, u, X) : Bk.Term}, h)
    case 1n+0n:
      {==}
    case 1n+1n+p:
      {==}

def not_t(a: Bool, h: R.Tr(Bool.not(a))) -> R.Fa(a):
  match a:
    case True{}:
      R.sym_b(False{}, True{}, h)
    case False{}:
      {==}

def run_nz(+a: U32, -X: Bk.Term, h: R.Tr(Mg.Row.b.ok(14n, a, X))) -> R.Fa(U32.is_zero(a)):
  not_t(U32.is_zero(a), K.and.l(Bool.not(U32.is_zero(a)), U32.is_lt(a, 2147483648), h))

# the kinds that are no piece
def bare_go(k: Nat, -c: St.Ctx, -w: Mg.Rows, -i: Nat, +g: L.Guard, -n: Nat, -j: U32, -p: L.Path, +x: U32, -X: Bk.Term,
  h: R.Fa(Bool.or(Nat.is_eq(k, 23n), Bool.or(Nat.is_eq(k, 15n), Nat.is_eq(k, 4n)))), v: Mg.Viewed(St.Ctx.N(c), w, x, Mg.Form(k), k, X)
) -> R.Fa(At(c, i, g, n, j, p, X)):
  match k v:
    case 0n v:
      Empty.absurd(R.Fa(At(c, i, g, n, j, p, X)), v)
    case 1n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 1n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 1n, m, a, Y, Z)))
      {==}
    case 2n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 2n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 2n, m, a, Y, Z)))
      {==}
    case 3n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 3n, S.Ref.at(x)), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Leaf(St.Ctx.N(c), 3n, S.Ref.at(x))))
      {==}
    case 4n v:
      K.ft(R.Fa(At(c, i, g, n, j, p, X)), h)
    case 5n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 5n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 5n, m, a, Y, Z)))
      {==}
    case 6n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 6n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 6n, m, a, Y, Z)))
      {==}
    case 7n Mg.View3{m, a, b, c2, Y, Z, V, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made3(7n, Y, Z, V), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made3(7n, Y, Z, V)))
      {==}
    case 8n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 8n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 8n, m, a, Y, Z)))
      {==}
    case 9n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 9n, m, a, Y), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made1(St.Ctx.N(c), 9n, m, a, Y)))
      {==}
    case 10n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 10n, m, a, Y), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made1(St.Ctx.N(c), 10n, m, a, Y)))
      {==}
    case 11n Mg.View2b{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 11n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 11n, m, a, Y, Z)))
      {==}
    case 12n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 12n, S.Ref.at(x)), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Leaf(St.Ctx.N(c), 12n, S.Ref.at(x))))
      {==}
    case 13n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 13n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 13n, m, a, Y, Z)))
      {==}
    case 14n Mg.View1b{m, +a, b, c2, Y, r, px, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 14n, m, a, Y), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made1(St.Ctx.N(c), 14n, m, a, Y)))
      %Equal.sym(Bk.Term, Mg.Made1(St.Ctx.N(c), 14n, m, a, Y), Mg.Suc(Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Mg.Sucs(Nat.sub(U32.to_nat(a), 1n), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y)), sucs_open(U32.to_nat(a), Mg.Names.get(St.Ctx.N(c), 5), Mg.Names.get(St.Ctx.N(c), 4), Y, nz(a, run_nz(a, Y, ok)))) : R.Fa(Lv.Guard.at(Open(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), R.pth(p), _))
      {==}
    case 15n v:
      K.ft(R.Fa(At(c, i, g, n, j, p, X)), h)
    case 16n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 16n, S.Ref.at(x)), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Leaf(St.Ctx.N(c), 16n, S.Ref.at(x))))
      {==}
    case 17n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 17n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 17n, m, a, Y, Z)))
      {==}
    case 18n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 18n, m, a, Y, Z), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made2(St.Ctx.N(c), 18n, m, a, Y, Z)))
      {==}
    case 19n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 19n, m, a, Y), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made1(St.Ctx.N(c), 19n, m, a, Y)))
      {==}
    case 20n Mg.ViewL{ks, ok, p2, eq}:
      %Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Bk.Term.Enu{ks}))
      {==}
    case 21n Mg.View3{m, a, b, c2, Y, Z, V, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made3(21n, Y, Z, V), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Made3(21n, Y, Z, V)))
      {==}
    case 22n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 22n, S.Ref.at(x)), eq) : R.Fa(At(c, i, g, n, j, p, _))
      %open_is(St.Ctx.N(c), St.Ctx.ds(c), i, g, n) : R.Fa(Lv.Guard.at(_, U32.to_nat(j), R.pth(p), Mg.Leaf(St.Ctx.N(c), 22n, S.Ref.at(x))))
      {==}
    case 23n v:
      K.ft(R.Fa(At(c, i, g, n, j, p, X)), h)
    case 24n+k v:
      Empty.absurd(R.Fa(At(c, i, g, n, j, p, X)), v)

def piece_go(k: Nat, -c: St.Ctx, -w: Mg.Rows, -i: Nat, +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +p: L.Path, +x: U32, -X: Bk.Term, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)),
  v: Mg.Viewed(St.Ctx.N(c), w, x, Mg.Form(k), k, X)
) -> AtW(Way(k, x, g, l, j, p), At(c, i, g, n, j, p, X)):
  match k v:
    case 0n v:
      Empty.absurd(AtW(Way(0n, x, g, l, j, p), At(c, i, g, n, j, p, X)), v)
    case 1n v:
      bare_go(1n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 2n v:
      bare_go(2n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 3n v:
      bare_go(3n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 4n v:
      Unit{}
    case 5n v:
      bare_go(5n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 6n v:
      bare_go(6n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 7n v:
      bare_go(7n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 8n v:
      bare_go(8n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 9n v:
      bare_go(9n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 10n v:
      bare_go(10n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 11n v:
      bare_go(11n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 12n v:
      bare_go(12n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 13n v:
      bare_go(13n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 14n v:
      bare_go(14n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 15n Mg.View0{+ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(x))}, eq) : AtW(Way(15n, x, g, l, j, p), At(c, i, g, n, j, p, _))
      at_w(L.Is.go(1n, x, g, l, j, p), At(c, i, g, n, j, p, Bk.Term.Lab{Mg.Names.get(St.Ctx.N(c), S.Ref.at(x))}),
        at_lab(c, i, no, g, n, l, x, j, p, ho,
          K.and.r(S.Ref.is_closed(x), Mg.Names.has(St.Ctx.N(c), S.Ref.at(x)), K.and.r(Bool.not(Mg.Ref.is_new(x)), Bool.and(S.Ref.is_closed(x), Mg.Names.has(St.Ctx.N(c), S.Ref.at(x))), ok))))
    case 16n v:
      bare_go(16n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 17n v:
      bare_go(17n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 18n v:
      bare_go(18n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 19n v:
      bare_go(19n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 20n v:
      bare_go(20n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 21n v:
      bare_go(21n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 22n v:
      bare_go(22n, c, w, i, g, n, j, p, x, X, {==}, v)
    case 23n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Bk.Term.Var{U32.to_nat(S.Ref.at(x))}, eq) : AtW(Way(23n, x, g, l, j, p), At(c, i, g, n, j, p, _))
      at_w(L.Tag.is(L.Guard.tag(g, l, S.Ref.at(x)), j, p), At(c, i, g, n, j, p, Bk.Term.Var{U32.to_nat(S.Ref.at(x))}),
        (%at_var(St.Ctx.N(c), St.Ctx.ds(c), i, g, n, U32.to_nat(j), R.pth(p), U32.to_nat(S.Ref.at(x))) : R.Bl(L.Tag.is(L.Guard.tag(g, l, S.Ref.at(x)), j, p), _);
         var_piece(St.Ctx.N(c), St.Ctx.ds(c), i, g, n, l, j, p, S.Ref.at(x), hu)))
    case 24n+k v:
      Empty.absurd(AtW(Way(24n+k, x, g, l, j, p), At(c, i, g, n, j, p, X)), v)

# whether x is the piece of the column j at p
def piece(-c: St.Ctx, -w: Mg.Rows, -i: Nat, +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +p: L.Path, +x: U32, -X: Bk.Term, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)),
  px: St.Is(c, w, x, X)
) -> AtW(L.Piece.way(x, g, l, j, p), At(c, i, g, n, j, p, X)):
  %Equal.sym(Nat, L.Piece.way(x, g, l, j, p), Way(Mg.Knd(x), x, g, l, j, p), way_is(x, g, l, j, p)) : AtW(_, At(c, i, g, n, j, p, X))
  piece_go(Mg.Knd(x), c, w, i, no, g, n, l, j, p, x, X, hu, ho, Mg.Is.view.at(St.Ctx.N(c), w, x, X, px))

# Pairs
# -----

def NoTup(X: Bk.Term) -> Bool:
  match X:
    case Bk.Term.Tup{_, _, _}:
      False{}
    case _:
      True{}

def notup_go(k: Nat, -c: St.Ctx, -w: Mg.Rows, -x: U32, -X: Bk.Term, h: R.Fa(Bool.or(Bool.or(Nat.is_eq(k, 13n), Nat.is_eq(k, 14n)), Nat.is_eq(k, 4n))), v: Mg.Viewed(St.Ctx.N(c), w, x, Mg.Form(k), k, X)) -> R.Tr(NoTup(X)):
  match k v:
    case 0n v:
      Empty.absurd(R.Tr(NoTup(X)), v)
    case 1n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 1n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 2n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 2n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 3n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 3n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 4n v:
      K.ft(R.Tr(NoTup(X)), h)
    case 5n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 5n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 6n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 6n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 7n Mg.View3{m, a, b, c2, Y, Z, V, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made3(7n, Y, Z, V), eq) : R.Tr(NoTup(_))
      {==}
    case 8n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 8n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 9n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 9n, m, a, Y), eq) : R.Tr(NoTup(_))
      {==}
    case 10n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 10n, m, a, Y), eq) : R.Tr(NoTup(_))
      {==}
    case 11n Mg.View2b{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 11n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 12n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 12n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 13n v:
      K.ft(R.Tr(NoTup(X)), h)
    case 14n v:
      K.ft(R.Tr(NoTup(X)), h)
    case 15n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 15n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 16n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 16n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 17n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 17n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 18n Mg.View2{m, a, b, c2, Y, Z, r, px, py, ok, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made2(St.Ctx.N(c), 18n, m, a, Y, Z), eq) : R.Tr(NoTup(_))
      {==}
    case 19n Mg.View1{m, a, b, c2, Y, r, px, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made1(St.Ctx.N(c), 19n, m, a, Y), eq) : R.Tr(NoTup(_))
      {==}
    case 20n Mg.ViewL{ks, ok, p2, eq}:
      %Equal.sym(Bk.Term, X, Bk.Term.Enu{ks}, eq) : R.Tr(NoTup(_))
      {==}
    case 21n Mg.View3{m, a, b, c2, Y, Z, V, r, px, py, pz, eq}:
      %Equal.sym(Bk.Term, X, Mg.Made3(21n, Y, Z, V), eq) : R.Tr(NoTup(_))
      {==}
    case 22n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 22n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 23n Mg.View0{ok, eq, cu0}:
      %Equal.sym(Bk.Term, X, Mg.Leaf(St.Ctx.N(c), 23n, S.Ref.at(x)), eq) : R.Tr(NoTup(_))
      {==}
    case 24n+k v:
      Empty.absurd(R.Tr(NoTup(X)), v)

def or_f(a: Bool, -b: Bool, ha: R.Fa(a), hb: R.Fa(b)) -> R.Fa(Bool.or(a, b)):
  match a:
    case True{}:
      ha
    case False{}:
      hb

def notup(-c: St.Ctx, -w: Mg.Rows, +x: U32, -X: Bk.Term, px: St.Is(c, w, x, X), h: R.Fa(S.Ref.is_pair(x)), hf: R.Fa(S.Ref.is(x, S.K.FLT()))) -> R.Tr(NoTup(X)):
  notup_go(Mg.Knd(x), c, w, x, X,
    or_f(Bool.or(Nat.is_eq(Mg.Knd(x), 13n), Nat.is_eq(Mg.Knd(x), 14n)), Nat.is_eq(Mg.Knd(x), 4n),
      (%is_k(x, 13) : R.Fa(Bool.or(_, Nat.is_eq(Mg.Knd(x), 14n))); %is_k(x, 14) : R.Fa(Bool.or(S.Ref.is(x, 13), _)); h : R.Fa(Bool.or(Nat.is_eq(Mg.Knd(x), 13n), Nat.is_eq(Mg.Knd(x), 14n)))),
      (%is_k(x, 4) : R.Fa(_); hf : R.Fa(Nat.is_eq(Mg.Knd(x), 4n)))),
    Mg.Is.view.at(St.Ctx.N(c), w, x, X, px))

# What the kernel compares
# ------------------------

type Md is Data:
  Md.cmp{}
  Md.fields{}

# what is compared: Comp with its terms
type Jb is Data:
  Jb.done{o: Md, way: Nat, bad: L.Path}
  Jb.piece{p: L.Pat, at: L.Path, x: U32, X: Bk.Term}
  Jb.fields{p: L.Pat, at: L.Path, x: U32, X: Bk.Term}
  Jb.first{live: Bool, p: L.Pat, q: L.Pat, at: L.Path, a: U32, b: U32, A: Bk.Term, B: Bk.Term}
  Jb.rest{less: Bool, q: L.Pat, at: L.Path, b: U32, B: Bk.Term}
  Jb.visit{bad: L.Path, q: L.Pat, at: L.Path, x: U32, X: Bk.Term}

def co(m: St.M, J: Jb) -> L.Comp:
  match J:
    case Jb.done{o, way, bad}:
      L.Comp.done{St.st(m), way, bad}
    case Jb.piece{p, at, x, X}:
      L.Comp.piece{St.st(m), p, at, x}
    case Jb.fields{p, at, x, X}:
      L.Comp.fields{St.st(m), p, at, x}
    case Jb.first{live, p, q, at, a, b, A, B}:
      L.Comp.first{St.st(m), live, p, q, at, a, b}
    case Jb.rest{less, q, at, b, B}:
      L.Comp.rest{St.st(m), less, q, at, b}
    case Jb.visit{bad, q, at, x, X}:
      L.Comp.visit{St.st(m), bad, q, at, x}

def Mode(J: Jb) -> Md:
  match J:
    case Jb.done{o, way, bad}:
      o
    case Jb.piece{p, at, x, X}:
      Md.cmp{}
    case Jb.fields{p, at, x, X}:
      Md.fields{}
    case Jb.first{live, p, q, at, a, b, A, B}:
      Md.fields{}
    case Jb.rest{less, q, at, b, B}:
      Md.fields{}
    case Jb.visit{bad, q, at, x, X}:
      Md.cmp{}

# what the kernel gives for a way of the core
def Fit(o: Md, way: Nat, bad: L.Path) -> Lv.Walked:
  match o way:
    case _ 0n:
      Lv.Walked.cmp{EQ{}}
    case _ 1n:
      Lv.Walked.cmp{LT{}}
    case Md.cmp{} _:
      Lv.Walked.cmp{GT{}}
    case Md.fields{} _:
      Lv.Walked.bad{R.pth(bad)}

def Less(less: Bool) -> Cmp:
  match less:
    case True{}:
      LT{}
    case False{}:
      EQ{}

def Val(+G: Lv.Guard, +j: Nat, J: Jb) -> Lv.Walked:
  match J:
    case Jb.done{o, way, bad}:
      Fit(o, way, bad)
    case Jb.piece{p, at, x, X}:
      Lv.Pat.walk(R.pt(p), 1n, Lv.Walk.cmp{}, G, j, R.pth(at), X)
    case Jb.fields{p, at, x, X}:
      Lv.Pat.walk(R.pt(p), 0n, Lv.Walk.fields{}, G, j, R.pth(at), X)
    case Jb.first{live, +p, +q, +at, a, b, +A, +B}:
      Lv.Pat.walk.pair(
        Lv.Pat.walk.first(live, v => Lv.Pat.walk(R.pt(p), 1n, Lv.Walk.cmp{}, G, j, Con{False{}, R.pth(at)}, A), v => Lv.Guard.at(G, j, Con{False{}, R.pth(at)}, A)),
        Con{False{}, R.pth(at)},
        o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, G, j, Con{True{}, R.pth(at)}, B)))
    case Jb.rest{less, q, at, b, B}:
      Lv.Pat.walk.then(Less(less), Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, G, j, Con{True{}, R.pth(at)}, B))
    case Jb.visit{bad, q, at, x, X}:
      Lv.Pat.walk.visited(Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.visit{R.pth(bad)}, G, j, R.pth(at), X))

def Three(-way: Nat) -> Data:
  R.Tr(Nat.is_lt(way, 3n))

def JOk(-c: St.Ctx, -w: Mg.Rows, J: Jb) -> Data:
  match J:
    case Jb.done{o, way, bad}:
      Three(way)
    case Jb.piece{p, at, x, X}:
      St.Is(c, w, x, X)
    case Jb.fields{p, at, x, X}:
      St.Is(c, w, x, X)
    case Jb.first{live, p, q, at, a, b, A, B}:
      Ar.Both<St.Is(c, w, a, A), St.Is(c, w, b, B)>
    case Jb.rest{less, q, at, b, B}:
      St.Is(c, w, b, B)
    case Jb.visit{bad, q, at, x, X}:
      St.Is(c, w, x, X)

def We(-a: Lv.Walked, -b: Lv.Walked) -> Data:
  {a == b : Lv.Walked}

type Compd<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Order, -V: Lv.Walked, -o: Md> is Data:
  Compd{-w2: Mg.Rows, m2: St.M, way: Nat, bad: L.Path, e: {r == L.Order{St.st(m2), way, bad} : L.Order}, wl: Three(way), ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    q: St.May<m2, We(V, Fit(o, way, bad))>}

# the next comparison, with the same result
type Next<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Comp, -G: Lv.Guard, -j: Nat, -V: Lv.Walked, -o: Md> is Data:
  Next{-w2: Mg.Rows, m2: St.M, J: Jb, e: {r == co(m2, J) : L.Comp}, eo: {Mode(J) == o : Md}, jo: JOk(c, w2, J), ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
    q: St.May<m2, We(V, Val(G, j, J))>}

# May
# ---

def may_trans(-m: St.M, -a: Lv.Walked, -b: Lv.Walked, -d: Lv.Walked, x: St.May<m, We(a, b)>, y: St.May<m, We(b, d)>) -> St.May<m, We(a, d)>:
  match x y:
    case St.May.dead{e} y:
      St.May.dead{e}
    case St.May.yes{p} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{q}:
      St.May.yes{Equal.trans(Lv.Walked, a, b, d, p, q)}

def glue(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, -m2: St.M, -G: Lv.Guard, -j: Nat, -V: Lv.Walked, -V2: Lv.Walked, -o: Md, -r: L.Order,
  la: St.Later<w, m, w2, m2>, q: St.May<m2, We(V, V2)>, z: Compd<c, w2, m2, r, V2, o>) -> Compd<c, w, m, r, V, o>:
  match z:
    case Compd{w3, m3, way, bad, e, wl, ok, +la2, q2}:
      Compd{w3, m3, way, bad, e, wl, ok, Sl.later_trans(w, m, w2, m2, w3, m3, la, la2), may_trans(m3, V, V2, Fit(o, way, bad), Sl.may_later(w2, m2, w3, m3, We(V, V2), la2, q), q2)}

# the walk from J on, in any later state
def Go(-c: St.Ctx, -r: L.Comp -> L.Order, -G: Lv.Guard, -j: Nat) -> Type:
  @-w2: Mg.Rows -> @m2: St.M -> @ok: St.Ok<c, w2, m2> -> @J: Jb -> @jo: JOk(c, w2, J) -> Compd<c, w2, m2, r(co(m2, J)), Val(G, j, J), Mode(J)>

def go_next(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Comp -> L.Order, -G: Lv.Guard, -j: Nat, -C: L.Comp, -V: Lv.Walked, -o: Md, k: Go(c, r, G, j), x: Next<c, w, m, C, G, j, V, o>) -> Compd<c, w, m, r(C), V, o>:
  match x:
    case Next{w2, +m2, +J, e, eo, jo, +ok, la, q}:
      %Equal.sym(L.Comp, C, co(m2, J), e) : Compd<c, w, m, r(_), V, o>
      %eo : Compd<c, w, m, r(co(m2, J)), V, _>
      glue(c, w, m, w2, m2, G, j, V, Val(G, j, J), Mode(J), r(co(m2, J)), la, q, k(w2, m2, ok, J, jo))

# Fields
# ------

# what the kernel compares for a pair whose first field has the liveness live
def PairV(live: Bool, +p: Lv.Pat, +q: Lv.Pat, +G: Lv.Guard, +j: Nat, +at: R.Steps, +A: Bk.Term, +B: Bk.Term) -> Lv.Walked:
  Lv.Pat.walk.pair(
    Lv.Pat.walk.first(live, v => Lv.Pat.walk(p, 1n, Lv.Walk.cmp{}, G, j, Con{False{}, at}, A), v => Lv.Guard.at(G, j, Con{False{}, at}, A)),
    Con{False{}, at},
    o => Lv.Pat.walk.then(o, Lv.Pat.walk(q, 0n, Lv.Walk.fields{}, G, j, Con{True{}, at}, B)))

def fields_t(-b: Bool, -f: Unit -> Lv.Walked, h: R.Tr(b)) -> We(Lv.Pat.walk.fields(b, f), Lv.Walked.cmp{EQ{}}):
  %Equal.sym(Bool, b, True{}, h) : We(Lv.Pat.walk.fields(_, f), Lv.Walked.cmp{EQ{}})
  {==}

def fields_f(-b: Bool, -f: Unit -> Lv.Walked, h: R.Fa(b)) -> We(Lv.Pat.walk.fields(b, f), f(Unit{})):
  %Equal.sym(Bool, b, False{}, h) : We(Lv.Pat.walk.fields(_, f), f(Unit{}))
  {==}

def walk_hole(-G: Lv.Guard, -j: Nat, -at: R.Steps, -X: Bk.Term) -> We(Lv.Pat.walk(Lv.Pat.hole{}, 0n, Lv.Walk.fields{}, G, j, at, X), Lv.Pat.walk.fields(Lv.Guard.at(G, j, at, X), u => Lv.Walked.bad{at})):
  {==}

def walk_flat(-p: Lv.Pat, -q: Lv.Pat, -G: Lv.Guard, -j: Nat, -at: R.Steps, X: Bk.Term, h: R.Tr(NoTup(X))) -> We(Lv.Pat.walk(Lv.Pat.pair{p, q}, 0n, Lv.Walk.fields{}, G, j, at, X), Lv.Pat.walk.fields(Lv.Guard.at(G, j, at, X), u => Lv.Walked.bad{at})):
  match X:
    case Bk.Term.Tup{+d, +e, +f}:
      K.ff(We(Lv.Pat.walk(Lv.Pat.pair{p, q}, 0n, Lv.Walk.fields{}, G, j, at, Bk.Term.Tup{d, e, f}), Lv.Pat.walk.fields(Lv.Guard.at(G, j, at, Bk.Term.Tup{d, e, f}), u => Lv.Walked.bad{at})), h)
    case Bk.Term.Var{+d}:
      {==}
    case Bk.Term.Ref{+d}:
      {==}
    case Bk.Term.Ann{+d, +e}:
      {==}
    case Bk.Term.Let{+d, +e, +f}:
      {==}
    case Bk.Term.Typ{+d}:
      {==}
    case Bk.Term.Min{+d, +e}:
      {==}
    case Bk.Term.All{+d, +e, +f}:
      {==}
    case Bk.Term.Lam{+d, +e}:
      {==}
    case Bk.Term.App{+d, +e, +f}:
      {==}
    case Bk.Term.Sig{+d, +e, +f}:
      {==}
    case Bk.Term.Prj{+d}:
      {==}
    case Bk.Term.Enu{+d}:
      {==}
    case Bk.Term.Lab{+d}:
      {==}
    case Bk.Term.Mat{+d, +e, +f}:
      {==}
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+d, +e, +f}:
      {==}
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+d, +e, +f}:
      {==}

def walk_at(p: Lv.Pat, -G: Lv.Guard, -j: Nat, -at: R.Steps, X: Bk.Term, h: R.Tr(Lv.Guard.at(G, j, at, X))) -> We(Lv.Pat.walk(p, 0n, Lv.Walk.fields{}, G, j, at, X), Lv.Walked.cmp{EQ{}}):
  match p X:
    case Lv.Pat.hole{} X:
      fields_t(Lv.Guard.at(G, j, at, X), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Tup{+q, +A, +B}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Tup{q, A, B}), u => PairV(Ev.Quan.live(q), a, b, G, j, at, A, B), h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Var{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Var{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Ref{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Ref{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Ann{+d, +e}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Ann{d, e}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Let{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Let{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Typ{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Typ{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Min{+d, +e}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Min{d, e}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.All{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.All{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Lam{+d, +e}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Lam{d, e}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.App{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.App{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Sig{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Sig{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Prj{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Prj{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Enu{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Enu{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Lab{+d}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Lab{d}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Mat{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Mat{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Efq{}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Efq{}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Eql{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Eql{d, e, f}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Rfl{}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Rfl{}), u => Lv.Walked.bad{at}, h)
    case Lv.Pat.pair{+a, +b} Bk.Term.Rwt{+d, +e, +f}:
      fields_t(Lv.Guard.at(G, j, at, Bk.Term.Rwt{d, e, f}), u => Lv.Walked.bad{at}, h)

def bad_at(-a: Lv.Walked, -b: Bool, -at: R.Steps, e: We(a, Lv.Pat.walk.fields(b, u => Lv.Walked.bad{at})), h: R.Fa(b)) -> We(a, Lv.Walked.bad{at}):
  Equal.trans(Lv.Walked, a, Lv.Pat.walk.fields(b, u => Lv.Walked.bad{at}), Lv.Walked.bad{at}, e, fields_f(b, u => Lv.Walked.bad{at}, h))

# Quantities below 3
# ------------------

def quan_eq(-q: U32, -n: Nat, u: {U.U(U32.to_nat(q)) == q : U32}, e: {U32.to_nat(q) == n : Nat}) -> {U.U(n) == q : U32}:
  %e : {U.U(_) == q : U32}
  u

def quan_go(n: Nat, -q: U32, u: {U.U(U32.to_nat(q)) == q : U32}, e: {U32.to_nat(q) == n : Nat}, h: R.Tr(Nat.is_lt(n, 3n))) -> R.Bl(S.Quan.live(q), Ev.Quan.live(Mg.Quan.of(q))):
  match n:
    case 0n:
      %quan_eq(q, 0n, u, e) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.of(_)))
      {==}
    case 1n:
      %quan_eq(q, 1n, u, e) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.of(_)))
      {==}
    case 2n:
      %quan_eq(q, 2n, u, e) : R.Bl(S.Quan.live(_), Ev.Quan.live(Mg.Quan.of(_)))
      {==}
    case 3n+k:
      K.lt.zero(R.Bl(S.Quan.live(q), Ev.Quan.live(Mg.Quan.of(q))), k, h)

def quan_live(+q: U32, h: R.Tr(U32.is_lt(q, 3))) -> R.Bl(S.Quan.live(q), Ev.Quan.live(Mg.Quan.of(q))):
  quan_go(U32.to_nat(q), q, R.u_to(q), {==}, (%R.lt_u(q, 3) : R.Tr(_); h))

# Steps
# -----

def halted(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -j: Nat, -G: Lv.Guard, -V: Lv.Walked, -s: S.St, +o: Md, +at: L.Path, z: Sl.Halted<c, w, m, s>) -> Next<c, w, m, L.Comp.done{s, 2n, at}, G, j, V, o>:
  match z:
    case Sl.Halted{m2, e, ok, la, dead}:
      %Equal.sym(S.St, s, St.st(m2), e) : Next<c, w, m, L.Comp.done{_, 2n, at}, G, j, V, o>
      Next{w, m2, Jb.done{o, 2n, at}, {==}, {==}, {==}, ok, la, St.May.dead{dead}}

def stay(-c: St.Ctx, -w: Mg.Rows, +m: St.M, ok: St.Ok<c, w, m>, -G: Lv.Guard, -j: Nat, -V: Lv.Walked, +J: Jb, jo: JOk(c, w, J), q: We(V, Val(G, j, J))) -> Next<c, w, m, co(m, J), G, j, V, Mode(J)>:
  Next{w, m, J, {==}, {==}, jo, ok, Sl.later_refl(w, m), St.May.yes{q}}

def tup_val(-G: Lv.Guard, -j: Nat, +a: L.Pat, +b: L.Pat, +at: L.Path, +q: U32, hq: R.Tr(U32.is_lt(q, 3)), -x: U32, -y: U32, -X: Bk.Term, +A: Bk.Term, +B: Bk.Term, h: R.Fa(Lv.Guard.at(G, j, R.pth(at), X)), +e: {X == Bk.Term.Tup{Mg.Quan.of(q), A, B} : Bk.Term}) ->
  We(Lv.Pat.walk(R.pt(L.Pat.pair{a, b}), 0n, Lv.Walk.fields{}, G, j, R.pth(at), X), Val(G, j, Jb.first{S.Quan.live(q), a, b, at, x, y, A, B})):
  %Equal.sym(Bool, S.Quan.live(q), Ev.Quan.live(Mg.Quan.of(q)), quan_live(q, hq)) : We(Lv.Pat.walk(R.pt(L.Pat.pair{a, b}), 0n, Lv.Walk.fields{}, G, j, R.pth(at), X), PairV(_, R.pt(a), R.pt(b), G, j, R.pth(at), A, B))
  %Equal.sym(Bk.Term, X, Bk.Term.Tup{Mg.Quan.of(q), A, B}, e) : We(Lv.Pat.walk(R.pt(L.Pat.pair{a, b}), 0n, Lv.Walk.fields{}, G, j, R.pth(at), _), PairV(Ev.Quan.live(Mg.Quan.of(q)), R.pt(a), R.pt(b), G, j, R.pth(at), A, B))
  fields_f(Lv.Guard.at(G, j, R.pth(at), Bk.Term.Tup{Mg.Quan.of(q), A, B}), u => PairV(Ev.Quan.live(Mg.Quan.of(q)), R.pt(a), R.pt(b), G, j, R.pth(at), A, B),
    (%e : R.Fa(Lv.Guard.at(G, j, R.pth(at), _)); h))

def if_go(pair: Bool, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +a: L.Pat, +b: L.Pat, +at: L.Path, +x: U32, +X: Bk.Term, -lv: Bool, -y: U32, -z: U32, px: St.Is(c, w, x, X), hf: R.Fa(S.Ref.is(x, S.K.FLT())), h: R.Fa(At(c, i, g, n, j, at, X)), +ep: {S.Ref.is_pair(x) == pair : Bool}) ->
  Next<c, w, m, L.Fields.if(Bool.pick(Nat, pair, 2n, 0n), St.st(m), lv, a, b, at, y, z), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>:
  match pair:
    case True{}:
      halted(c, w, m, U32.to_nat(j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), S.St.halt(St.st(m)), Md.fields{}, at, Sl.halt(c, w, m, ok))
    case False{}:
      stay(c, w, m, ok, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Jb.done{Md.fields{}, 2n, at}, {==},
        bad_at(Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), At(c, i, g, n, j, at, X), R.pth(at), walk_flat(R.pt(a), R.pt(b), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), R.pth(at), X, notup(c, w, x, X, px, ep, hf)), h))

def may_tup(-m: St.M, -G: Lv.Guard, -j: Nat, +a: L.Pat, +b: L.Pat, +at: L.Path, +q: U32, hq: R.Tr(U32.is_lt(q, 3)), -x: U32, -y: U32, -X: Bk.Term, +A: Bk.Term, +B: Bk.Term, h: R.Fa(Lv.Guard.at(G, j, R.pth(at), X)), e: St.May<m, {X == Bk.Term.Tup{Mg.Quan.of(q), A, B} : Bk.Term}>) ->
  St.May<m, We(Lv.Pat.walk(R.pt(L.Pat.pair{a, b}), 0n, Lv.Walk.fields{}, G, j, R.pth(at), X), Val(G, j, Jb.first{S.Quan.live(q), a, b, at, x, y, A, B}))>:
  match e:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{e}:
      St.May.yes{tup_val(G, j, a, b, at, q, hq, x, y, X, A, B, h, e)}

def parts_go(-c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +a: L.Pat, +b: L.Pat, +at: L.Path, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), +hf: R.Fa(S.Ref.is(x, S.K.FLT())), +h: R.Fa(At(c, i, g, n, j, at, X)), -r: S.Parts, z: Sl.Parted<c, w, m, r, X>) ->
  Next<c, w, m, L.Fields.parts(S.Ref.is_pair(x), r, a, b, at), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>:
  match z:
    case Sl.Parted.no{+q, y, z, e, hq}:
      %Equal.sym(S.Parts, r, S.Parts{St.st(m), q, y, z}, e) : Next<c, w, m, L.Fields.parts(S.Ref.is_pair(x), _, a, b, at), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>
      %Equal.sym(Bool, U32.is_lt(q, 3), False{}, hq) : Next<c, w, m, L.Fields.if(Bool.pick(Nat, _, 1n, Bool.pick(Nat, S.Ref.is_pair(x), 2n, 0n)), St.st(m), S.Quan.live(q), a, b, at, y, z), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>
      if_go(S.Ref.is_pair(x), c, i, hc, no, g, n, l, j, hu, ho, w, m, ok, a, b, at, x, X, S.Quan.live(q), y, z, px, hf, h, {==})
    case Sl.Parted.yes{w2, +m2, +q, +y, +z, +A, +B, e, ok2, la, +hq, pa, pb, ta, tb, q2}:
      %Equal.sym(S.Parts, r, S.Parts{St.st(m2), q, y, z}, e) : Next<c, w, m, L.Fields.parts(S.Ref.is_pair(x), _, a, b, at), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>
      %Equal.sym(Bool, U32.is_lt(q, 3), True{}, hq) : Next<c, w, m, L.Fields.if(Bool.pick(Nat, _, 1n, Bool.pick(Nat, S.Ref.is_pair(x), 2n, 0n)), St.st(m2), S.Quan.live(q), a, b, at, y, z), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.pair{a, b}, at, x, X}), Md.fields{}>
      Next{w2, m2, Jb.first{S.Quan.live(q), a, b, at, y, z, A, B}, {==}, {==}, Ar.Both{pa, pb}, ok2, la,
        may_tup(m2, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), a, b, at, q, hq, y, z, X, A, B, h, q2)}

def older(-c: St.Ctx, hc: Su.Checks(c), -x: U32) -> St.Older(c, x):
  %Equal.sym(Bool, St.Ctx.checks(c), True{}, hc) : R.Tr(Bool.or(_, Bool.not(Mg.Ref.is_new(x))))
  {==}

def flt_go(b: Bool, f: Bool, h: {Bool.pick(Nat, b, 0n, Bool.pick(Nat, f, 2n, 1n)) == 1n : Nat}) -> R.Fa(f):
  match b f:
    case True{} True{}:
      K.ff(R.Fa(True{}), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 1n), 0n, 1n, h))
    case False{} True{}:
      K.ff(R.Fa(True{}), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 1n), 2n, 1n, h))
    case b False{}:
      {==}

def pat_go(p: L.Pat, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +at: L.Path, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), hf: R.Fa(S.Ref.is(x, S.K.FLT())), h: R.Fa(At(c, i, g, n, j, at, X))) -> Next<c, w, m, L.Fields.pat(p, St.st(m), at, x), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{p, at, x, X}), Md.fields{}>:
  match p:
    case L.Pat.hole{}:
      stay(c, w, m, ok, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.hole{}, at, x, X}), Jb.done{Md.fields{}, 2n, at}, {==},
        bad_at(Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{L.Pat.hole{}, at, x, X}), At(c, i, g, n, j, at, X), R.pth(at), walk_hole(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), R.pth(at), X), h))
    case L.Pat.pair{+a, +b}:
      parts_go(c, i, hc, no, g, n, l, j, hu, ho, w, m, ok, a, b, at, x, X, px, hf, h, S.Parts.of(St.st(m), x), Sl.parts(c, w, m, ok, x, X, px, older(c, hc, x)))

def fields_step(way: Nat, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: L.Pat, +at: L.Path, +x: U32, +X: Bk.Term, +px: St.Is(c, w, x, X), hw: AtW(way, At(c, i, g, n, j, at, X)), ew: {L.Piece.way(x, g, l, j, at) == way : Nat}) -> Next<c, w, m, L.Fields.of(way, St.st(m), p, at, x), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{p, at, x, X}), Md.fields{}>:
  match way:
    case 0n:
      stay(c, w, m, ok, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{p, at, x, X}), Jb.done{Md.fields{}, 0n, L.Path.nil{}}, {==}, walk_at(R.pt(p), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), R.pth(at), X, hw))
    case 1n:
      pat_go(p, c, i, hc, no, g, n, l, j, hu, ho, w, m, ok, at, x, X, px, flt_go(L.Is.piece(x, g, l, j, at), S.Ref.is(x, S.K.FLT()), ew), hw)
    case 2n+k:
      halted(c, w, m, U32.to_nat(j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.fields{p, at, x, X}), S.St.halt(St.st(m)), Md.fields{}, at, Sl.halt(c, w, m, ok))

def first_t(-t: Bool, -at: R.Steps, -r: Cmp -> Lv.Walked, e: R.Tr(t)) -> We(Lv.Pat.walk.pair(Lv.Walked.bool{t}, at, r), r(EQ{})):
  %Equal.sym(Bool, t, True{}, e) : We(Lv.Pat.walk.pair(Lv.Walked.bool{_}, at, r), r(EQ{}))
  {==}

def first_f(-t: Bool, -at: R.Steps, -r: Cmp -> Lv.Walked, e: R.Fa(t)) -> We(Lv.Pat.walk.pair(Lv.Walked.bool{t}, at, r), Lv.Walked.bad{at}):
  %Equal.sym(Bool, t, False{}, e) : We(Lv.Pat.walk.pair(Lv.Walked.bool{_}, at, r), Lv.Walked.bad{at})
  {==}

def first_step(way: Nat, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +n: Nat, +l: U32, +j: U32, +hu: R.Under(g, n, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, +p: L.Pat, +q: L.Pat, +at: L.Path, +x: U32, +y: U32, +A: Bk.Term, +B: Bk.Term, px: St.Is(c, w, x, A), py: St.Is(c, w, y, B), hw: AtW(way, At(c, i, g, n, j, L.First(at), A))) -> Next<c, w, m, L.First.dead(way, St.st(m), q, at, y), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.first{False{}, p, q, at, x, y, A, B}), Md.fields{}>:
  match way:
    case 0n:
      stay(c, w, m, ok, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.first{False{}, p, q, at, x, y, A, B}), Jb.rest{False{}, q, at, y, B}, py,
        first_t(At(c, i, g, n, j, L.First(at), A), Con{False{}, R.pth(at)}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Con{True{}, R.pth(at)}, B)), hw))
    case 1n:
      stay(c, w, m, ok, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.first{False{}, p, q, at, x, y, A, B}), Jb.done{Md.fields{}, 2n, L.First(at)}, {==},
        first_f(At(c, i, g, n, j, L.First(at), A), Con{False{}, R.pth(at)}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Con{True{}, R.pth(at)}, B)), hw))
    case 2n+k:
      halted(c, w, m, U32.to_nat(j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, n), U32.to_nat(j), Jb.first{False{}, p, q, at, x, y, A, B}), S.St.halt(St.st(m)), Md.fields{}, L.First(at), Sl.halt(c, w, m, ok))

# After a comparison inside
# -------------------------

def may_map(-m: St.M, -A: Data, -B: Data, f: A -> B, x: St.May<m, A>) -> St.May<m, B>:
  match x:
    case St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p}:
      St.May.yes{f(p)}

def PieceJ(way: Nat, p: L.Pat, bad: L.Path, at: L.Path, x: U32, X: Bk.Term) -> Jb:
  match way p:
    case 0n _:
      Jb.done{Md.cmp{}, 0n, bad}
    case 1n _:
      Jb.done{Md.cmp{}, 1n, bad}
    case _ L.Pat.pair{_, b}:
      Jb.visit{bad, b, L.Second(at), x, X}
    case _ L.Pat.hole{}:
      Jb.done{Md.cmp{}, 2n, bad}

# C is the comparison J
type Sure<-c: St.Ctx, -w: Mg.Rows, -m: St.M, -C: L.Comp, -J: Jb, -o: Md> is Data:
  Sure{e: {C == co(m, J) : L.Comp}, eo: {Mode(J) == o : Md}, jo: JOk(c, w, J)}

def sure_next(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, m2: St.M, -G: Lv.Guard, -j: Nat, -C: L.Comp, J: Jb, -V: Lv.Walked, -o: Md, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>,
  z: Sure<c, w2, m2, C, J, o>, q: St.May<m2, We(V, Val(G, j, J))>
) -> Next<c, w, m, C, G, j, V, o>:
  match z:
    case Sure{e, eo, jo}:
      Next{w2, m2, J, e, eo, jo, ok, la, q}

def piece_ok(way: Nat, p: L.Pat, -c: St.Ctx, -w: Mg.Rows, -m: St.M, -bad: L.Path, -at: L.Path, -x: U32, -X: Bk.Term, px: St.Is(c, w, x, X)) -> Sure<c, w, m, L.Piece.go(way, p, St.st(m), bad, at, x), PieceJ(way, p, bad, at, x, X), Md.cmp{}>:
  match way p:
    case 0n L.Pat.hole{}:
      Sure{{==}, {==}, {==}}
    case 0n L.Pat.pair{a, b}:
      Sure{{==}, {==}, {==}}
    case 1n L.Pat.hole{}:
      Sure{{==}, {==}, {==}}
    case 1n L.Pat.pair{a, b}:
      Sure{{==}, {==}, {==}}
    case 2n+k L.Pat.pair{a, b}:
      Sure{{==}, {==}, px}
    case 2n+k L.Pat.hole{}:
      Sure{{==}, {==}, {==}}

def piece_val(way: Nat, p: L.Pat, -G: Lv.Guard, -j: Nat, -bad: L.Path, -at: L.Path, -x: U32, -X: Bk.Term, h: We(Val(G, j, Jb.fields{p, at, x, X}), Fit(Md.fields{}, way, bad))) -> We(Val(G, j, Jb.piece{p, at, x, X}), Val(G, j, PieceJ(way, p, bad, at, x, X))):
  match way p:
    case 0n L.Pat.hole{}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.hole{}, at, x, X}), Fit(Md.fields{}, 0n, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Walked.bool{False{}}), Val(G, j, PieceJ(0n, L.Pat.hole{}, bad, at, x, X)))
      {==}
    case 0n L.Pat.pair{+a, +b}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.pair{a, b}, at, x, X}), Fit(Md.fields{}, 0n, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Pat.walk(R.pt(b), 0n, Lv.Walk.visit{u}, G, j, Con{True{}, R.pth(at)}, X)), Val(G, j, PieceJ(0n, L.Pat.pair{a, b}, bad, at, x, X)))
      {==}
    case 1n L.Pat.hole{}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.hole{}, at, x, X}), Fit(Md.fields{}, 1n, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Walked.bool{False{}}), Val(G, j, PieceJ(1n, L.Pat.hole{}, bad, at, x, X)))
      {==}
    case 1n L.Pat.pair{+a, +b}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.pair{a, b}, at, x, X}), Fit(Md.fields{}, 1n, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Pat.walk(R.pt(b), 0n, Lv.Walk.visit{u}, G, j, Con{True{}, R.pth(at)}, X)), Val(G, j, PieceJ(1n, L.Pat.pair{a, b}, bad, at, x, X)))
      {==}
    case 2n+k L.Pat.hole{}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.hole{}, at, x, X}), Fit(Md.fields{}, 2n+k, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Walked.bool{False{}}), Val(G, j, PieceJ(2n+k, L.Pat.hole{}, bad, at, x, X)))
      {==}
    case 2n+k L.Pat.pair{+a, +b}:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.fields{L.Pat.pair{a, b}, at, x, X}), Fit(Md.fields{}, 2n+k, bad), h) : We(Lv.Pat.walk.cmp(_, u => Lv.Pat.walk(R.pt(b), 0n, Lv.Walk.visit{u}, G, j, Con{True{}, R.pth(at)}, X)), Val(G, j, PieceJ(2n+k, L.Pat.pair{a, b}, bad, at, x, X)))
      {==}

def piece_then(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -G: Lv.Guard, -j: Nat, +p: L.Pat, +at: L.Path, +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X), -r: L.Order, z: Compd<c, w, m, r, Val(G, j, Jb.fields{p, at, x, X}), Md.fields{}>) -> Next<c, w, m, L.Piece.next(r, p, at, x), G, j, Val(G, j, Jb.piece{p, at, x, X}), Md.cmp{}>:
  match z:
    case Compd{w2, +m2, +way, +bad, e, wl, ok, +la, q}:
      %Equal.sym(L.Order, r, L.Order{St.st(m2), way, bad}, e) : Next<c, w, m, L.Piece.next(_, p, at, x), G, j, Val(G, j, Jb.piece{p, at, x, X}), Md.cmp{}>
      sure_next(c, w, m, w2, m2, G, j, L.Piece.go(way, p, St.st(m2), bad, at, x), PieceJ(way, p, bad, at, x, X), Val(G, j, Jb.piece{p, at, x, X}), Md.cmp{}, ok, la, piece_ok(way, p, c, w2, m2, bad, at, x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px)),
        may_map(m2, We(Val(G, j, Jb.fields{p, at, x, X}), Fit(Md.fields{}, way, bad)), We(Val(G, j, Jb.piece{p, at, x, X}), Val(G, j, PieceJ(way, p, bad, at, x, X))), h => piece_val(way, p, G, j, bad, at, x, X, h), q))

def FirstJ(way: Nat, q: L.Pat, at: L.Path, b: U32, B: Bk.Term) -> Jb:
  match way:
    case 0n:
      Jb.rest{False{}, q, at, b, B}
    case 1n:
      Jb.rest{True{}, q, at, b, B}
    case _:
      Jb.done{Md.fields{}, 2n, L.First(at)}

def first_ok(way: Nat, -c: St.Ctx, -w: Mg.Rows, -m: St.M, -q: L.Pat, -at: L.Path, -b: U32, -B: Bk.Term, pb: St.Is(c, w, b, B)) -> Sure<c, w, m, L.First.go(way, St.st(m), q, at, b), FirstJ(way, q, at, b, B), Md.fields{}>:
  match way:
    case 0n:
      Sure{{==}, {==}, pb}
    case 1n:
      Sure{{==}, {==}, pb}
    case 2n+k:
      Sure{{==}, {==}, {==}}

def first_val(way: Nat, -G: Lv.Guard, -j: Nat, -p: L.Pat, -q: L.Pat, -bad: L.Path, -at: L.Path, -a: U32, -b: U32, -A: Bk.Term, -B: Bk.Term, h: We(Val(G, j, Jb.piece{p, L.First(at), a, A}), Fit(Md.cmp{}, way, bad))) ->
  We(Val(G, j, Jb.first{True{}, p, q, at, a, b, A, B}), Val(G, j, FirstJ(way, q, at, b, B))):
  match way:
    case 0n:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{p, L.First(at), a, A}), Fit(Md.cmp{}, 0n, bad), h) : We(Lv.Pat.walk.pair(_, Con{False{}, R.pth(at)}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, G, j, Con{True{}, R.pth(at)}, B))), Val(G, j, FirstJ(0n, q, at, b, B)))
      {==}
    case 1n:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{p, L.First(at), a, A}), Fit(Md.cmp{}, 1n, bad), h) : We(Lv.Pat.walk.pair(_, Con{False{}, R.pth(at)}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, G, j, Con{True{}, R.pth(at)}, B))), Val(G, j, FirstJ(1n, q, at, b, B)))
      {==}
    case 2n+k:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{p, L.First(at), a, A}), Fit(Md.cmp{}, 2n+k, bad), h) : We(Lv.Pat.walk.pair(_, Con{False{}, R.pth(at)}, o => Lv.Pat.walk.then(o, Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.fields{}, G, j, Con{True{}, R.pth(at)}, B))), Val(G, j, FirstJ(2n+k, q, at, b, B)))
      {==}

def first_then(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -G: Lv.Guard, -j: Nat, -p: L.Pat, +q: L.Pat, +at: L.Path, -a: U32, +b: U32, -A: Bk.Term, +B: Bk.Term, pb: St.Is(c, w, b, B), -r: L.Order, z: Compd<c, w, m, r, Val(G, j, Jb.piece{p, L.First(at), a, A}), Md.cmp{}>) -> Next<c, w, m, L.First.next(r, q, at, b), G, j, Val(G, j, Jb.first{True{}, p, q, at, a, b, A, B}), Md.fields{}>:
  match z:
    case Compd{w2, +m2, +way, bad, e, wl, ok, +la, q2}:
      %Equal.sym(L.Order, r, L.Order{St.st(m2), way, bad}, e) : Next<c, w, m, L.First.next(_, q, at, b), G, j, Val(G, j, Jb.first{True{}, p, q, at, a, b, A, B}), Md.fields{}>
      sure_next(c, w, m, w2, m2, G, j, L.First.go(way, St.st(m2), q, at, b), FirstJ(way, q, at, b, B), Val(G, j, Jb.first{True{}, p, q, at, a, b, A, B}), Md.fields{}, ok, la,
        first_ok(way, c, w2, m2, q, at, b, B, Sl.is_later(c, w, m, w2, m2, la, b, B, pb)),
        may_map(m2, We(Val(G, j, Jb.piece{p, L.First(at), a, A}), Fit(Md.cmp{}, way, bad)), We(Val(G, j, Jb.first{True{}, p, q, at, a, b, A, B}), Val(G, j, FirstJ(way, q, at, b, B))), h => first_val(way, G, j, p, q, bad, at, a, b, A, B, h), q2))

# the first part of a pair that is visited
def InJ(is_bad: Bool, a: L.Pat, at: L.Path, x: U32, X: Bk.Term) -> Jb:
  match is_bad:
    case True{}:
      Jb.done{Md.cmp{}, 2n, L.Path.nil{}}
    case False{}:
      Jb.piece{a, at, x, X}

def in_ok(is_bad: Bool, -c: St.Ctx, -w: Mg.Rows, -m: St.M, -a: L.Pat, -at: L.Path, -x: U32, -X: Bk.Term, px: St.Is(c, w, x, X)) -> Sure<c, w, m, L.Visit.first(is_bad, St.st(m), a, at, x), InJ(is_bad, a, at, x, X), Md.cmp{}>:
  match is_bad:
    case True{}:
      Sure{{==}, {==}, {==}}
    case False{}:
      Sure{{==}, {==}, px}

def VisitJ(way: Nat, bad: L.Path, q: L.Pat, at: L.Path, x: U32, X: Bk.Term) -> Jb:
  match way:
    case 2n:
      Jb.visit{bad, q, at, x, X}
    case _:
      Jb.done{Md.cmp{}, 1n, bad}

def visit_ok(way: Nat, -c: St.Ctx, -w: Mg.Rows, -m: St.M, -bad: L.Path, -q: L.Pat, -at: L.Path, -x: U32, -X: Bk.Term, px: St.Is(c, w, x, X)) -> Sure<c, w, m, L.Visit.go(way, St.st(m), bad, q, at, x), VisitJ(way, bad, q, at, x, X), Md.cmp{}>:
  match way:
    case 0n:
      Sure{{==}, {==}, {==}}
    case 1n:
      Sure{{==}, {==}, {==}}
    case 2n:
      Sure{{==}, {==}, px}
    case 3n+k:
      Sure{{==}, {==}, {==}}

def IsGT(w: Lv.Walked) -> Bool:
  match w:
    case Lv.Walked.cmp{GT{}}:
      True{}
    case _:
      False{}

# what the kernel gives for a visit of a pair. same: its first part is the bad piece
def Vis(+G: Lv.Guard, +j: Nat, same: Bool, +bad: L.Path, a: L.Pat, q: L.Pat, +at: L.Path, +X: Bk.Term) -> Lv.Walked:
  Lv.Pat.walk.visited(Lv.Pat.walk.visit(same,
    u => Lv.Pat.walk(R.pt(a), 1n, Lv.Walk.cmp{}, G, j, Con{False{}, R.pth(at)}, X),
    u => Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.visit{R.pth(bad)}, G, j, Con{True{}, R.pth(at)}, X)))

def visit_go(same: Bool, way: Nat, -G: Lv.Guard, -j: Nat, -bad: L.Path, -a: L.Pat, -q: L.Pat, -at: L.Path, -x: U32, -X: Bk.Term, -b2: L.Path, wl: Three(way), h: We(Val(G, j, InJ(same, a, L.First(at), x, X)), Fit(Md.cmp{}, way, b2))) ->
  We(Vis(G, j, same, bad, a, q, at, X), Val(G, j, VisitJ(way, bad, q, L.Second(at), x, X))):
  match same way:
    case True{} 0n:
      K.ft(We(Vis(G, j, True{}, bad, a, q, at, X), Val(G, j, VisitJ(0n, bad, q, L.Second(at), x, X))), Equal.cong(Lv.Walked, Bool, IsGT, Lv.Walked.cmp{GT{}}, Lv.Walked.cmp{EQ{}}, h))
    case True{} 1n:
      K.ft(We(Vis(G, j, True{}, bad, a, q, at, X), Val(G, j, VisitJ(1n, bad, q, L.Second(at), x, X))), Equal.cong(Lv.Walked, Bool, IsGT, Lv.Walked.cmp{GT{}}, Lv.Walked.cmp{LT{}}, h))
    case True{} 2n:
      {==}
    case True{} 3n+k:
      K.lt.zero(We(Vis(G, j, True{}, bad, a, q, at, X), Val(G, j, VisitJ(3n+k, bad, q, L.Second(at), x, X))), k, wl)
    case False{} 0n:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{a, L.First(at), x, X}), Fit(Md.cmp{}, 0n, b2), h) : We(Lv.Pat.walk.visited(Lv.Pat.walk.found(_, u => Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.visit{R.pth(bad)}, G, j, Con{True{}, R.pth(at)}, X))), Val(G, j, VisitJ(0n, bad, q, L.Second(at), x, X)))
      {==}
    case False{} 1n:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{a, L.First(at), x, X}), Fit(Md.cmp{}, 1n, b2), h) : We(Lv.Pat.walk.visited(Lv.Pat.walk.found(_, u => Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.visit{R.pth(bad)}, G, j, Con{True{}, R.pth(at)}, X))), Val(G, j, VisitJ(1n, bad, q, L.Second(at), x, X)))
      {==}
    case False{} 2n:
      %Equal.sym(Lv.Walked, Val(G, j, Jb.piece{a, L.First(at), x, X}), Fit(Md.cmp{}, 2n, b2), h) : We(Lv.Pat.walk.visited(Lv.Pat.walk.found(_, u => Lv.Pat.walk(R.pt(q), 0n, Lv.Walk.visit{R.pth(bad)}, G, j, Con{True{}, R.pth(at)}, X))), Val(G, j, VisitJ(2n, bad, q, L.Second(at), x, X)))
      {==}
    case False{} 3n+k:
      K.lt.zero(We(Vis(G, j, False{}, bad, a, q, at, X), Val(G, j, VisitJ(3n+k, bad, q, L.Second(at), x, X))), k, wl)

def visit_val(+way: Nat, -G: Lv.Guard, -j: Nat, +bad: L.Path, -a: L.Pat, -q: L.Pat, +at: L.Path, -x: U32, -X: Bk.Term, -b2: L.Path, wl: Three(way), h: We(Val(G, j, InJ(L.Path.same(bad, L.First(at)), a, L.First(at), x, X)), Fit(Md.cmp{}, way, b2))) ->
  We(Val(G, j, Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Val(G, j, VisitJ(way, bad, q, L.Second(at), x, X))):
  %R.path_same(bad, L.First(at)) : We(Vis(G, j, _, bad, a, q, at, X), Val(G, j, VisitJ(way, bad, q, L.Second(at), x, X)))
  visit_go(L.Path.same(bad, L.First(at)), way, G, j, bad, a, q, at, x, X, b2, wl, h)

def visit_then(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -G: Lv.Guard, -j: Nat, -a: L.Pat, +q: L.Pat, +bad: L.Path, +at: L.Path, +x: U32, +X: Bk.Term, px: St.Is(c, w, x, X), -r: L.Order, z: Compd<c, w, m, r, Val(G, j, InJ(L.Path.same(bad, L.First(at)), a, L.First(at), x, X)), Md.cmp{}>) -> Next<c, w, m, L.Visit.next(r, bad, q, L.Second(at), x), G, j, Val(G, j, Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Md.cmp{}>:
  match z:
    case Compd{w2, +m2, +way, b2, e, +wl, ok, +la, q2}:
      %Equal.sym(L.Order, r, L.Order{St.st(m2), way, b2}, e) : Next<c, w, m, L.Visit.next(_, bad, q, L.Second(at), x), G, j, Val(G, j, Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Md.cmp{}>
      sure_next(c, w, m, w2, m2, G, j, L.Visit.go(way, St.st(m2), bad, q, L.Second(at), x), VisitJ(way, bad, q, L.Second(at), x, X), Val(G, j, Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Md.cmp{}, ok, la,
        visit_ok(way, c, w2, m2, bad, q, L.Second(at), x, X, Sl.is_later(c, w, m, w2, m2, la, x, X, px)),
        may_map(m2, We(Val(G, j, InJ(L.Path.same(bad, L.First(at)), a, L.First(at), x, X)), Fit(Md.cmp{}, way, b2)), We(Val(G, j, Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Val(G, j, VisitJ(way, bad, q, L.Second(at), x, X))), h => visit_val(way, G, j, bad, a, q, at, x, X, b2, wl, h), q2))

def RestW(less: Bool, way: Nat) -> Nat:
  match less way:
    case True{} 0n:
      1n
    case True{} 1n:
      1n
    case True{} 2n+k:
      2n+k
    case False{} way:
      way

type Rested<-less: Bool, -s: S.St, -way: Nat, -bad: L.Path, -V: Lv.Walked> is Data:
  Rested{e: {L.Rest.next(less, L.Order{s, way, bad}) == L.Order{s, RestW(less, way), bad} : L.Order}, wl: Three(RestW(less, way))}

def rest_ok(less: Bool, way: Nat, -s: S.St, -bad: L.Path, -V: Lv.Walked, wl: Three(way)) -> Rested<less, s, way, bad, V>:
  match less way:
    case True{} 0n:
      Rested{{==}, {==}}
    case True{} 1n:
      Rested{{==}, {==}}
    case True{} 2n+k:
      Rested{{==}, wl}
    case False{} way:
      Rested{{==}, wl}

def rest_go(less: Bool, way: Nat, -bad: L.Path) -> We(Lv.Pat.walk.then(Less(less), Fit(Md.fields{}, way, bad)), Fit(Md.fields{}, RestW(less, way), bad)):
  match less way:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n+k:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n+k:
      {==}

def rest_val(less: Bool, way: Nat, -bad: L.Path, -V: Lv.Walked, h: We(V, Fit(Md.fields{}, way, bad))) -> We(Lv.Pat.walk.then(Less(less), V), Fit(Md.fields{}, RestW(less, way), bad)):
  %Equal.sym(Lv.Walked, V, Fit(Md.fields{}, way, bad), h) : We(Lv.Pat.walk.then(Less(less), _), Fit(Md.fields{}, RestW(less, way), bad))
  rest_go(less, way, bad)

def rest_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -w2: Mg.Rows, m2: St.M, +less: Bool, +way: Nat, bad: L.Path, -V: Lv.Walked, ok: St.Ok<c, w2, m2>, la: St.Later<w, m, w2, m2>, z: Rested<less, St.st(m2), way, bad, V>,
  q: St.May<m2, We(V, Fit(Md.fields{}, RestW(less, way), bad))>
) -> Compd<c, w, m, L.Rest.next(less, L.Order{St.st(m2), way, bad}), V, Md.fields{}>:
  match z:
    case Rested{e, wl}:
      Compd{w2, m2, RestW(less, way), bad, e, wl, ok, la, q}

def rest_then(-c: St.Ctx, -w: Mg.Rows, -m: St.M, +less: Bool, -V: Lv.Walked, -r: L.Order, z: Compd<c, w, m, r, V, Md.fields{}>) -> Compd<c, w, m, L.Rest.next(less, r), Lv.Pat.walk.then(Less(less), V), Md.fields{}>:
  match z:
    case Compd{w2, +m2, +way, +bad, e, wl, ok, la, q}:
      %Equal.sym(L.Order, r, L.Order{St.st(m2), way, bad}, e) : Compd<c, w, m, L.Rest.next(less, _), Lv.Pat.walk.then(Less(less), V), Md.fields{}>
      rest_end(c, w, m, w2, m2, less, way, bad, Lv.Pat.walk.then(Less(less), V), ok, la, rest_ok(less, way, St.st(m2), bad, Lv.Pat.walk.then(Less(less), V), wl),
        may_map(m2, We(V, Fit(Md.fields{}, way, bad)), We(Lv.Pat.walk.then(Less(less), V), Fit(Md.fields{}, RestW(less, way), bad)), h => rest_val(less, way, bad, V, h), q))
# The comparison
# --------------

def halt_end(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -V: Lv.Walked, -o: Md, -s: S.St, z: Sl.Halted<c, w, m, s>) -> Compd<c, w, m, L.Order{s, 2n, L.Path.nil{}}, V, o>:
  match z:
    case Sl.Halted{m2, e, ok, la, dead}:
      %Equal.sym(S.St, s, St.st(m2), e) : Compd<c, w, m, L.Order{_, 2n, L.Path.nil{}}, V, o>
      Compd{w, m2, 2n, L.Path.nil{}, {==}, {==}, ok, la, St.May.dead{dead}}

# the comparison C, which is J
def in_run(-c: St.Ctx, -w: Mg.Rows, -m: St.M, -r: L.Comp -> L.Order, -G: Lv.Guard, -j: Nat, -C: L.Comp, -J: Jb, z: Sure<c, w, m, C, J, Md.cmp{}>, k: JOk(c, w, J) -> Compd<c, w, m, r(co(m, J)), Val(G, j, J), Mode(J)>) -> Compd<c, w, m, r(C), Val(G, j, J), Md.cmp{}>:
  match z:
    case Sure{e, eo, jo}:
      %Equal.sym(L.Comp, C, co(m, J), e) : Compd<c, w, m, r(_), Val(G, j, J), Md.cmp{}>
      %eo : Compd<c, w, m, r(co(m, J)), Val(G, j, J), _>
      k(jo)

def comp(n: Nat, J: Jb, -c: St.Ctx, -i: Nat, +hc: Su.Checks(c), +no: St.NamesOk<St.Ctx.N(c)>, +g: L.Guard, +k: Nat, +l: U32, +j: U32, +hu: R.Under(g, k, l), +ho: R.HitsOk(St.Ctx.N(c), R.Ghits(g)), -w: Mg.Rows, +m: St.M, +ok: St.Ok<c, w, m>, jo: JOk(c, w, J)) -> Compd<c, w, m, L.Comp.run(n, co(m, J), g, l, j), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), J), Mode(J)>:
  match n J:
    case 0n Jb.done{o, way, bad}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.done{o, way, bad}), Mode(Jb.done{o, way, bad}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 0n Jb.piece{q, at, x, X}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.piece{q, at, x, X}), Mode(Jb.piece{q, at, x, X}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 0n Jb.fields{q, at, x, X}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.fields{q, at, x, X}), Mode(Jb.fields{q, at, x, X}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 0n Jb.first{live, a, q, at, x, y, A, B}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.first{live, a, q, at, x, y, A, B}), Mode(Jb.first{live, a, q, at, x, y, A, B}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 0n Jb.rest{less, q, at, y, B}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.rest{less, q, at, y, B}), Mode(Jb.rest{less, q, at, y, B}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 0n Jb.visit{bad, q, at, x, X}:
      halt_end(c, w, m, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.visit{bad, q, at, x, X}), Mode(Jb.visit{bad, q, at, x, X}), S.St.halt(St.st(m)), Sl.halt(c, w, m, ok))
    case 1n++p Jb.done{+o, +way, +bad}:
      Compd{w, m, way, bad, {==}, jo, ok, Sl.later_refl(w, m), St.May.yes{{==}}}
    case 1n++p Jb.piece{+q, +at, +x, +X}:
      +px = jo
      go_next(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.Piece.next(L.Comp.run(p, L.Comp.fields{St.st(m), q, at, x}, g, l, j), q, at, x), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.piece{q, at, x, X}), Md.cmp{}, w2 => +m2 => ok2 => +J2 => jo2 => comp(p, J2, c, i, hc, no, g, k, l, j, hu, ho, w2, m2, ok2, jo2),
              piece_then(c, w, m, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), q, at, x, X, px, L.Comp.run(p, L.Comp.fields{St.st(m), q, at, x}, g, l, j), comp(p, Jb.fields{q, at, x, X}, c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, px)))
    case 1n++p Jb.fields{+q, +at, +x, +X}:
      +jo = jo
      go_next(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.Fields.of(L.Piece.way(x, g, l, j, at), St.st(m), q, at, x), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.fields{q, at, x, X}), Md.fields{}, w2 => +m2 => ok2 => +J2 => jo2 => comp(p, J2, c, i, hc, no, g, k, l, j, hu, ho, w2, m2, ok2, jo2),
        fields_step(L.Piece.way(x, g, l, j, at), c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, q, at, x, X, jo, piece(c, w, i, no, g, k, l, j, at, x, X, hu, ho, jo), {==}))
    case 1n++p Jb.first{True{}, +a, +q, +at, +x, +y, +A, +B}:
      +jo = jo
      go_next(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.First.next(L.Comp.run(p, L.Comp.piece{St.st(m), a, L.First(at), x}, g, l, j), q, at, y), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.first{True{}, a, q, at, x, y, A, B}), Md.fields{}, w2 => +m2 => ok2 => +J2 => jo2 => comp(p, J2, c, i, hc, no, g, k, l, j, hu, ho, w2, m2, ok2, jo2),
              first_then(c, w, m, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), a, q, at, x, y, A, B, R.snd(St.Is(c, w, x, A), St.Is(c, w, y, B), jo), L.Comp.run(p, L.Comp.piece{St.st(m), a, L.First(at), x}, g, l, j), comp(p, Jb.piece{a, L.First(at), x, A}, c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, R.fst(St.Is(c, w, x, A), St.Is(c, w, y, B), jo))))
    case 1n++p Jb.first{False{}, +a, +q, +at, +x, +y, +A, +B}:
      +jo = jo
      go_next(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.First.dead(L.Piece.way(x, g, l, j, L.First(at)), St.st(m), q, at, y), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.first{False{}, a, q, at, x, y, A, B}), Md.fields{}, w2 => +m2 => ok2 => +J2 => jo2 => comp(p, J2, c, i, hc, no, g, k, l, j, hu, ho, w2, m2, ok2, jo2),
              first_step(L.Piece.way(x, g, l, j, L.First(at)), c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, a, q, at, x, y, A, B, R.fst(St.Is(c, w, x, A), St.Is(c, w, y, B), jo), R.snd(St.Is(c, w, x, A), St.Is(c, w, y, B), jo), piece(c, w, i, no, g, k, l, j, L.First(at), x, A, hu, ho, R.fst(St.Is(c, w, x, A), St.Is(c, w, y, B), jo))))
    case 1n++p Jb.rest{+less, +q, +at, +y, +B}:
      rest_then(c, w, m, less, Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.fields{q, L.Second(at), y, B}), L.Comp.run(p, L.Comp.fields{St.st(m), q, L.Second(at), y}, g, l, j), comp(p, Jb.fields{q, L.Second(at), y, B}, c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, jo))
    case 1n++p Jb.visit{+bad, L.Pat.hole{}, +at, +x, +X}:
      Compd{w, m, 2n, bad, {==}, {==}, ok, Sl.later_refl(w, m), St.May.yes{{==}}}
    case 1n++p Jb.visit{+bad, L.Pat.pair{+a, +q}, +at, +x, +X}:
      +px = jo
      +b = L.Path.same(bad, L.First(at))
      go_next(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.Visit.next(L.Comp.run(p, L.Visit.first(b, St.st(m), a, L.First(at), x), g, l, j), bad, q, L.Second(at), x), Val(R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), Jb.visit{bad, L.Pat.pair{a, q}, at, x, X}), Md.cmp{}, w2 => +m2 => ok2 => +J2 => jo2 => comp(p, J2, c, i, hc, no, g, k, l, j, hu, ho, w2, m2, ok2, jo2),
        visit_then(c, w, m, R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), a, q, bad, at, x, X, px, L.Comp.run(p, L.Visit.first(b, St.st(m), a, L.First(at), x), g, l, j), in_run(c, w, m, C => L.Comp.run(p, C, g, l, j), R.gd(St.Ctx.N(c), St.Ctx.ds(c), i, g, k), U32.to_nat(j), L.Visit.first(b, St.st(m), a, L.First(at), x), InJ(b, a, L.First(at), x, X), in_ok(b, c, w, m, a, L.First(at), x, X, px),
          j2 => comp(p, InJ(b, a, L.First(at), x, X), c, i, hc, no, g, k, l, j, hu, ho, w, m, ok, j2))))
