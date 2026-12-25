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
    case 3n Mg.View0{ok, eq}:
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
    case 12n Mg.View0{ok, eq}:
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
    case 16n Mg.View0{ok, eq}:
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
    case 22n Mg.View0{ok, eq}:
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
    case 15n Mg.View0{+ok, eq}:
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
    case 23n Mg.View0{ok, eq}:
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
