import Base
import ../../../Shared/shared.bend as Sd
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../store.bend as S
import ../read.bend as R
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./store_keep.bend as Kp
import ./store_loose.bend as Lo
import ./store_name.bend as Nm
import ./store_mat.bend as Ma
import ./store_bits.bend as B
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ./top_data.bend as Da
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ./read_letter.bend as Rl
import ./read_keep.bend as Rk
import ./top_over.bend as Ov
import ../../../Compiler/Prims/proofs/kit.bend as Pk

# A number for a name of the reader
# =================================

def len(M: Mg.Names) -> Nat:
  List.length(&2, Mg.Name, M)

# Names with one more
# -------------------

def len_app(M: Mg.Names, -k: Mg.Name) -> {len(Rk.Named(M, k)) == 1n+len(M) : Nat}:
  match M:
    case Nil{}:
      {==}
    case Con{h, t}:
      Equal.cong(Nat, Nat, x => 1n+x, len(Rk.Named(t, k)), 1n+len(t), len_app(t, k))

def go_app(M: Mg.Names, -k: Mg.Name, i: Nat, h: {Nat.is_lt(i, len(M)) == True{} : Bool}) -> {Mg.Names.go(Rk.Named(M, k), i) == Mg.Names.go(M, i) : Mg.Name}:
  match M i:
    case Nil{} i:
      K.lt.zero({Mg.Names.go(Rk.Named(Nil{}, k), i) == Mg.Names.go(Nil{}, i) : Mg.Name}, i, h)
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+j:
      go_app(t, k, j, h)

def go_last(M: Mg.Names, -k: Mg.Name) -> {Mg.Names.go(Rk.Named(M, k), len(M)) == k : Mg.Name}:
  match M:
    case Nil{}:
      {==}
    case Con{x, t}:
      go_last(t, k)

def and_l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  K.and.l(a, b, h)

def has_app(+M: Mg.Names, -k: Mg.Name, +x: U32, +h: {Mg.Names.has(M, x) == True{} : Bool}) -> {Mg.Names.has(Rk.Named(M, k), x) == True{} : Bool}:
  %Equal.sym(Nat, len(Rk.Named(M, k)), 1n+len(M), len_app(M, k)) : {Bool.and(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), _)) == True{} : Bool}
  %Equal.sym(Bool, Bool.not(U32.is_zero(x)), True{}, K.and.l(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), len(M)), h)) : {Bool.and(_, Nat.is_lt(U32.to_nat(x), 1n+len(M))) == True{} : Bool}
  K.lt.succ(U32.to_nat(x), len(M), K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), len(M)), h))

def get_app(+M: Mg.Names, -k: Mg.Name, +x: U32, h: {Mg.Names.has(M, x) == True{} : Bool}) -> {Mg.Names.get(Rk.Named(M, k), x) == Mg.Names.get(M, x) : Mg.Name}:
  go_app(M, k, U32.to_nat(x), K.and.r(Bool.not(U32.is_zero(x)), Nat.is_lt(U32.to_nat(x), len(M)), h))

def num_up(+M: Mg.Names, -k0: Mg.Name, -k: Mg.Name, +x: U32, r: Rn.Num<M, k, x>) -> Rn.Num<Rk.Named(M, k0), k, x>:
  match r:
    case Rn.Num.none{e}:
      Rn.Num.none{e}
    case Rn.Num.some{+h, e}:
      Rn.Num.some{has_app(M, k0, x, h), Equal.trans(Mg.Name, Mg.Names.get(Rk.Named(M, k0), x), Mg.Names.get(M, x), k, get_app(M, k0, x, h), e)}

def zero_u(+n: Nat, fm: {N.fits(32n, n) == True{} : Bool}, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> {U32.is_zero(U.U(n)) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U.U(n), 0), Nat.is_eq(U32.to_nat(U.U(n)), 0n), Lo.eq_nat(U.U(n), 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U.U(n)), n, T.nat_u(n, fm)) : {Nat.is_eq(_, 0n) == False{} : Bool}
  h

# the last number
def last_has(+M: Mg.Names, -k: Mg.Name, +fm: {N.fits(32n, len(M)) == True{} : Bool}, m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}) -> {Mg.Names.has(Rk.Named(M, k), U.U(len(M))) == True{} : Bool}:
  %Equal.sym(Nat, len(Rk.Named(M, k)), 1n+len(M), len_app(M, k)) : {Bool.and(Bool.not(U32.is_zero(U.U(len(M)))), Nat.is_lt(U32.to_nat(U.U(len(M))), _)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U.U(len(M))), len(M), T.nat_u(len(M), fm)) : {Bool.and(Bool.not(U32.is_zero(U.U(len(M)))), Nat.is_lt(_, 1n+len(M))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(U.U(len(M))), False{}, zero_u(len(M), fm, m1)) : {Bool.and(Bool.not(_), Nat.is_lt(len(M), 1n+len(M))) == True{} : Bool}
  Se.lt_next(len(M))

def last_get(+M: Mg.Names, -k: Mg.Name, +fm: {N.fits(32n, len(M)) == True{} : Bool}) -> {Mg.Names.get(Rk.Named(M, k), U.U(len(M))) == k : Mg.Name}:
  %Equal.sym(Nat, U32.to_nat(U.U(len(M))), len(M), T.nat_u(len(M), fm)) : {Mg.Names.go(Rk.Named(M, k), _) == k : Mg.Name}
  go_last(M, k)

# The numbers after a write
# -------------------------

# the letters of l are at places that are lower than c
def dense_if(z: Bool, +M: Mg.Names, +dense: Ar.Tree<U32>, +d: Nat, fd: P.Full(U32, d, dense), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: Nat, hi: {Nat.is_lt(i, P.Pow(d)) == True{} : Bool}, +j: Nat, hj: {Nat.is_lt(j, P.Pow(d)) == True{} : Bool},
  +k0: Mg.Name, +k: Mg.Name, +fm: {N.fits(32n, len(M)) == True{} : Bool}, m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, +e: {Nat.is_eq(i, j) == z : Bool}, same: @h: {i == j : Nat} -> {k0 == k : Mg.Name}, r: Rn.Num<M, k, P.At(U32, dense, U.U(j))>) ->
  Rn.Num<Rk.Named(M, k0), k, P.At(U32, P.With(U32, dense, U.U(i), U.U(len(M))), U.U(j))>:
  match z:
    case True{}:
      %K.eq.nat(i, j, e) : Rn.Num<Rk.Named(M, k0), k, P.At(U32, P.With(U32, dense, U.U(i), U.U(len(M))), U.U(_))>
      %Equal.sym(U32, P.At(U32, P.With(U32, dense, U.U(i), U.U(len(M))), U.U(i)), U.U(len(M)), P.with_same(U32, dense, U.U(i), U.U(len(M)))) : Rn.Num<Rk.Named(M, k0), k, _>
      Rn.Num.some{last_has(M, k0, fm, m1), Equal.trans(Mg.Name, Mg.Names.get(Rk.Named(M, k0), U.U(len(M))), k0, k, last_get(M, k0, fm), same(K.eq.nat(i, j, e)))}
    case False{}:
      %Equal.sym(U32, P.At(U32, P.With(U32, dense, U.U(i), U.U(len(M))), U.U(j)), P.At(U32, dense, U.U(j)), P.with_other(U32, d, dense, i, j, U.U(len(M)), fd, fp, hi, hj, e)) : Rn.Num<Rk.Named(M, k0), k, _>
      num_up(M, k0, k, P.At(U32, dense, U.U(j)), r)

def sub_tail(-h: Se.Lt, -t: Se.Lts, -l: Se.Lts, s: Se.Sub<Con{h, t}, l>) -> Se.Sub<t, l>:
  match s:
    case Se.Sub.same{e}:
      Se.Sub.more{h, t, Se.Sub.same{{==}}, e}
    case Se.Sub.more{h2, r, s, e}:
      Se.Sub.more{h2, r, sub_tail(h, t, r, s), e}

def head_in(-h: Se.Lt, -t: Se.Lts, -l: Se.Lts, s: Se.Sub<Con{h, t}, l>) -> Se.In<l, h>:
  Se.in_sub(Con{h, t}, l, h, s, Se.In.here{t, {==}})

def small_of(-v: Se.Lts, -rows: Ar.Tree<R.Letter>, -e: Se.Lt, r: Se.Row.Is<v, rows, e>) -> {Nat.is_lt(U32.to_nat(Se.Place(e)), Se.Len(v)) == True{} : Bool}:
  match r:
    case Se.Row.Is{at, nx, lo, sm}:
      sm

def at_low(+v: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(v, rows), fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, -i: U32, -k: Mg.Name, a: Rn.At<v, i, k>) -> {Nat.is_lt(U32.to_nat(i), Se.Len(v)) == True{} : Bool}:
  match a:
    case Rn.At{b, p, n, in}:
      small_of(v, rows, Se.Lt{i, b, p, n, k}, Se.row_is(v, rows, Se.Lt{i, b, p, n, k}, ok, in, fl))

def dense_one(+M: Mg.Names, +dense: Ar.Tree<U32>, +d: Nat, +fd: P.Full(U32, d, dense), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: U32, hi: {Nat.is_lt(U32.to_nat(i), P.Pow(d)) == True{} : Bool}, +j: U32, hj: {Nat.is_lt(U32.to_nat(j), P.Pow(d)) == True{} : Bool},
  +k0: Mg.Name, +k: Mg.Name, +fm: {N.fits(32n, len(M)) == True{} : Bool}, m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, same: @h: {i == j : U32} -> {k0 == k : Mg.Name}, r: Rn.Num<M, k, P.At(U32, dense, j)>) ->
  Rn.Num<Rk.Named(M, k0), k, P.At(U32, P.With(U32, dense, i, U.U(len(M))), j)>:
  %T.u_nat(j) : Rn.Num<Rk.Named(M, k0), k, P.At(U32, P.With(U32, dense, i, U.U(len(M))), _)>
  %T.u_nat(i) : Rn.Num<Rk.Named(M, k0), k, P.At(U32, P.With(U32, dense, _, U.U(len(M))), U.U(U32.to_nat(j)))>
  dense_if(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), M, dense, d, fd, fp, U32.to_nat(i), hi, U32.to_nat(j), hj, k0, k, fm, m1, {==}, h => same(T.to_inj(i, j, h)),
    (%Equal.sym(U32, U.U(U32.to_nat(j)), j, T.u_nat(j)) : Rn.Num<M, k, P.At(U32, dense, _)>; r))

def dense_up(t: Se.Lts, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, +M: Mg.Names, +dense: Ar.Tree<U32>, +d: Nat, +fd: P.Full(U32, d, dense), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +ls: {Nat.is_le(Se.Len(v), P.Pow(d)) == True{} : Bool},
  +i: U32, +k0: Mg.Name, +a: Rn.At<v, i, k0>, +fm: {N.fits(32n, len(M)) == True{} : Bool}, +m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, +s: Se.Sub<t, v>, r: Rn.Dense(t, dense, M)) ->
  Rn.Dense(t, P.With(U32, dense, i, U.U(len(M))), Rk.Named(M, k0)):
  match t:
    case Nil{}:
      r
    case Con{Se.Lt{+j, +b, +p, +n, +k}, +t}:
      Ar.Both{x, y} = r
      +aj : Rn.At<v, j, k> = Rn.At{b, p, n, head_in(Se.Lt{j, b, p, n, k}, t, v, s)}
      Ar.Both{
        dense_one(M, dense, d, fd, fp, i, K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, i, k0, a), ls), j, K.lt.le.lt(U32.to_nat(j), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, j, k, aj), ls), k0, k, fm, m1,
          h => Rl.name_at(v, rows, ok, fl, j, k0, k, (%h : Rn.At<v, _, k0>; a), aj), x),
        dense_up(t, v, rows, ok, fl, M, dense, d, fd, fp, ls, i, k0, a, fm, m1, sub_tail(Se.Lt{j, b, p, n, k}, t, v, s), y)}

# after a write of x at i, the place j has a number yet
def nz_if(z: Bool, +dense: Ar.Tree<U32>, +d: Nat, fd: P.Full(U32, d, dense), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: Nat, hi: {Nat.is_lt(i, P.Pow(d)) == True{} : Bool}, +j: Nat, hj: {Nat.is_lt(j, P.Pow(d)) == True{} : Bool}, +x: U32, nx: {U32.is_zero(x) == False{} : Bool},
  +e: {Nat.is_eq(i, j) == z : Bool}, r: {U32.is_zero(P.At(U32, dense, U.U(j))) == False{} : Bool}) -> {U32.is_zero(P.At(U32, P.With(U32, dense, U.U(i), x), U.U(j))) == False{} : Bool}:
  match z:
    case True{}:
      %K.eq.nat(i, j, e) : {U32.is_zero(P.At(U32, P.With(U32, dense, U.U(i), x), U.U(_))) == False{} : Bool}
      %Equal.sym(U32, P.At(U32, P.With(U32, dense, U.U(i), x), U.U(i)), x, P.with_same(U32, dense, U.U(i), x)) : {U32.is_zero(_) == False{} : Bool}
      nx
    case False{}:
      %Equal.sym(U32, P.At(U32, P.With(U32, dense, U.U(i), x), U.U(j)), P.At(U32, dense, U.U(j)), P.with_other(U32, d, dense, i, j, x, fd, fp, hi, hj, e)) : {U32.is_zero(_) == False{} : Bool}
      r

def nz_up(+dense: Ar.Tree<U32>, +d: Nat, fd: P.Full(U32, d, dense), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: U32, hi: {Nat.is_lt(U32.to_nat(i), P.Pow(d)) == True{} : Bool}, +j: U32, hj: {Nat.is_lt(U32.to_nat(j), P.Pow(d)) == True{} : Bool}, +x: U32, nx: {U32.is_zero(x) == False{} : Bool},
  r: {U32.is_zero(P.At(U32, dense, j)) == False{} : Bool}) -> {U32.is_zero(P.At(U32, P.With(U32, dense, i, x), j)) == False{} : Bool}:
  %T.u_nat(j) : {U32.is_zero(P.At(U32, P.With(U32, dense, i, x), _)) == False{} : Bool}
  %T.u_nat(i) : {U32.is_zero(P.At(U32, P.With(U32, dense, _, x), U.U(U32.to_nat(j)))) == False{} : Bool}
  nz_if(Nat.is_eq(U32.to_nat(i), U32.to_nat(j)), dense, d, fd, fp, U32.to_nat(i), hi, U32.to_nat(j), hj, x, nx, {==},
    (%Equal.sym(U32, U.U(U32.to_nat(j)), j, T.u_nat(j)) : {U32.is_zero(P.At(U32, dense, _)) == False{} : Bool}; r))

def cov_new(+v: Se.Lts, +dense: Ar.Tree<U32>, +i: U32, +x: U32, nx: {U32.is_zero(x) == False{} : Bool}, -k0: Mg.Name, a: Rn.At<v, i, k0>) -> Rn.Cov<k0, v, P.With(U32, dense, i, x)>:
  match a:
    case Rn.At{b, p, n, in}:
      Rn.Cov{i, b, p, n, in, (%Equal.sym(U32, P.At(U32, P.With(U32, dense, i, x), i), x, P.with_same(U32, dense, i, x)) : {U32.is_zero(_) == False{} : Bool}; nx)}

def cov_write(L: Mg.Names, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +fl: {N.fits(32n, Se.Len(v)) == True{} : Bool}, +dense: Ar.Tree<U32>, +d: Nat, +fd: P.Full(U32, d, dense), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +ls: {Nat.is_le(Se.Len(v), P.Pow(d)) == True{} : Bool},
  +i: U32, +x: U32, +nx: {U32.is_zero(x) == False{} : Bool}, -k0: Mg.Name, +a: Rn.At<v, i, k0>, r: Rn.Covered(L, v, dense)) -> Rn.Covered(List.append(&2, Mg.Name, L, [k0]), v, P.With(U32, dense, i, x)):
  match L:
    case Nil{}:
      Ar.Both{cov_new(v, dense, i, x, nx, k0, a), r}
    case Con{+k, t}:
      Ar.Both{Rn.Cov{+j, +b, +p, +n, +in, nz}, y} = r
      Ar.Both{
        Rn.Cov{j, b, p, n, in,
          nz_up(dense, d, fd, fp, i, K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, i, k0, a), ls), j, K.lt.le.lt(U32.to_nat(j), Se.Len(v), P.Pow(d), at_low(v, rows, ok, fl, j, k, Rn.At{b, p, n, in}), ls), x, nx, nz)},
        cov_write(t, v, rows, ok, fl, dense, d, fd, fp, ls, i, x, nx, k0, a, y)}

def rest_app(M: Mg.Names, -k: Mg.Name, m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}) -> {Rn.Rest(Rk.Named(M, k)) == List.append(&2, Mg.Name, Rn.Rest(M), [k]) : Mg.Names}:
  match M:
    case Nil{}:
      K.ff({Rn.Rest(Rk.Named(Nil{}, k)) == List.append(&2, Mg.Name, Rn.Rest(Nil{}), [k]) : Mg.Names}, Equal.sym(Bool, True{}, False{}, m1))
    case Con{_, t}:
      {==}

def lt_true(-p: Nat, -q: Nat, -c: Nat, -z: Bool, e: {p == q : Nat}, h: {Nat.is_lt(p, c) == True{} : Bool}) -> {Bool.or(Nat.is_lt(q, c), z) == True{} : Bool}:
  %e : {Bool.or(Nat.is_lt(_, c), z) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(p, c), True{}, h) : {Bool.or(_, z) == True{} : Bool}
  {==}

def blank_if(z: Bool, +dense: Ar.Tree<U32>, +d: Nat, fd: P.Full(U32, d, dense), fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: Nat, hi: {Nat.is_lt(i, P.Pow(d)) == True{} : Bool}, +p: Nat, hp: {Nat.is_lt(p, P.Pow(d)) == True{} : Bool}, +c: Nat, ic: {Nat.is_lt(i, c) == True{} : Bool}, +x: U32,
  +e: {Nat.is_eq(i, p) == z : Bool}, r: {Bool.or(Nat.is_lt(p, c), U32.is_zero(P.At(U32, dense, U.U(p)))) == True{} : Bool}) -> {Bool.or(Nat.is_lt(p, c), U32.is_zero(P.At(U32, P.With(U32, dense, U.U(i), x), U.U(p)))) == True{} : Bool}:
  match z:
    case True{}:
      lt_true(i, p, c, U32.is_zero(P.At(U32, P.With(U32, dense, U.U(i), x), U.U(p))), K.eq.nat(i, p, e), ic)
    case False{}:
      %Equal.sym(U32, P.At(U32, P.With(U32, dense, U.U(i), x), U.U(p)), P.At(U32, dense, U.U(p)), P.with_other(U32, d, dense, i, p, x, fd, fp, hi, hp, e)) : {Bool.or(Nat.is_lt(p, c), U32.is_zero(_)) == True{} : Bool}
      r

def blank_write(n: Nat, +d: Nat, +hn: {Nat.is_le(n, P.Pow(d)) == True{} : Bool}, +dense: Ar.Tree<U32>, +fd: P.Full(U32, d, dense), +fp: {N.fits(32n, P.Pow(d)) == True{} : Bool}, +i: Nat, +hi: {Nat.is_lt(i, P.Pow(d)) == True{} : Bool}, +c: Nat, +ic: {Nat.is_lt(i, c) == True{} : Bool}, +x: U32,
  r: Rn.Blank(n, dense, c)) -> Rn.Blank(n, P.With(U32, dense, U.U(i), x), c):
  match n:
    case 0n:
      r
    case 1n++p:
      Ar.Both{x0, y} = r
      +hp = K.le.lt(p, P.Pow(d), hn)
      Ar.Both{blank_if(Nat.is_eq(i, p), dense, d, fd, fp, i, hi, p, hp, c, ic, x, {==}, x0), blank_write(p, d, K.lt.weak(p, P.Pow(d), hp), dense, fd, fp, i, hi, c, ic, x, y)}

# A name with no number is not among them
# ---------------------------------------

def cov_not(+k: Mg.Name, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, ok: Se.LtsOk(v, rows), +dense: Ar.Tree<U32>, -i: U32, a: Rn.At<v, i, k>, z: {U32.is_zero(P.At(U32, dense, i)) == True{} : Bool}, c: Rn.Cov<k, v, dense>) -> Empty:
  match c:
    case Rn.Cov{j, b, p, n, in, nz}:
      Rn.ff2(Empty, U32.is_zero(P.At(U32, dense, i)), z,
        (%Rn.name_one(k, v, rows, ok, j, i, Rn.At{b, p, n, in}, a) : {U32.is_zero(P.At(U32, dense, _)) == False{} : Bool}; nz))

def not_if(z: Bool, -q: Bool, -j: Mg.Name, -k: Mg.Name, e: {j == k : Mg.Name} -> Empty, f: @h: {z == True{} : Bool} -> {j == k : Mg.Name}, r: {q == False{} : Bool}) -> {Bool.or(z, q) == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, e(f({==})))
    case False{}:
      r

def not_there(L: Mg.Names, +k: Mg.Name, +v: Se.Lts, -rows: Ar.Tree<R.Letter>, +ok: Se.LtsOk(v, rows), +dense: Ar.Tree<U32>, -i: U32, +a: Rn.At<v, i, k>, +z: {U32.is_zero(P.At(U32, dense, i)) == True{} : Bool}, c: Rn.Covered(L, v, dense)) -> {Th.Names.has(L, k) == False{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      Ar.Both{x, y} = c
      not_if(Sd.Name.is_eq(j, k), Th.Names.has(t, k), j, k, e => cov_not(k, v, rows, ok, dense, i, a, z, (%e : Rn.Cov<_, v, dense>; x)), h => Pk.name.eq(j, k, h), not_there(t, k, v, rows, ok, dense, i, a, z, y))

# The tables with a number more
# -----------------------------

# what the reader has after it looked for the number of the name k
type Dense<-l: Se.Lts, -M: Mg.Names, -e: Nat, -k: Mg.Name, -r: R.Named> is Data:
  Dense.no{n: Da.NM, eq: {r == R.Named{Da.na(n), 0} : R.Named}, z: {Ov.NM.room(n) == 0 : U32}}
  Dense.old{n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, tb: Rn.Tb<n, l, M, e>, h: {Mg.Names.has(M, x) == True{} : Bool}, g: {Mg.Names.get(M, x) == k : Mg.Name}}
  Dense.new{n: Da.NM, x: U32, eq: {r == R.Named{Da.na(n), x} : R.Named}, tb: Rn.Tb<n, l, Rk.Named(M, k), e>, h: {Mg.Names.has(Rk.Named(M, k), x) == True{} : Bool}, g: {Mg.Names.get(Rk.Named(M, k), x) == k : Mg.Name},
    no: {Th.Names.has(Rk.Rest(M), k) == False{} : Bool}, lt: {Nat.is_lt(len(M), P.Pow(e)) == True{} : Bool}}

def rest_is(M: Mg.Names) -> {Rk.Rest(M) == Rn.Rest(M) : Mg.Names}:
  match M:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def tb_number(
  +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +v: Se.Lts, +M: Mg.Names, +e: Nat,
  +hd: {Nat.is_le(d, 24n) == True{} : Bool}, +he: {Nat.is_le(e, 24n) == True{} : Bool},
  +fr: P.Full(R.Letter, d, rows), +fh: P.Full(U32, d, heads), +fd: P.Full(U32, d, dense),
  +ok: Se.LtsOk(v, rows), +lk: Rn.Linked(v, v, heads, d), +hv: Ar.All<U32, x => Se.Nx<v, x>, heads>,
  de: Rn.Dense(v, dense, M), cv: Rn.Covered(Rn.Rest(M), v, dense), bl: Rn.Blank(P.Pow(d), dense, Se.Len(v)), +ls: {Nat.is_le(Se.Len(v), P.Pow(d)) == True{} : Bool}, +l1: {Nat.is_eq(Se.Len(v), 0n) == False{} : Bool},
  +m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, +i: U32, +k: Mg.Name, +a: Rn.At<v, i, k>, +hc: {Nat.is_lt(len(M), P.Pow(e)) == True{} : Bool}
) -> Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))}, v, Rk.Named(M, k), e>:
  +fl = N.fits.le(32n, Se.Len(v), P.Pow(d), ls, Rn.pow_fit(d, hd))
  +fm = N.fits.le(32n, len(M), P.Pow(e), K.lt.weak(len(M), P.Pow(e), hc), Rn.pow_fit(e, he))
  +il = at_low(v, rows, ok, fl, i, k, a)
  Rn.Tb{rows, heads, P.With(U32, dense, i, U.U(len(M))), d, v, {==},
    (%Equal.sym(Nat, len(Rk.Named(M, k)), 1n+len(M), len_app(M, k)) : {Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))} == Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U.U(_), U.U(P.Pow(e))} : Da.NM}; {==}),
    hd, he, fr, fh, P.with_full(U32, d, dense, i, U.U(len(M)), fd), ok, lk, hv,
    dense_up(v, v, rows, ok, fl, M, dense, d, fd, Rn.pow_fit(d, hd), ls, i, k, a, fm, m1, Se.Sub.same{{==}}, de),
    (%Equal.sym(Mg.Names, Rn.Rest(Rk.Named(M, k)), List.append(&2, Mg.Name, Rn.Rest(M), [k]), rest_app(M, k, m1)) : Rn.Covered(_, v, P.With(U32, dense, i, U.U(len(M))));
     cov_write(Rn.Rest(M), v, rows, ok, fl, dense, d, fd, Rn.pow_fit(d, hd), ls, i, U.U(len(M)), zero_u(len(M), fm, m1), k, a, cv)),
    (%T.u_nat(i) : Rn.Blank(P.Pow(d), P.With(U32, dense, _, U.U(len(M))), Se.Len(v));
     blank_write(P.Pow(d), d, K.le.refl(P.Pow(d)), dense, fd, Rn.pow_fit(d, hd), U32.to_nat(i), K.lt.le.lt(U32.to_nat(i), Se.Len(v), P.Pow(d), il, ls), Se.Len(v), il, U.U(len(M)), bl)),
    ls, l1, (%Equal.sym(Nat, len(Rk.Named(M, k)), 1n+len(M), len_app(M, k)) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}),
    (%Equal.sym(Nat, len(Rk.Named(M, k)), 1n+len(M), len_app(M, k)) : {Nat.is_le(_, P.Pow(e)) == True{} : Bool}; K.lt.le(len(M), P.Pow(e), hc))}

# The number of a name
# --------------------

def NumOf(-M: Mg.Names, -dense: Ar.Tree<U32>, e: Se.Lt) -> Data:
  match e:
    case Se.Lt{i, _, _, _, k}:
      Rn.Num<M, k, P.At(U32, dense, i)>

def dense_was(-M: Mg.Names, -dense: Ar.Tree<U32>, -h: Se.Lt, -t: Se.Lts, -e: Se.Lt, w: Se.Was<h, t, e>, r: Ar.Both<NumOf(M, dense, h), Rn.Dense(t, dense, M)>, f: Se.In<t, e> -> Rn.Dense(t, dense, M) -> NumOf(M, dense, e)) -> NumOf(M, dense, e):
  match w r:
    case Se.Was.now{eq} Ar.Both{x, y}:
      %Equal.sym(Se.Lt, e, h, eq) : NumOf(M, dense, _)
      x
    case Se.Was.old{p} Ar.Both{x, y}:
      f(p, y)

def dense_at(l: Se.Lts, -M: Mg.Names, -dense: Ar.Tree<U32>, -e: Se.Lt, p: Se.In<l, e>, r: Rn.Dense(l, dense, M)) -> NumOf(M, dense, e):
  match l:
    case Nil{}:
      Se.in_nil(e, NumOf(M, dense, e), p)
    case Con{Se.Lt{+i, +b, +q, +n, +k}, +t}:
      dense_was(M, dense, Se.Lt{i, b, q, n, k}, t, e, Se.was(Se.Lt{i, b, q, n, k}, t, e, p), r, q => y => dense_at(t, M, dense, e, q, y))

def num_at(+v: Se.Lts, -M: Mg.Names, -dense: Ar.Tree<U32>, +i: U32, +k: Mg.Name, a: Rn.At<v, i, k>, r: Rn.Dense(v, dense, M)) -> Rn.Num<M, k, P.At(U32, dense, i)>:
  match a:
    case Rn.At{b, p, n, in}:
      dense_at(v, M, dense, Se.Lt{i, b, p, n, k}, in, r)

def number_new(z: Bool, +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +c: Nat, +l: Se.Lts, +M: Mg.Names, +e: Nat, +he: {Nat.is_le(e, 24n) == True{} : Bool}, +ms: {Nat.is_le(len(M), P.Pow(e)) == True{} : Bool}, +i: U32, +x: U32, +k: Mg.Name,
  fm: {N.fits(32n, len(M)) == True{} : Bool}, +m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, no: {Th.Names.has(Rk.Rest(M), k) == False{} : Bool},
  f: @+h: {Nat.is_lt(len(M), P.Pow(e)) == True{} : Bool} -> Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))}, l, Rk.Named(M, k), e>,
  ez: {U32.is_lt(U.U(len(M)), U.U(P.Pow(e))) == z : Bool}) ->
  Dense<l, M, e, k, R.Name.number(Bool.pick(Nat, z, 1n, 2n), Ar.arr(U32, dense), i, x, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), U.U(len(M)), U.U(P.Pow(e)))>:
  match z:
    case False{}:
      Dense.no{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), 0, dense, U.U(len(M)), U.U(P.Pow(e))}, {==}, {==}}
    case True{}:
      +hc = Rl.lt_back(len(M), e, he, ms, ez)
      +fm = fm
      %Equal.sym(Array<U32>, Array.set(U32, Ar.arr(U32, dense), i, U.U(len(M))), Ar.arr(U32, P.With(U32, dense, i, U.U(len(M)))), P.set_is(U32, dense, i, U.U(len(M)))) :
        Dense<l, M, e, k, R.Named{R.Names{Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), _, U32.inc(U.U(len(M))), U.U(P.Pow(e))}, U.U(len(M))}>
      Dense.new{Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))}, U.U(len(M)), {==}, f(hc), last_has(M, k, fm, m1), last_get(M, k, fm), no, hc}

def number_old(-l: Se.Lts, +n: Da.NM, -M: Mg.Names, -e: Nat, -k: Mg.Name, +x: U32, nz: {U32.is_zero(x) == False{} : Bool}, tb: Rn.Tb<n, l, M, e>, r: Rn.Num<M, k, x>) -> Dense<l, M, e, k, R.Named{Da.na(n), x}>:
  match r:
    case Rn.Num.none{e0}:
      Rn.ff2(Dense<l, M, e, k, R.Named{Da.na(n), x}>, U32.is_zero(x), (%Equal.sym(U32, x, 0, e0) : {U32.is_zero(_) == True{} : Bool}; {==}), nz)
    case Rn.Num.some{h, g}:
      Dense.old{n, x, {==}, tb, h, g}

def number_if(z: Bool, +rows: Ar.Tree<R.Letter>, +heads: Ar.Tree<U32>, +dense: Ar.Tree<U32>, +d: Nat, +c: Nat, +l: Se.Lts, +M: Mg.Names, +e: Nat, +he: {Nat.is_le(e, 24n) == True{} : Bool}, +ms: {Nat.is_le(len(M), P.Pow(e)) == True{} : Bool}, +i: U32, +x: U32, +k: Mg.Name,
  fm: {N.fits(32n, len(M)) == True{} : Bool}, +m1: {Nat.is_eq(len(M), 0n) == False{} : Bool}, no: @h: {U32.is_zero(x) == True{} : Bool} -> {Th.Names.has(Rk.Rest(M), k) == False{} : Bool},
  f: @+h: {Nat.is_lt(len(M), P.Pow(e)) == True{} : Bool} -> Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))}, l, Rk.Named(M, k), e>,
  tb: Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, l, M, e>, r: Rn.Num<M, k, x>, ez: {U32.is_zero(x) == z : Bool}) ->
  Dense<l, M, e, k, R.Name.number(Bool.pick(Nat, z, Bool.pick(Nat, U32.is_lt(U.U(len(M)), U.U(P.Pow(e))), 1n, 2n), 0n), Ar.arr(U32, dense), i, x, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), U.U(len(M)), U.U(P.Pow(e)))>:
  match z:
    case True{}:
      number_new(U32.is_lt(U.U(len(M)), U.U(P.Pow(e))), rows, heads, dense, d, c, l, M, e, he, ms, i, x, k, fm, m1, no(ez), f, {==})
    case False{}:
      number_old(l, Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(c), U.U(P.Pow(d)), dense, U.U(len(M)), U.U(P.Pow(e))}, M, e, k, x, ez, tb, r)

def at_eq(-l: Se.Lts, -v: Se.Lts, el: {v == l : Se.Lts}, -i: U32, -k: Mg.Name, a: Rn.At<l, i, k>) -> Rn.At<v, i, k>:
  %Equal.sym(Se.Lts, v, l, el) : Rn.At<_, i, k>
  a

def number_tables(+n: Da.NM, +l: Se.Lts, +M: Mg.Names, +e: Nat, +tb: Rn.Tb<n, l, M, e>, +i: U32, +k: Mg.Name, +a: Rn.At<l, i, k>, t: Rn.Tb<n, l, M, e>) -> Dense<l, M, e, k, R.Name.dense(Da.na(n), i)>:
  match t:
    case Rn.Tb{+rows, +heads, +dense, +d, +v, +el, +en, +hd, +he, +fr, +fh, +fd, +ok, +lk, +hv, +de, +cv, +bl, +ls, +l1, +m1, +ms}:
      %Equal.sym(Da.NM, n, Rl.NMs(rows, heads, dense, d, Se.Len(v), M, e), en) : Dense<l, M, e, k, R.Name.dense(Da.na(_), i)>
      %Equal.sym(Array<U32> & U32, Array.get(U32, Ar.arr(U32, dense), i), (Ar.arr(U32, dense), P.At(U32, dense, i)), P.get_is(U32, dense, i)) :
        Dense<l, M, e, k, R.Name.numbered(_, i, Ar.arr(R.Letter, rows), Ar.arr(U32, heads), U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), U.U(len(M)), U.U(P.Pow(e)))>
      +a2 = at_eq(l, v, el, i, k, a)
      number_if(U32.is_zero(P.At(U32, dense, i)), rows, heads, dense, d, Se.Len(v), l, M, e, he, ms, i, P.At(U32, dense, i), k, N.fits.le(32n, len(M), P.Pow(e), ms, Rn.pow_fit(e, he)), m1,
        h => (%Equal.sym(Mg.Names, Rk.Rest(M), Rn.Rest(M), rest_is(M)) : {Th.Names.has(_, k) == False{} : Bool}; not_there(Rn.Rest(M), k, v, rows, ok, dense, i, a2, h, cv)),
        hc => (%el : Rn.Tb<Da.NM{rows, heads, U32.sub(U.U(P.Pow(d)), 1), U.U(Se.Len(v)), U.U(P.Pow(d)), P.With(U32, dense, i, U.U(len(M))), U32.inc(U.U(len(M))), U.U(P.Pow(e))}, _, Rk.Named(M, k), e>;
          tb_number(rows, heads, dense, d, v, M, e, hd, he, fr, fh, fd, ok, lk, hv, de, cv, bl, ls, l1, m1, i, k, a2, hc)),
        (%en : Rn.Tb<_, l, M, e>; tb), num_at(v, M, dense, i, k, a2, de), {==})
