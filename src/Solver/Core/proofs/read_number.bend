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
  %Equal.sym(Bool, U32.is_zero(U.U(n)), Nat.is_eq(U32.to_nat(U.U(n)), 0n), Equal.sym(Bool, Nat.is_eq(U32.to_nat(U.U(n)), 0n), U32.is_zero(U.U(n)), Lo.eq_nat(U.U(n), 0))) : {_ == False{} : Bool}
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
