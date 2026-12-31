# arrays: the numbers of elements
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_num.bend as M
import ./gc_mem.bend as Gm
import ./gc_lin.bend as L
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/nums.bend as Nu

# 2^k as a literal
def Pow(+k: Nat) -> U32:
  M.Twice(k, 1)

def Good(+k: Nat) -> Bool:
  M.Twice.fits(k, 1) && U32.is_lt(Pow(k), 16777216)

def Goods(n: Nat) -> Bool:
  match n:
    case 0n:
      Good(0n)
    case 1n+(+p):
      Good(1n+p) && Goods(p)

def goods.at(n: Nat, +k: Nat, h: {Goods(n) == True{} : Bool}, le: Sp.Alt(Sp.Le(n, k), Sp.Le(1n+k, n)), +top: Sp.Le(k, n)) -> {Good(k) == True{} : Bool}:
  match n le:
    case 0n _:
      %Equal.sym(Nat, k, 0n, K.le.zero(k, top)) : {Good(_) == True{} : Bool}
      h
    case 1n+(+p) Inl{l}:
      %L.le.anti(1n+p, k, l, top) : {Good(_) == True{} : Bool}
      K.and.l(Good(1n+p), Goods(p), h)
    case 1n+(+p) Inr{+l}:
      goods.at(p, k, K.and.r(Good(1n+p), Goods(p), h), Gm.le.or(p, k), l)

# with no parameter: the kernel has values only for a closed term
def goods.all() -> {Goods(Nu.n23()) == True{} : Bool}:
  {==}

def good(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {Good(k) == True{} : Bool}:
  goods.at(Nu.n23(), k, goods.all(), Gm.le.or(Nu.n23(), k), le)

def twice.size(k: Nat, +j: Nat) -> {M.Nat.twice(k, Nt.Flat.size(j)) == Nt.Flat.size(Nat.add(k, j)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, 1n+Nat.add(p, j), Nat.add(p, 1n+j), Equal.sym(Nat, Nat.add(p, 1n+j), 1n+Nat.add(p, j), K.add.succ(p, j))) : {M.Nat.twice(p, Nt.Flat.size(1n+j)) == Nt.Flat.size(_) : Nat}
      twice.size(p, 1n+j)

def pow.nat(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {U32.to_nat(Pow(k)) == Nt.Flat.size(k) : Nat}:
  Equal.trans(Nat, U32.to_nat(Pow(k)), M.Nat.twice(k, 1n), Nt.Flat.size(k), M.lit.twice(k, 1, K.and.l(M.Twice.fits(k, 1), U32.is_lt(Pow(k), 16777216), good(k, le))),
    (%K.add.zero(k) : {M.Nat.twice(k, Nt.Flat.size(0n)) == Nt.Flat.size(_) : Nat}; twice.size(k, 0n)))

# the number of elements as a literal
def size.lit(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {U32.from_nat(Nt.Flat.size(k)) == Pow(k) : U32}:
  %pow.nat(k, le) : {U32.from_nat(_) == Pow(k) : U32}
  U321.back(Pow(k))

def size.back(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {U32.to_nat(U32.from_nat(Nt.Flat.size(k))) == Nt.Flat.size(k) : Nat}:
  %Equal.sym(U32, U32.from_nat(Nt.Flat.size(k)), Pow(k), size.lit(k, le)) : {U32.to_nat(_) == Nt.Flat.size(k) : Nat}
  pow.nat(k, le)

def size.fits(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {Nt.Nat.fits(Nt.Flat.size(k)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Nt.Flat.size(k))), Nt.Flat.size(k), size.back(k, le)) : {Nat.is_eq(_, Nt.Flat.size(k)) == True{} : Bool}
  K.eq.refl(Nt.Flat.size(k))

def at.zero(k: Nat) -> {Nt.Flat.is_at(k, 0n) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      at.zero(p)

def code.zero(+k: Nat) -> {Nt.Flat.code(0n, k) == Nt.Flat.size(k) : Nat}:
  K.add.zero(Nt.Flat.size(k))

# 2^k elements from the first one on
def fits.zero(+k: Nat, +le: Sp.Le(k, Nt.Flat.depth())) -> {Nt.Flat.fits(0n, k) == True{} : Bool}:
  %Equal.sym(Nat, Nt.Flat.code(0n, k), Nt.Flat.size(k), code.zero(k)) : {(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, 0n) && U32.is_lt(U32.from_nat(_), 16777216) && Nt.Nat.fits(_)) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(Nt.Flat.size(k)), Pow(k), size.lit(k, le)) : {(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, 0n) && U32.is_lt(_, 16777216) && Nt.Nat.fits(Nt.Flat.size(k))) == True{} : Bool}
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, 0n)
  +c = U32.is_lt(Pow(k), 16777216)
  +d = Nt.Nat.fits(Nt.Flat.size(k))
  K.and.i((a && b) && c, d, K.and.i(a && b, c, K.and.i(a, b, le, at.zero(k)), K.and.r(M.Twice.fits(k, 1), c, good(k, le))), size.fits(k, le))

def half.double(n: Nat) -> {Nt.Nat.half(Nat.double(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, Nt.Nat.half(Nat.double(p)), p, half.double(p))

def double.one(n: Nat) -> {Nat.is_eq(Nat.double(n), 1n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the exponent of the number of elements
def log.size(m: Nat, k: Nat, +le: Sp.Le(1n+k, m)) -> {Nt.Flat.log(m, Nt.Flat.size(k)) == Some{k} : Maybe<&2, Nat>}:
  match m k:
    case 0n +k0:
      K.ff({Nt.Flat.log(0n, Nt.Flat.size(k0)) == Some{k0} : Maybe<&2, Nat>}, le)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+j):
      +n = Nt.Flat.size(j)
      %Equal.sym(Bool, Nat.is_eq(Nat.double(n), 1n), False{}, double.one(n)) : {Nt.Flat.log.if(_, Nat.is_eq(Nat.double(Nt.Nat.half(Nat.double(n))), Nat.double(n)), Nt.Flat.log(p, Nt.Nat.half(Nat.double(n)))) == Some{1n+j} : Maybe<&2, Nat>}
      %Equal.sym(Nat, Nt.Nat.half(Nat.double(n)), n, half.double(n)) : {Nt.Flat.log.if(False{}, Nat.is_eq(Nat.double(_), Nat.double(n)), Nt.Flat.log(p, _)) == Some{1n+j} : Maybe<&2, Nat>}
      %Equal.sym(Bool, Nat.is_eq(Nat.double(n), Nat.double(n)), True{}, K.eq.refl(Nat.double(n))) : {Nt.Flat.log.if(False{}, _, Nt.Flat.log(p, n)) == Some{1n+j} : Maybe<&2, Nat>}
      %Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(p, n), Some{j}, log.size(p, j, le)) : {Nt.Flat.log.if(False{}, True{}, _) == Some{1n+j} : Maybe<&2, Nat>}
      {==}

# the array of a new block
def whole(+a: Nat, +k: Nat, +le: Sp.Le(k, Nt.Flat.depth()), +fits: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.arr{}, Nt.Wd.adr{a}, Nt.Wd.num{Nt.Flat.size(k)}) == Some{Nt.Wd.arr{a, 0n, k, True{}}} : Maybe<&2, Nt.Wd>}:
  +w = {Nt.Wd.arr{a, 0n, k, True{}} : Nt.Wd}
  %Equal.sym(Maybe<&2, Nat>, Nt.Flat.log(Nu.n24(), Nt.Flat.size(k)), Some{k}, log.size(Nu.n24(), k, le)) :
    {Maybe.bind(&2, Nt.Wd, Nt.Wd, Maybe.map(&2, Nat, Nt.Wd, j => Nt.Wd.arr{a, 0n, j, True{}}, _), x => Nt.Wd.fit(x)) == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Bool, Nt.Nat.fits8(a), True{}, fits) : {Nt.Op.fit(_ && Nt.Flat.fits(0n, k), w) == Some{w} : Maybe<&2, Nt.Wd>}
  %Equal.sym(Bool, Nt.Flat.fits(0n, k), True{}, fits.zero(k, le)) : {Nt.Op.fit(_, w) == Some{w} : Maybe<&2, Nt.Wd>}
  {==}

def count.of(x: U32, +n: Nat, +z: Nt.Wd, +e: {U32.to_nat(x) == n : Nat}, h: {Nt.Nat.fits(n) == True{} : Bool}) ->
  {Nt.Exp.op.run(Nt.Op.num{}, Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{x})}, w => Nt.Wd.fit(w)), Some{z}) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  match x:
    case U32{+w}:
      %e : {Nt.Op.run(Nt.Op.num{}, Nt.Wd.u32{w}, z) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
      O.fit.yes(Nt.Wd.num{U32.to_nat(U32{w})}, Nt.Nat.fits(U32.to_nat(U32{w})), (%Equal.sym(Nat, U32.to_nat(U32{w}), n, e) : {Nt.Nat.fits(_) == True{} : Bool}; h))

# the number of elements of an array
def count(+a: Nat, +s: Nat, +k: Nat, +u: Bool, +y: Nt.Wd, +z: Nt.Wd, +le: Sp.Le(k, Nt.Flat.depth())) ->
  {Nt.Exp.op.run(Nt.Op.num{}, Nt.Op.run(Nt.Op.count{}, Nt.Wd.arr{a, s, k, u}, y), Some{z}) == Some{Nt.Wd.num{Nt.Flat.size(k)}} : Maybe<&2, Nt.Wd>}:
  count.of(U32.from_nat(Nt.Flat.size(k)), Nt.Flat.size(k), z, size.back(k, le), size.fits(k, le))
