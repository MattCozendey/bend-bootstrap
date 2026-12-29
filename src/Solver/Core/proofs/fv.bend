# The free indexes of a term, as bits
# ===================================
#
# Statements for the row field FV (one per stored term): Term.fv is what FV must hold (L1, beside Rowed.cl), and a clear
# bit says that the index is not in the term (L2). Bit k is the index k for k < 31; bit 31 says that an index of 31 or more
# may be there. Under d binders a part's bits go down by d, and bit 31 also fills the d bits below it, which it may now
# stand for: past 31 binders the bits only say "may be", never a wrong "not there".

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ./meaning.bend as Mg
import ./subst_bits.bend as Bi
import ./fv_bits.bend as Bt

# the bit of the index j
def Fv.bit(+j: Nat) -> U32:
  Bool.pick(U32, Nat.is_lt(j, 31n), U32.shln(1, j), 2147483648)

# the bits x of a part under d binders, as the term around it has them
def Fv.down(+x: U32, +d: Nat) -> U32:
  U32.or(U32.shrn(x, d), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, d))))

def Term.fv(T: Bk.Term) -> U32:
  match T:
    case Bk.Term.Var{j}:
      Fv.bit(j)
    case Bk.Term.Ref{_}:
      0
    case Bk.Term.Ann{x, A}:
      U32.or(Term.fv(x), Term.fv(A))
    case Bk.Term.Let{_, v, f}:
      U32.or(Term.fv(v), Fv.down(Term.fv(f), 1n))
    case Bk.Term.Typ{q}:
      Term.fv(q)
    case Bk.Term.Min{a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.All{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Lam{_, f}:
      Fv.down(Term.fv(f), 1n)
    case Bk.Term.App{_, f, x}:
      U32.or(Term.fv(f), Term.fv(x))
    case Bk.Term.Sig{_, A, B}:
      U32.or(Term.fv(A), Fv.down(Term.fv(B), 1n))
    case Bk.Term.Tup{_, a, b}:
      U32.or(Term.fv(a), Term.fv(b))
    case Bk.Term.Prj{h}:
      Term.fv(h)
    case Bk.Term.Enu{_}:
      0
    case Bk.Term.Lab{_}:
      0
    case Bk.Term.Mat{_, h, m}:
      U32.or(Term.fv(h), Term.fv(m))
    case Bk.Term.Efq{}:
      0
    case Bk.Term.Eql{a, b, A}:
      U32.or(Term.fv(a), U32.or(Term.fv(b), Term.fv(A)))
    case Bk.Term.Rfl{}:
      0
    case Bk.Term.Rwt{e, P, f}:
      U32.or(Term.fv(e), U32.or(Fv.down(Term.fv(P), 2n), Term.fv(f)))

# whether the bit i of x is clear
def Fv.clear(+x: U32, +i: Nat) -> Bool:
  U32.is_zero(U32.and(x, U32.shln(1, i)))

# L1: the row of a stored term holds its bits. It goes into Mg.Rowed beside cl, once the row model has the field fv:
#   fv: {fv == Term.fv(T) : U32}
# and each Mk.* of the store keeps it (the store's proofs, as for cl)
def L1(-fv: U32, -T: Bk.Term) -> Data:
  {fv == Term.fv(T) : U32}

# Proof of L2
# -----------

type Cut<-n: Nat, -j: Nat> is Data:
  Below{h: {Nat.is_lt(j, n) == True{} : Bool}, m: {Nat.min(j, n) == j : Nat}}
  Above{d: Nat, e: {Nat.add(n, d) == j : Nat}}

def cut.s(-p: Nat, -q: Nat, c: Cut<p, q>) -> Cut<1n+p, 1n+q>:
  match c:
    case Below{h, m}:
      Below{h, Equal.cong(Nat, Nat, z => 1n+z, Nat.min(q, p), q, m)}
    case Above{d, e}:
      Above{d, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, d), q, e)}

def cut(n: Nat, j: Nat) -> Cut<n, j>:
  match n j:
    case 0n +j0:
      Above{j0, {==}}
    case 1n+_ 0n:
      Below{{==}, {==}}
    case 1n+p 1n+q:
      cut.s(p, q, cut(p, q))

def lt0(d: Nat) -> {Nat.is_lt(d, 0n) == False{} : Bool}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def min0(d: Nat) -> {Nat.min(d, 0n) == 0n : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

def min_up(a: Nat, b: Nat, m: {Nat.min(a, b) == a : Nat}) -> {Nat.min(a, 1n+b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.zero.succ({Nat.min(1n+p, 1n) == 1n+p : Nat}, p, m)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, 1n+q), p, min_up(p, q, K.succ.inj(Nat.min(p, q), p, m)))

def shl_all(k: Nat, +base: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.and(Bi.UBit(U32.shln(1, base), base), shl_all(p, 1n+base))

def shl_go(k: Nat, +base: Nat, i: Nat, hi: {Nat.is_lt(i, k) == True{} : Bool}, ha: {shl_all(k, base) == True{} : Bool}) -> {Bi.UBit(U32.shln(1, Nat.add(base, i)), Nat.add(base, i)) == True{} : Bool}:
  match k i:
    case 0n +i0:
      K.ff({Bi.UBit(U32.shln(1, Nat.add(base, i0)), Nat.add(base, i0)) == True{} : Bool}, (%lt0(i0) : {_ == True{} : Bool}; hi))
    case 1n+p 0n:
      %Equal.sym(Nat, Nat.add(base, 0n), base, K.add.zero(base)) : {Bi.UBit(U32.shln(1, _), Nat.add(base, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(base, 0n), base, K.add.zero(base)) : {Bi.UBit(U32.shln(1, base), _) == True{} : Bool}
      K.and.l(Bi.UBit(U32.shln(1, base), base), shl_all(p, 1n+base), ha)
    case 1n+p 1n++q:
      %Equal.sym(Nat, Nat.add(base, 1n+q), Nat.add(1n+base, q), K.add.succ(base, q)) : {Bi.UBit(U32.shln(1, _), Nat.add(base, 1n+q)) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(base, 1n+q), Nat.add(1n+base, q), K.add.succ(base, q)) : {Bi.UBit(U32.shln(1, Nat.add(1n+base, q)), _) == True{} : Bool}
      shl_go(p, 1n+base, q, hi, K.and.r(Bi.UBit(U32.shln(1, base), base), shl_all(p, 1n+base), ha))

def shl_bit(+i: Nat, hi: {Nat.is_lt(i, 31n) == True{} : Bool}) -> {Bi.UBit(U32.shln(1, i), i) == True{} : Bool}:
  shl_go(31n, 0n, i, hi, {==})

# L2 for any index: bit 31 stands for every index from 31 on
def lacks_bit.go(+j: Nat, c: Cut<31n, j>) -> {Bi.UBit(Fv.bit(j), Nat.min(j, 31n)) == True{} : Bool}:
  match c:
    case Below{+h, +m}:
      %Equal.sym(Bool, Nat.is_lt(j, 31n), True{}, h) : {Bi.UBit(Bool.pick(U32, _, U32.shln(1, j), 2147483648), Nat.min(j, 31n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.min(j, 31n), j, m) : {Bi.UBit(U32.shln(1, j), _) == True{} : Bool}
      shl_bit(j, h)
    case Above{+d, +e}:
      %e : {Bi.UBit(Fv.bit(_), Nat.min(j, 31n)) == True{} : Bool}
      %e : {Bi.UBit(Fv.bit(Nat.add(31n, d)), Nat.min(_, 31n)) == True{} : Bool}
      %Equal.sym(Bool, Nat.is_lt(d, 0n), False{}, lt0(d)) : {Bi.UBit(Bool.pick(U32, _, U32.shln(1, Nat.add(31n, d)), 2147483648), Nat.min(Nat.add(31n, d), 31n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.min(d, 0n), 0n, min0(d)) : {Bi.UBit(2147483648, Nat.add(31n, _)) == True{} : Bool}
      {==}

def lacks_bit(+j: Nat) -> {Bi.UBit(Fv.bit(j), Nat.min(j, 31n)) == True{} : Bool}:
  lacks_bit.go(j, cut(31n, j))

def down_shr1(+x: U32, +k: Nat, h: {Bi.UBit(Fv.down(x, 1n), k) == False{} : Bool}) -> {Bi.UBit(x, 1n+k) == False{} : Bool}:
  Equal.trans(Bool, Bi.UBit(x, 1n+k), Bi.UBit(U32.shr(x), k), False{}, Equal.sym(Bool, Bi.UBit(U32.shr(x), k), Bi.UBit(x, 1n+k), Bt.ubit_shr(x, k)), Bt.or_bit_l(U32.shrn(x, 1n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 1n))), k, h))

def down_fill1(+x: U32, +k: Nat, hF: {Bi.UBit(U32.not(U32.shrn(2147483647, 1n)), k) == True{} : Bool}, h: {Bi.UBit(Fv.down(x, 1n), k) == False{} : Bool}) -> {Bi.UBit(x, 31n) == False{} : Bool}:
  Bt.fill(x, k, U32.not(U32.shrn(2147483647, 1n)), U32.is_zero(U32.and(x, 2147483648)), {==}, hF, Bt.or_bit_r(U32.shrn(x, 1n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 1n))), k, h))

def down_shr2(+x: U32, +k: Nat, h: {Bi.UBit(Fv.down(x, 2n), k) == False{} : Bool}) -> {Bi.UBit(x, 2n+k) == False{} : Bool}:
  Equal.trans(Bool, Bi.UBit(x, 2n+k), Bi.UBit(U32.shr(U32.shr(x)), k), False{}, Equal.sym(Bool, Bi.UBit(U32.shr(U32.shr(x)), k), Bi.UBit(x, 2n+k), Equal.trans(Bool, Bi.UBit(U32.shr(U32.shr(x)), k), Bi.UBit(U32.shr(x), 1n+k), Bi.UBit(x, 2n+k), Bt.ubit_shr(U32.shr(x), k), Bt.ubit_shr(x, 1n+k))), Bt.or_bit_l(U32.shrn(x, 2n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 2n))), k, h))

def down_fill2(+x: U32, +k: Nat, hF: {Bi.UBit(U32.not(U32.shrn(2147483647, 2n)), k) == True{} : Bool}, h: {Bi.UBit(Fv.down(x, 2n), k) == False{} : Bool}) -> {Bi.UBit(x, 31n) == False{} : Bool}:
  Bt.fill(x, k, U32.not(U32.shrn(2147483647, 2n)), U32.is_zero(U32.and(x, 2147483648)), {==}, hF, Bt.or_bit_r(U32.shrn(x, 2n), Bool.pick(U32, U32.is_zero(U32.and(x, 2147483648)), 0, U32.not(U32.shrn(2147483647, 2n))), k, h))

# under one binder, and under two
def down1.go(+x: U32, +j: Nat, c: Cut<30n, j>, h: {Bi.UBit(Fv.down(x, 1n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(1n+j, 31n)) == False{} : Bool}:
  match c:
    case Below{_, +m}:
      %Equal.sym(Nat, Nat.min(j, 30n), j, m) : {Bi.UBit(x, 1n+_) == False{} : Bool}
      down_shr1(x, j, (%min_up(j, 30n, m) : {Bi.UBit(Fv.down(x, 1n), _) == False{} : Bool}; h))
    case Above{d, +e}:
      match d:
        case 0n:
          %e : {Bi.UBit(x, Nat.min(1n+_, 31n)) == False{} : Bool}
          down_shr1(x, 30n, (%Equal.sym(Nat, 30n, j, e) : {Bi.UBit(Fv.down(x, 1n), Nat.min(_, 31n)) == False{} : Bool}; h))
        case 1n++d1:
          %e : {Bi.UBit(x, Nat.min(1n+_, 31n)) == False{} : Bool}
          %Equal.sym(Nat, Nat.min(1n+d1, 0n), 0n, min0(1n+d1)) : {Bi.UBit(x, Nat.add(31n, _)) == False{} : Bool}
          down_fill1(x, 31n, {==}, (%min0(d1) : {Bi.UBit(Fv.down(x, 1n), Nat.add(31n, _)) == False{} : Bool}; %Equal.sym(Nat, Nat.add(30n, 1n+d1), j, e) : {Bi.UBit(Fv.down(x, 1n), Nat.min(_, 31n)) == False{} : Bool}; h))

def down1(+x: U32, +j: Nat, h: {Bi.UBit(Fv.down(x, 1n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(1n+j, 31n)) == False{} : Bool}:
  down1.go(x, j, cut(30n, j), h)

def down2.go(+x: U32, +j: Nat, c: Cut<29n, j>, h: {Bi.UBit(Fv.down(x, 2n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(2n+j, 31n)) == False{} : Bool}:
  match c:
    case Below{_, +m}:
      %Equal.sym(Nat, Nat.min(j, 29n), j, m) : {Bi.UBit(x, 2n+_) == False{} : Bool}
      down_shr2(x, j, (%min_up(j, 30n, min_up(j, 29n, m)) : {Bi.UBit(Fv.down(x, 2n), _) == False{} : Bool}; h))
    case Above{d, +e}:
      match d:
        case 0n:
          %e : {Bi.UBit(x, Nat.min(2n+_, 31n)) == False{} : Bool}
          down_shr2(x, 29n, (%Equal.sym(Nat, 29n, j, e) : {Bi.UBit(Fv.down(x, 2n), Nat.min(_, 31n)) == False{} : Bool}; h))
        case 1n+d1:
          match d1:
            case 0n:
              %e : {Bi.UBit(x, Nat.min(2n+_, 31n)) == False{} : Bool}
              down_fill2(x, 30n, {==}, (%Equal.sym(Nat, 30n, j, e) : {Bi.UBit(Fv.down(x, 2n), Nat.min(_, 31n)) == False{} : Bool}; h))
            case 1n++d2:
              %e : {Bi.UBit(x, Nat.min(2n+_, 31n)) == False{} : Bool}
              %Equal.sym(Nat, Nat.min(2n+d2, 0n), 0n, min0(2n+d2)) : {Bi.UBit(x, Nat.add(31n, _)) == False{} : Bool}
              down_fill2(x, 31n, {==}, (%min0(d2) : {Bi.UBit(Fv.down(x, 2n), Nat.add(31n, _)) == False{} : Bool}; %Equal.sym(Nat, Nat.add(29n, 2n+d2), j, e) : {Bi.UBit(Fv.down(x, 2n), Nat.min(_, 31n)) == False{} : Bool}; h))

def down2(+x: U32, +j: Nat, h: {Bi.UBit(Fv.down(x, 2n), Nat.min(j, 31n)) == False{} : Bool}) -> {Bi.UBit(x, Nat.min(2n+j, 31n)) == False{} : Bool}:
  down2.go(x, j, cut(29n, j), h)

# a clear bit below 31
def clear_min.go(+x: U32, +i: Nat, c: Cut<31n, i>, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(x, i) == True{} : Bool}) -> {Bi.UBit(x, Nat.min(i, 31n)) == False{} : Bool}:
  match c:
    case Below{+h0, +m}:
      %Equal.sym(Nat, Nat.min(i, 31n), i, m) : {Bi.UBit(x, _) == False{} : Bool}
      Bt.clear_at(x, U32.shln(1, i), i, shl_bit(i, h0), b)
    case Above{+d, +e}:
      K.ff({Bi.UBit(x, Nat.min(i, 31n)) == False{} : Bool}, (%lt0(d) : {_ == True{} : Bool}; %Equal.sym(Nat, Nat.add(31n, d), i, e) : {Nat.is_lt(_, 31n) == True{} : Bool}; h))

def clear_min(+x: U32, +i: Nat, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(x, i) == True{} : Bool}) -> {Bi.UBit(x, Nat.min(i, 31n)) == False{} : Bool}:
  clear_min.go(x, i, cut(31n, i), h, b)

def lacks_var(+v: Nat, +j: Nat, c: Bool, e: {Nat.is_eq(v, j) == c : Bool}, h: {Bi.UBit(Fv.bit(v), Nat.min(j, 31n)) == False{} : Bool}) -> {Bool.not(c) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, False{}, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), True{}, Equal.sym(Bool, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), False{}, h), Equal.trans(Bool, Bi.UBit(Fv.bit(v), Nat.min(j, 31n)), Bi.UBit(Fv.bit(j), Nat.min(j, 31n)), True{}, Equal.cong(Nat, Bool, u => Bi.UBit(Fv.bit(u), Nat.min(j, 31n)), v, j, K.eq.nat(v, j, e)), lacks_bit(j)))

def lacks_at(T: Bk.Term, +j: Nat, +h: {Bi.UBit(Term.fv(T), Nat.min(j, 31n)) == False{} : Bool}) -> {Mg.Term.lacks(T, j) == True{} : Bool}:
  match T:
    case Bk.Term.Var{+v}:
      lacks_var(v, j, Nat.is_eq(v, j), {==}, h)
    case Bk.Term.Ref{+k}:
      {==}
    case Bk.Term.Ann{+a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Let{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Typ{+a}:
      lacks_at(a, j, h)
    case Bk.Term.Min{+a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.All{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Lam{+q, +a}:
      lacks_at(a, 1n+j, down1(Term.fv(a), j, h))
    case Bk.Term.App{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Sig{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, 1n+j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h)), lacks_at(b, 1n+j, down1(Term.fv(b), j, Bt.or_bit_r(Term.fv(a), Fv.down(Term.fv(b), 1n), Nat.min(j, 31n), h))))
    case Bk.Term.Tup{+q, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Prj{+a}:
      lacks_at(a, j, h)
    case Bk.Term.Enu{+ks}:
      {==}
    case Bk.Term.Lab{+k}:
      {==}
    case Bk.Term.Mat{+k, +a, +b}:
      K.and.i(Mg.Term.lacks(a, j), Mg.Term.lacks(b, j), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)), lacks_at(b, j, Bt.or_bit_r(Term.fv(a), Term.fv(b), Nat.min(j, 31n), h)))
    case Bk.Term.Efq{}:
      {==}
    case Bk.Term.Eql{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, j), Bool.and(Mg.Term.lacks(b, j), Mg.Term.lacks(x, j)), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h)), K.and.i(Mg.Term.lacks(b, j), Mg.Term.lacks(x, j), lacks_at(b, j, Bt.or_bit_l(Term.fv(b), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h))), lacks_at(x, j, Bt.or_bit_r(Term.fv(b), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Term.fv(b), Term.fv(x)), Nat.min(j, 31n), h)))))
    case Bk.Term.Rfl{}:
      {==}
    case Bk.Term.Rwt{+a, +b, +x}:
      K.and.i(Mg.Term.lacks(a, j), Bool.and(Mg.Term.lacks(b, 2n+j), Mg.Term.lacks(x, j)), lacks_at(a, j, Bt.or_bit_l(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)), K.and.i(Mg.Term.lacks(b, 2n+j), Mg.Term.lacks(x, j), lacks_at(b, 2n+j, down2(Term.fv(b), j, Bt.or_bit_l(Fv.down(Term.fv(b), 2n), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)))), lacks_at(x, j, Bt.or_bit_r(Fv.down(Term.fv(b), 2n), Term.fv(x), Nat.min(j, 31n), Bt.or_bit_r(Term.fv(a), U32.or(Fv.down(Term.fv(b), 2n), Term.fv(x)), Nat.min(j, 31n), h)))))

# L2: a clear bit below 31 says that the index is not in the term
def fv_lacks(T: Bk.Term, +i: Nat, h: {Nat.is_lt(i, 31n) == True{} : Bool}, b: {Fv.clear(Term.fv(T), i) == True{} : Bool}) -> {Mg.Term.lacks(T, i) == True{} : Bool}:
  match T:
    case Bk.Term.Var{+v}:
      lacks_at(Bk.Term.Var{v}, i, clear_min(Term.fv(Bk.Term.Var{v}), i, h, b))
    case Bk.Term.Ref{+k}:
      lacks_at(Bk.Term.Ref{k}, i, clear_min(Term.fv(Bk.Term.Ref{k}), i, h, b))
    case Bk.Term.Ann{+a, +c}:
      lacks_at(Bk.Term.Ann{a, c}, i, clear_min(Term.fv(Bk.Term.Ann{a, c}), i, h, b))
    case Bk.Term.Let{+q, +a, +c}:
      lacks_at(Bk.Term.Let{q, a, c}, i, clear_min(Term.fv(Bk.Term.Let{q, a, c}), i, h, b))
    case Bk.Term.Typ{+a}:
      lacks_at(Bk.Term.Typ{a}, i, clear_min(Term.fv(Bk.Term.Typ{a}), i, h, b))
    case Bk.Term.Min{+a, +c}:
      lacks_at(Bk.Term.Min{a, c}, i, clear_min(Term.fv(Bk.Term.Min{a, c}), i, h, b))
    case Bk.Term.All{+q, +a, +c}:
      lacks_at(Bk.Term.All{q, a, c}, i, clear_min(Term.fv(Bk.Term.All{q, a, c}), i, h, b))
    case Bk.Term.Lam{+q, +a}:
      lacks_at(Bk.Term.Lam{q, a}, i, clear_min(Term.fv(Bk.Term.Lam{q, a}), i, h, b))
    case Bk.Term.App{+q, +a, +c}:
      lacks_at(Bk.Term.App{q, a, c}, i, clear_min(Term.fv(Bk.Term.App{q, a, c}), i, h, b))
    case Bk.Term.Sig{+q, +a, +c}:
      lacks_at(Bk.Term.Sig{q, a, c}, i, clear_min(Term.fv(Bk.Term.Sig{q, a, c}), i, h, b))
    case Bk.Term.Tup{+q, +a, +c}:
      lacks_at(Bk.Term.Tup{q, a, c}, i, clear_min(Term.fv(Bk.Term.Tup{q, a, c}), i, h, b))
    case Bk.Term.Prj{+a}:
      lacks_at(Bk.Term.Prj{a}, i, clear_min(Term.fv(Bk.Term.Prj{a}), i, h, b))
    case Bk.Term.Enu{+ks}:
      lacks_at(Bk.Term.Enu{ks}, i, clear_min(Term.fv(Bk.Term.Enu{ks}), i, h, b))
    case Bk.Term.Lab{+k}:
      lacks_at(Bk.Term.Lab{k}, i, clear_min(Term.fv(Bk.Term.Lab{k}), i, h, b))
    case Bk.Term.Mat{+k, +a, +c}:
      lacks_at(Bk.Term.Mat{k, a, c}, i, clear_min(Term.fv(Bk.Term.Mat{k, a, c}), i, h, b))
    case Bk.Term.Efq{}:
      lacks_at(Bk.Term.Efq{}, i, clear_min(Term.fv(Bk.Term.Efq{}), i, h, b))
    case Bk.Term.Eql{+a, +c, +x}:
      lacks_at(Bk.Term.Eql{a, c, x}, i, clear_min(Term.fv(Bk.Term.Eql{a, c, x}), i, h, b))
    case Bk.Term.Rfl{}:
      lacks_at(Bk.Term.Rfl{}, i, clear_min(Term.fv(Bk.Term.Rfl{}), i, h, b))
    case Bk.Term.Rwt{+a, +c, +x}:
      lacks_at(Bk.Term.Rwt{a, c, x}, i, clear_min(Term.fv(Bk.Term.Rwt{a, c, x}), i, h, b))
