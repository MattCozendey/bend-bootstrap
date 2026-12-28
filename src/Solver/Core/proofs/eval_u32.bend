import Base
import ../../../Compiler/shared/wasm/kit.bend as Kt
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/access.bend as Ac
import ../eval.bend as E
import ./subst_bits.bend as Bi

# Numbers of 32 bits below a power of two
# =======================================

# 2^j, in w bits
def Bit(j: Nat, +w: Nat) -> Word(w):
  match j w:
    case _ 0n:
      WNil{}
    case 0n 1n++p:
      WCon{True{}, Word.zero(p)}
    case 1n+i 1n++p:
      WCon{False{}, Bit(i, p)}

def fits_zero(+w: Nat) -> {N.fits(w, 0n) == True{} : Bool}:
  N.fits.more(0n, w, 0n, {==})

def fits_one(+p: Nat) -> {N.fits(1n+p, 1n) == True{} : Bool}:
  Q.fits.bit(True{}, 0n, p, fits_zero(p))

def fin_lt(b: Bool, x: Cmp, h: {Cmp.is_lt(Word.cmp.fin(b, False{}, x)) == True{} : Bool}) -> {Cmp.is_lt(x) == True{} : Bool}:
  match b x:
    case _ LT{}:
      {==}
    case True{} EQ{}:
      h
    case False{} EQ{}:
      h
    case _ GT{}:
      h

def lt_fin(-b: Bool, x: Cmp, h: {Cmp.is_lt(x) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, x)) == True{} : Bool}:
  match x:
    case LT{}:
      {==}
    case EQ{}:
      Kt.ff({Cmp.is_lt(Word.cmp.fin(b, False{}, EQ{})) == True{} : Bool}, h)
    case GT{}:
      h

def fits_none(n: Nat, e: {n == 0n : Nat}) -> {N.fits(0n, n) == True{} : Bool}:
  %Equal.sym(Nat, n, 0n, e) : {N.fits(0n, _) == True{} : Bool}
  {==}

def below(j: Nat, w: Nat, +n: Nat, +hn: {N.fits(w, n) == True{} : Bool}, h: {Cmp.is_lt(Word.cmp(w, N.from(w, n), Bit(j, w))) == True{} : Bool}) -> {N.fits(j, n) == True{} : Bool}:
  match j w:
    case j 0n:
      Kt.ff({N.fits(j, n) == True{} : Bool}, h)
    case 0n 1n++p:
      fits_none(n, Kt.lt.one(n, (%Kt.lt.cmp(n, 1n) : {_ == True{} : Bool}; (%Q.cmp(1n+p, n, 1n, hn, fits_one(p)) : {Cmp.is_lt(_) == True{} : Bool}; h))))
    case 1n++i 1n++p:
      %Q.halves(n) : {N.fits(1n+i, _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), i, below(i, p, Q.half(n), Q.fits.half(n, p, hn),
        fin_lt(Q.odd(n), Word.cmp(p, N.from(p, Q.half(n)), Bit(i, p)), (%Q.from.half(n, p) : {Cmp.is_lt(Word.cmp(1n+p, _, Bit(1n+i, 1n+p))) == True{} : Bool}; h))))

def zero_of(n: Nat, h: {N.fits(0n, n) == True{} : Bool}) -> {n == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      Kt.ff({1n+p == 0n : Nat}, h)

def above(j: Nat, w: Nat, +n: Nat, hj: {Nat.is_lt(j, w) == True{} : Bool}, h: {N.fits(j, n) == True{} : Bool}) -> {Cmp.is_lt(Word.cmp(w, N.from(w, n), Bit(j, w))) == True{} : Bool}:
  match j w:
    case j 0n:
      Kt.lt.zero({Cmp.is_lt(Word.cmp(0n, N.from(0n, n), Bit(j, 0n))) == True{} : Bool}, j, hj)
    case 0n 1n++p:
      %Equal.sym(Nat, n, 0n, zero_of(n, h)) : {Cmp.is_lt(Word.cmp(1n+p, N.from(1n+p, _), Bit(0n, 1n+p))) == True{} : Bool}
      %Equal.sym(Cmp, Word.cmp(1n+p, N.from(1n+p, 0n), N.from(1n+p, 1n)), Nat.cmp(0n, 1n), Q.cmp(1n+p, 0n, 1n, fits_zero(1n+p), fits_one(p))) : {Cmp.is_lt(_) == True{} : Bool}
      {==}
    case 1n++i 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{Q.odd(n), N.from(p, Q.half(n))}, Q.from.half(n, p)) : {Cmp.is_lt(Word.cmp(1n+p, _, Bit(1n+i, 1n+p))) == True{} : Bool}
      lt_fin(Q.odd(n), Word.cmp(p, N.from(p, Q.half(n)), Bit(i, p)), above(i, p, Q.half(n), hj, Q.fits.half(n, i, h)))

def small(+j: Nat, +n: Nat, +k: U32, ek: {k == U32{Bit(j, 32n)} : U32}, hn: {N.fits(32n, n) == True{} : Bool}, h: {U32.is_lt(U.U(n), k) == True{} : Bool}) -> {N.fits(j, n) == True{} : Bool}:
  below(j, 32n, n, hn, (%ek : {Cmp.is_lt(U32.cmp(U32{N.from(32n, n)}, _)) == True{} : Bool}; (%N.u32.from(n) : {Cmp.is_lt(U32.cmp(_, k)) == True{} : Bool}; h)))

def small_lt(+j: Nat, +n: Nat, +k: U32, ek: {k == U32{Bit(j, 32n)} : U32}, hj: {Nat.is_lt(j, 32n) == True{} : Bool}, h: {N.fits(j, n) == True{} : Bool}) -> {U32.is_lt(U.U(n), k) == True{} : Bool}:
  %Equal.sym(U32, k, U32{Bit(j, 32n)}, ek) : {Cmp.is_lt(U32.cmp(U.U(n), _)) == True{} : Bool}
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Cmp.is_lt(U32.cmp(_, U32{Bit(j, 32n)})) == True{} : Bool}
  above(j, 32n, n, hj, h)

# A double and a product
# ----------------------

def shl_u(+n: Nat) -> {U32.shl(U.U(n)) == U.U(Nat.double(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shl(_) == U.U(Nat.double(n)) : U32}
  %Equal.sym(U32, U.U(Nat.double(n)), U32{N.from(32n, Nat.double(n))}, N.u32.from(Nat.double(n))) : {U32.shl(U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.shl(32n, N.from(32n, n)), N.from(32n, Nat.double(n)), Q.shl.one(32n, n))

def mul_u(+a: Nat, +b: Nat, ha: {N.fits(32n, a) == True{} : Bool}) -> {U32.mul(U.U(a), U.U(b)) == U.U(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U.U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U.U(b)) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.mul(U32{N.from(32n, a)}, _) == U.U(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U.U(Nat.mul(a, b)), U32{N.from(32n, Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.mul(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.mul(a, b)), U.mul(32n, a, b, ha))

def or_of(a: Bool, b: Bool, -G: Type, h: {Bool.or(a, b) == True{} : Bool}, f: {a == True{} : Bool} -> G, g: {b == True{} : Bool} -> G) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def lt31(+n: Nat, h: {N.fits(30n, n) == True{} : Bool}) -> {U32.is_lt(U.U(n), 2147483648) == True{} : Bool}:
  small_lt(31n, n, 2147483648, {==}, {==}, N.fits.more(30n, 1n, n, h))

def double_lt(+n: Nat, hn: {N.fits(32n, n) == True{} : Bool}, h: {U32.is_lt(U.U(n), 536870912) == True{} : Bool}) -> {N.fits(30n, Nat.double(n)) == True{} : Bool}:
  Q.fits.double(n, 29n, small(29n, n, 536870912, {==}, hn, h))

def one_fits(+j: Nat, +i: Nat, +a: Nat, +b: Nat, +j2: U32, +i2: U32, ej: {j2 == U32{Bit(j, 32n)} : U32}, ei: {i2 == U32{Bit(i, 32n)} : U32}, ha: {N.fits(32n, a) == True{} : Bool}, hb: {N.fits(32n, b) == True{} : Bool}, +h: {Bool.and(U32.is_lt(U.U(a), j2), U32.is_lt(U.U(b), i2)) == True{} : Bool}) -> {N.fits(Nat.add(j, i), Nat.mul(a, b)) == True{} : Bool}:
  U.fits.mul(j, i, a, b, small(j, a, j2, ej, ha, Kt.and.l(U32.is_lt(U.U(a), j2), U32.is_lt(U.U(b), i2), h)), small(i, b, i2, ei, hb, Kt.and.r(U32.is_lt(U.U(a), j2), U32.is_lt(U.U(b), i2), h)))

def mul_fits(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}, h: {E.Fast.fits(U.U(a), U.U(b)) == True{} : Bool}) -> {N.fits(30n, Nat.mul(a, b)) == True{} : Bool}:
  or_of(Bool.and(U32.is_lt(U.U(a), 32768), U32.is_lt(U.U(b), 32768)), Bool.or(Bool.and(U32.is_lt(U.U(a), 1024), U32.is_lt(U.U(b), 1048576)), Bool.or(Bool.and(U32.is_lt(U.U(a), 1048576), U32.is_lt(U.U(b), 1024)), Bool.and(U32.is_lt(U.U(a), 512), U32.is_lt(U.U(b), 2097152)))), {N.fits(30n, Nat.mul(a, b)) == True{} : Bool}, h,
    x => one_fits(15n, 15n, a, b, 32768, 32768, {==}, {==}, ha, hb, x),
    y => or_of(Bool.and(U32.is_lt(U.U(a), 1024), U32.is_lt(U.U(b), 1048576)), Bool.or(Bool.and(U32.is_lt(U.U(a), 1048576), U32.is_lt(U.U(b), 1024)), Bool.and(U32.is_lt(U.U(a), 512), U32.is_lt(U.U(b), 2097152))), {N.fits(30n, Nat.mul(a, b)) == True{} : Bool}, y,
      x => one_fits(10n, 20n, a, b, 1024, 1048576, {==}, {==}, ha, hb, x),
      y2 => or_of(Bool.and(U32.is_lt(U.U(a), 1048576), U32.is_lt(U.U(b), 1024)), Bool.and(U32.is_lt(U.U(a), 512), U32.is_lt(U.U(b), 2097152)), {N.fits(30n, Nat.mul(a, b)) == True{} : Bool}, y2,
        x => one_fits(20n, 10n, a, b, 1048576, 1024, {==}, {==}, ha, hb, x),
        x => one_fits(9n, 21n, a, b, 512, 2097152, {==}, {==}, ha, hb, x))))

# The smaller one
# ---------------

# a and b have c in common
type Common<-a: Nat, -b: Nat, -k: U32> is Data:
  Common{c: Nat, a2: Nat, b2: Nat, ek: {k == U.U(1n+c) : U32}, ea: {Nat.add(1n+c, a2) == a : Nat}, eb: {Nat.add(1n+c, b2) == b : Nat}}

def pick_min(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{+x} U32{+y}:
      {==}

def common_go(c: Bool, +a: Nat, +b: Nat, ha: {N.fits(32n, 1n+a) == True{} : Bool}, hb: {N.fits(32n, 1n+b) == True{} : Bool}, +e: {Nat.is_lt(1n+a, 1n+b) == c : Bool}) -> Common<1n+a, 1n+b, Bool.pick(U32, c, U.U(1n+a), U.U(1n+b))>:
  match c:
    case True{}:
      Common{a, 0n, Nat.sub(b, a), {==}, Kt.add.zero(1n+a), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(a, Nat.sub(b, a)), b, Kt.le.sub(a, b, Kt.lt.weak(a, b, e)))}
    case False{}:
      Common{b, Nat.sub(a, b), 0n, {==}, Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, Nat.sub(a, b)), a, Kt.le.sub(b, a, Kt.lt.not(a, b, e))), Kt.add.zero(1n+b)}

def common(+a: Nat, +b: Nat, +ha: {N.fits(32n, 1n+a) == True{} : Bool}, +hb: {N.fits(32n, 1n+b) == True{} : Bool}) -> Common<1n+a, 1n+b, U32.min(U.U(1n+a), U.U(1n+b))>:
  %Equal.sym(U32, U32.min(U.U(1n+a), U.U(1n+b)), Bool.pick(U32, U32.is_lt(U.U(1n+a), U.U(1n+b)), U.U(1n+a), U.U(1n+b)), pick_min(U.U(1n+a), U.U(1n+b))) : Common<1n+a, 1n+b, _>
  common_go(U32.is_lt(U.U(1n+a), U.U(1n+b)), a, b, ha, hb, (%Kt.lt.cmp(1n+a, 1n+b) : {_ == U32.is_lt(U.U(1n+a), U.U(1n+b)) : Bool}; Equal.cong(Cmp, Bool, x => Cmp.is_lt(x), Nat.cmp(1n+a, 1n+b), U32.cmp(U.U(1n+a), U.U(1n+b)), Equal.sym(Cmp, U32.cmp(U.U(1n+a), U.U(1n+b)), Nat.cmp(1n+a, 1n+b), U.cmp(1n+a, 1n+b, ha, hb)))))
