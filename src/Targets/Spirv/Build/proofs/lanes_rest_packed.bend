# The word of the pieces has its three parts
# ==========================================
#
# For ./lanes_rest_idle.bend. LEMMA parts: N.Pieces.word of p below 2^16 and of k and c below 2^8 is that of p2, k2 and c2 only when they are the same.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/pack.bend as Pk
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/group.bend as G
import ./lanes_now.bend as N

# Few bytes
# ---------

def Two(+p: U32) -> Data:
  Hp.Ex(Word(8n), a => Hp.Ex(Word(8n), b => {p == Pk.Of(a, b, Pk.Z(), Pk.Z()) : U32}))

def One(+p: U32) -> Data:
  Hp.Ex(Word(8n), a => {p == Pk.Of(a, Pk.Z(), Pk.Z(), Pk.Z()) : U32})

def two.of(x: Word(16n)) -> Two(U32{Sd.Word.pad(16n, 16n, x)}):
  match x:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}}}}}}}}}:
      (WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, (WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}, {==}))

def one.of(x: Word(8n)) -> One(U32{Sd.Word.pad(8n, 24n, x)}):
  match x:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WNil{}}}}}}}}}:
      (WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}}, {==})

def U(+w: Word(32n)) -> U32:
  U32{w}

def two(+x: U32, h: {Nm.fits(16n, U32.to_nat(x)) == True{} : Bool}) -> Two(x):
  %Equal.sym(U32, x, U(Nm.from(32n, U32.to_nat(x))), Dv.U32.nat(x)) : Two(_)
  %Nm.pad(U32.to_nat(x), 16n, 16n, h) : Two(U(_))
  two.of(Nm.from(16n, U32.to_nat(x)))

def one(+x: U32, h: {Nm.fits(8n, U32.to_nat(x)) == True{} : Bool}) -> One(x):
  %Equal.sym(U32, x, U(Nm.from(32n, U32.to_nat(x))), Dv.U32.nat(x)) : One(_)
  %Nm.pad(U32.to_nat(x), 8n, 24n, h) : One(U(_))
  one.of(Nm.from(8n, U32.to_nat(x)))

# the bounds
def most16() -> {Nm.to(16n, Wd.ones(16n)) == U32.to_nat(65535) : Nat}:
  Equal.sym(Nat, Nm.to(32n, Sd.Word.pad(16n, 16n, Wd.ones(16n))), Nm.to(16n, Wd.ones(16n)), Nm.to.pad(16n, 16n, Wd.ones(16n)))

def fits16(+n: Nat, +h: Gc.Le(n, U32.to_nat(65535))) -> {Nm.fits(16n, n) == True{} : Bool}:
  Nm.fits.le(16n, n, U32.to_nat(65535), h, (%most16() : {Nm.fits(16n, _) == True{} : Bool}; Db.fits.to(16n, Wd.ones(16n))))

def fits8(+n: Nat, +h: Gc.Le(n, 63n)) -> {Nm.fits(8n, n) == True{} : Bool}:
  Nm.fits.le(8n, n, 63n, h, {==})

# The word
# --------

def Word.three(+p: U32, +k: U32, +c: U32) -> U32:
  U32.or(p, U32.or(U32.shln(k, 16n), U32.shln(c, 24n)))

def zero.or(+a: Word(8n)) -> {Word.or(8n, Pk.Z(), a) == a : Word(8n)}:
  match a:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WNil{}}}}}}}}}:
      {==}

def three(+a: Word(8n), +b: Word(8n), +k: Word(8n), +c: Word(8n)) -> {Word.three(Pk.Of(a, b, Pk.Z(), Pk.Z()), Pk.Of(k, Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(c, Pk.Z(), Pk.Z(), Pk.Z())) == Pk.Of(a, b, k, c) : U32}:
  +z = Pk.Z()
  %Equal.sym(U32, U32.shln(Pk.Of(k, z, z, z), 16n), Pk.Of(z, z, k, z), Pk.up16(k, z, z, z)) : {U32.or(Pk.Of(a, b, z, z), U32.or(_, U32.shln(Pk.Of(c, z, z, z), 24n))) == Pk.Of(a, b, k, c) : U32}
  %Equal.sym(U32, U32.shln(Pk.Of(c, z, z, z), 24n), Pk.Of(z, z, z, c), Pk.up24(c, z, z, z)) : {U32.or(Pk.Of(a, b, z, z), U32.or(Pk.Of(z, z, k, z), _)) == Pk.Of(a, b, k, c) : U32}
  %Equal.sym(U32, U32.or(Pk.Of(z, z, k, z), Pk.Of(z, z, z, c)), Pk.Of(Word.or(8n, z, z), Word.or(8n, z, z), Word.or(8n, k, z), Word.or(8n, z, c)), Pk.or.of(z, z, k, z, z, z, z, c)) : {U32.or(Pk.Of(a, b, z, z), _) == Pk.Of(a, b, k, c) : U32}
  %Equal.sym(U32, U32.or(Pk.Of(a, b, z, z), Pk.Of(Word.or(8n, z, z), Word.or(8n, z, z), Word.or(8n, k, z), Word.or(8n, z, c))), Pk.Of(Word.or(8n, a, Word.or(8n, z, z)), Word.or(8n, b, Word.or(8n, z, z)), Word.or(8n, z, Word.or(8n, k, z)), Word.or(8n, z, Word.or(8n, z, c))), Pk.or.of(a, b, z, z, Word.or(8n, z, z), Word.or(8n, z, z), Word.or(8n, k, z), Word.or(8n, z, c))) : {_ == Pk.Of(a, b, k, c) : U32}
  Pk.of.eq(Word.or(8n, a, Word.or(8n, z, z)), Word.or(8n, b, Word.or(8n, z, z)), Word.or(8n, z, Word.or(8n, k, z)), Word.or(8n, z, Word.or(8n, z, c)), a, b, k, c, Wd.or.zero(8n, a), Wd.or.zero(8n, b),
    Equal.trans(Word(8n), Word.or(8n, z, Word.or(8n, k, z)), Word.or(8n, k, z), k, zero.or(Word.or(8n, k, z)), Wd.or.zero(8n, k)), Equal.trans(Word(8n), Word.or(8n, z, Word.or(8n, z, c)), Word.or(8n, z, c), c, zero.or(Word.or(8n, z, c)), zero.or(c)))

def Same(+p: U32, +k: U32, +c: U32, +p2: U32, +k2: U32, +c2: U32) -> Data:
  Gc.And({p == p2 : U32}, Gc.And({k == k2 : U32}, {c == c2 : U32}))

def bytes(+a: Word(8n), +b: Word(8n), +k: Word(8n), +c: Word(8n), +a2: Word(8n), +b2: Word(8n), +k2: Word(8n), +c2: Word(8n), +h: {Pk.Of(a, b, k, c) == Pk.Of(a2, b2, k2, c2) : U32}) ->
  Same(Pk.Of(a, b, Pk.Z(), Pk.Z()), Pk.Of(k, Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(c, Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(a2, b2, Pk.Z(), Pk.Z()), Pk.Of(k2, Pk.Z(), Pk.Z(), Pk.Z()), Pk.Of(c2, Pk.Z(), Pk.Z(), Pk.Z())):
  +x = Pk.Of(a, b, k, c)
  +y = Pk.Of(a2, b2, k2, c2)
  +ea = K.trans3(Word(8n), a, Sd.Byte.from_u32(x), Sd.Byte.from_u32(y), a2, Equal.sym(Word(8n), Sd.Byte.from_u32(x), a, Pk.byte.of(a, b, k, c)), Equal.cong(U32, Word(8n), u => Sd.Byte.from_u32(u), x, y, h), Pk.byte.of(a2, b2, k2, c2))
  +eb = K.trans3(Word(8n), b, Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(y, 8n)), b2, Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(x, 8n)), b, Pk.byte8.of(a, b, k, c)), Equal.cong(U32, Word(8n), u => Sd.Byte.from_u32(U32.shrn(u, 8n)), x, y, h), Pk.byte8.of(a2, b2, k2, c2))
  +ek = K.trans3(Word(8n), k, Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(y, 16n)), k2, Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(x, 16n)), k, Pk.byte16.of(a, b, k, c)), Equal.cong(U32, Word(8n), u => Sd.Byte.from_u32(U32.shrn(u, 16n)), x, y, h), Pk.byte16.of(a2, b2, k2, c2))
  +ec = K.trans3(Word(8n), c, Sd.Byte.from_u32(U32.shrn(x, 24n)), Sd.Byte.from_u32(U32.shrn(y, 24n)), c2, Equal.sym(Word(8n), Sd.Byte.from_u32(U32.shrn(x, 24n)), c, Pk.byte24.of(a, b, k, c)), Equal.cong(U32, Word(8n), u => Sd.Byte.from_u32(U32.shrn(u, 24n)), x, y, h), Pk.byte24.of(a2, b2, k2, c2))
  +z = Pk.Z()
  (Pk.of.eq(a, b, z, z, a2, b2, z, z, ea, eb, {==}, {==}), (Pk.of.eq(k, z, z, z, k2, z, z, z, ek, {==}, {==}, {==}), Pk.of.eq(c, z, z, z, c2, z, z, z, ec, {==}, {==}, {==})))

def parts.of(+p: U32, +k: U32, +c: U32, +p2: U32, +k2: U32, +c2: U32, hp: Two(p), hk: One(k), hc: One(c), hp2: Two(p2), hk2: One(k2), hc2: One(c2), +h: {Word.three(p, k, c) == Word.three(p2, k2, c2) : U32}) -> Same(p, k, c, p2, k2, c2):
  match hp hk hc hp2 hk2 hc2:
    case Tuple{+a, Tuple{+b, +e1}} Tuple{+q, +e2} Tuple{+r, +e3} Tuple{+a2, Tuple{+b2, +e4}} Tuple{+q2, +e5} Tuple{+r2, +e6}:
      +z = Pk.Z()
      %Equal.sym(U32, p, Pk.Of(a, b, z, z), e1) : Same(_, k, c, p2, k2, c2)
      %Equal.sym(U32, k, Pk.Of(q, z, z, z), e2) : Same(Pk.Of(a, b, z, z), _, c, p2, k2, c2)
      %Equal.sym(U32, c, Pk.Of(r, z, z, z), e3) : Same(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), _, p2, k2, c2)
      %Equal.sym(U32, p2, Pk.Of(a2, b2, z, z), e4) : Same(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), Pk.Of(r, z, z, z), _, k2, c2)
      %Equal.sym(U32, k2, Pk.Of(q2, z, z, z), e5) : Same(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), Pk.Of(r, z, z, z), Pk.Of(a2, b2, z, z), _, c2)
      %Equal.sym(U32, c2, Pk.Of(r2, z, z, z), e6) : Same(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), Pk.Of(r, z, z, z), Pk.Of(a2, b2, z, z), Pk.Of(q2, z, z, z), _)
      bytes(a, b, q, r, a2, b2, q2, r2, K.trans3(U32, Pk.Of(a, b, q, r), Word.three(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), Pk.Of(r, z, z, z)), Word.three(Pk.Of(a2, b2, z, z), Pk.Of(q2, z, z, z), Pk.Of(r2, z, z, z)), Pk.Of(a2, b2, q2, r2),
        Equal.sym(U32, Word.three(Pk.Of(a, b, z, z), Pk.Of(q, z, z, z), Pk.Of(r, z, z, z)), Pk.Of(a, b, q, r), three(a, b, q, r)),
        (%e1 : {Word.three(_, Pk.Of(q, z, z, z), Pk.Of(r, z, z, z)) == Word.three(Pk.Of(a2, b2, z, z), Pk.Of(q2, z, z, z), Pk.Of(r2, z, z, z)) : U32}; %e2 : {Word.three(p, _, Pk.Of(r, z, z, z)) == Word.three(Pk.Of(a2, b2, z, z), Pk.Of(q2, z, z, z), Pk.Of(r2, z, z, z)) : U32};
          %e3 : {Word.three(p, k, _) == Word.three(Pk.Of(a2, b2, z, z), Pk.Of(q2, z, z, z), Pk.Of(r2, z, z, z)) : U32}; %e4 : {Word.three(p, k, c) == Word.three(_, Pk.Of(q2, z, z, z), Pk.Of(r2, z, z, z)) : U32}; %e5 : {Word.three(p, k, c) == Word.three(p2, _, Pk.Of(r2, z, z, z)) : U32};
            %e6 : {Word.three(p, k, c) == Word.three(p2, k2, _) : U32}; h), three(a2, b2, q2, r2)))

def Small(+p: U32, +k: U32, +c: U32) -> Data:
  Gc.And(Gc.Le(U32.to_nat(p), U32.to_nat(65535)), Gc.And(Gc.Le(U32.to_nat(k), 63n), Gc.Le(U32.to_nat(c), 63n)))

# LEMMA
def parts(+p: U32, +k: U32, +c: U32, +p2: U32, +k2: U32, +c2: U32, a: Small(p, k, c), b: Small(p2, k2, c2), h: {N.Pieces.word(G.Mode.many(), p, k, c) == N.Pieces.word(G.Mode.many(), p2, k2, c2) : U32}) -> Same(p, k, c, p2, k2, c2):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      parts.of(p, k, c, p2, k2, c2, two(p, fits16(U32.to_nat(p), a1)), one(k, fits8(U32.to_nat(k), a2)), one(c, fits8(U32.to_nat(c), a3)), two(p2, fits16(U32.to_nat(p2), b1)), one(k2, fits8(U32.to_nat(k2), b2)), one(c2, fits8(U32.to_nat(c2), b3)), h)
