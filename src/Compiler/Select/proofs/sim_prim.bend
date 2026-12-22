# selection: the operations of numbers
# ====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/limits.bend as L
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_run.bend as Sr
import ./sim_val.bend as Sv
import ./sim_num.bend as Su
import ./sim_good.bend as Sg
import ./sim_env.bend as Se
import ./sim_pt.bend as Sp
import ./sim_end.bend as Sn
import ./sim_test.bend as St
import ./sim_two.bend as Sw
import ./sim_atoms.bend as Sa
import ./sim_op.bend as So

# Numbers that a word holds
# -------------------------

def Number.good(z: Nt.Number) -> Bool:
  match z:
    case Nt.Number.nat{n}:
      Nt.Nat.fits(n)
    case Nt.Number.u32{_}:
      True{}
    case Nt.Number.word{n, _}:
      Nat.is_le(n, 32n)

def sub.none(a: Nat) -> Ss.T(Nat.is_le(Nat.sub(a, 0n), a)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.refl(1n+p)

def sub.le(a: Nat, b: Nat) -> Ss.T(Nat.is_le(Nat.sub(a, b), a)):
  match a b:
    case +a0 0n:
      sub.none(a0)
    case 0n 1n+_:
      {==}
    case 1n+(+p) 1n+(+r):
      K.le.succ(Nat.sub(p, r), p, sub.le(p, r))

# the number of a Word of n <= 32 bits
def fits.word(+n: Nat, +w: Word(n), +h: Ss.T(Nat.is_le(n, 32n))) -> Ss.T(Nt.Nat.fits(Word.to_nat(n, w))):
  L.fits.back(Word.to_nat(n, w), (%K.le.sub(n, 32n, h) : Ss.T(N.fits(_, Word.to_nat(n, w))); N.fits.more(n, Nat.sub(32n, n), Word.to_nat(n, w), A.fits.to(n, w))))

def fits.u32(u: U32) -> Ss.T(Nt.Nat.fits(U32.to_nat(u))):
  L.fits.u32(u)

def if.good(b: Bool, +y: Nt.Number, +z: Nt.Number, h: Ss.T(Number.good(y)), e: {Nt.Number.if(b, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match b:
    case True{}:
      %K.some.inj(Nt.Number, y, z, e) : Ss.T(Number.good(_))
      h
    case False{}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)

# an operation that does not grow gives such a number for such a number
def prim.good(p: Nt.Prim, x: Nt.Number, y: Nt.Number, +z: Nt.Number, small: {Sl.Prim.grows(p) == False{} : Bool}, +good: Ss.T(Number.good(x)), e: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Ss.T(Number.good(z)):
  match p x y:
    case Nt.Prim.nat_add{} _ _:
      K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_sub{} Nt.Number.nat{+a1} Nt.Number.nat{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.nat{Nat.sub(a1, a2)}, z, e) : Ss.T(Number.good(_))
      L.fits.le(Nat.sub(a1, a2), a1, sub.le(a1, a2), good)
    case Nt.Prim.nat_sub{} Nt.Number.nat{+a1} Nt.Number.u32{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_sub{} Nt.Number.nat{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_sub{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_sub{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_mul{} _ _:
      K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_double{} _ _:
      K.ft(Ss.T(Number.good(z)), small)
    case Nt.Prim.nat_pred{} Nt.Number.nat{0n} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_pred{} Nt.Number.nat{1n+(+a1)} _:
      %K.some.inj(Nt.Number, Nt.Number.nat{a1}, z, e) : Ss.T(Number.good(_))
      L.fits.le(a1, 1n+a1, Sg.le.one(a1), good)
    case Nt.Prim.nat_pred{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.nat_pred{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_add{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_add{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_add{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.add(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_add{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_add{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_sub{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_sub{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_sub{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.sub(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_sub{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_sub{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_mul{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_mul{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_mul{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.mul(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_mul{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_mul{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_and{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_and{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_and{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.and(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_and{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_and{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_or{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_or{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_or{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.or(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_or{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_or{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_xor{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_xor{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_xor{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.xor(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_xor{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_xor{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_not{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_not{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.not(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_not{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_inc{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_inc{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.inc(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_inc{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shl{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shl{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.shl(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_shl{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shr{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shr{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.shr(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_shr{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shln{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shln{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.shln(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_shln{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shln{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shln{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shrn{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shrn{} Nt.Number.u32{+a1} Nt.Number.nat{+a2}:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.shrn(a1, a2)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_shrn{} Nt.Number.u32{+a1} Nt.Number.u32{+a2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shrn{} Nt.Number.u32{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_shrn{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_to_nat{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_to_nat{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.nat{U32.to_nat(a1)}, z, e) : Ss.T(Number.good(_))
      fits.u32(a1)
    case Nt.Prim.u32_to_nat{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_from_nat{} Nt.Number.nat{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{U32.from_nat(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_from_nat{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_from_nat{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_byte{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_byte{} Nt.Number.u32{+a1} _:
      %K.some.inj(Nt.Number, Nt.Number.word{8n, Sd.Byte.from_u32(a1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_byte{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{0n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{1n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{2n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{3n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{4n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{5n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{6n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{7n, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.byte_u32{} Nt.Number.word{8n, +w1} _:
      %K.some.inj(Nt.Number, Nt.Number.u32{Sd.Byte.to_u32(w1)}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.byte_u32{} Nt.Number.word{9n+(+n1), +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_nat{+m1} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_nat{+m1} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_nat{+m1} Nt.Number.word{+n1, +w1} _:
      if.good(Nat.is_eq(m1, n1), Nt.Number.nat{Word.to_nat(n1, w1)}, z, fits.word(n1, w1, good), e)
    case Nt.Prim.u32_word{} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.u32_word{} Nt.Number.u32{U32{+w1}} _:
      %K.some.inj(Nt.Number, Nt.Number.word{32n, w1}, z, e) : Ss.T(Number.good(_))
      {==}
    case Nt.Prim.u32_word{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_tail{+m1} Nt.Number.nat{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_tail{+m1} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_tail{+m1} Nt.Number.word{0n, _} _:
      K.none.some(Nt.Number, Ss.T(Number.good(z)), z, e)
    case Nt.Prim.word_tail{+m1} Nt.Number.word{1n+(+n1), WCon{_, +w1}} _:
      if.good(Nat.is_eq(m1, n1), Nt.Number.word{n1, w1}, z, Sg.le.pred(n1, 32n, good), e)

# one that grows gives a Nat
def prim.nat(p: Nt.Prim, x: Nt.Number, y: Nt.Number, +z: Nt.Number, large: Ss.T(Sl.Prim.grows(p)), e: {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}) -> Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}):
  match p x y:
    case Nt.Prim.nat_add{} Nt.Number.nat{+a1} Nt.Number.nat{+a2}:
      (Nat.add(a1, a2), Equal.sym(Nt.Number, Nt.Number.nat{Nat.add(a1, a2)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.add(a1, a2)}, z, e)))
    case Nt.Prim.nat_add{} Nt.Number.nat{+a1} Nt.Number.u32{+a2}:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_add{} Nt.Number.nat{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_add{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_add{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_sub{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.nat_mul{} Nt.Number.nat{+a1} Nt.Number.nat{+a2}:
      (Nat.mul(a1, a2), Equal.sym(Nt.Number, Nt.Number.nat{Nat.mul(a1, a2)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.mul(a1, a2)}, z, e)))
    case Nt.Prim.nat_mul{} Nt.Number.nat{+a1} Nt.Number.u32{+a2}:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_mul{} Nt.Number.nat{+a1} Nt.Number.word{+n2, +w2}:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_mul{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_mul{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_double{} Nt.Number.nat{+a1} _:
      (Nat.double(a1), Equal.sym(Nt.Number, Nt.Number.nat{Nat.double(a1)}, z, K.some.inj(Nt.Number, Nt.Number.nat{Nat.double(a1)}, z, e)))
    case Nt.Prim.nat_double{} Nt.Number.u32{+a1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_double{} Nt.Number.word{+n1, +w1} _:
      K.none.some(Nt.Number, Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), z, e)
    case Nt.Prim.nat_pred{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_add{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_sub{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_mul{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_and{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_or{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_xor{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_not{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_inc{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_shl{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_shr{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_shln{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_shrn{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_to_nat{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_from_nat{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_byte{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.byte_u32{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.word_nat{_} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.u32_word{} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
    case Nt.Prim.word_tail{_} _ _:
      K.ff(Hp.Ex(Nat, i => {z == Nt.Number.nat{i} : Nt.Number}), large)
