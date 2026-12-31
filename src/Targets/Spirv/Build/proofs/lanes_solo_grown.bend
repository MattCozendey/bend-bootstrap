# What the host gives when it is asked for n pages: as many as there were, or at least those n more
# =================================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../shared/proofs/word.bend as Wp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/impl.bend as Sv
import ../../Link/proofs/boot.bend as Bt

def Enough(+old: U32, +n: U32, +q: U32) -> Data:
  Gc.Alt({old == q : U32}, Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(n)), U32.to_nat(q)))

def le.of(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> Gc.Le(U32.to_nat(b), U32.to_nat(a)):
  K.lt.not(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), False{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Na.lt.to(a, b)), h))

# old + n is at most as many as there may be
def total(+old: U32, +n: U32, +most: U32, +ho: {U32.is_le(old, most) == True{} : Bool}, +hn: {U32.is_lt(U32.sub(most, old), n) == False{} : Bool}) -> Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(n)), U32.to_nat(most)):
  +le = {(%Wp.u32.sub.to_nat(most, old, ho) : Gc.Le(U32.to_nat(n), _); le.of(U32.sub(most, old), n, hn)) : Gc.Le(U32.to_nat(n), Nat.sub(U32.to_nat(most), U32.to_nat(old)))}
  (%K.le.sub(U32.to_nat(old), U32.to_nat(most), Q.le.nat(old, most, ho)) : Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(n)), _); Bi.le.add2(U32.to_nat(old), U32.to_nat(n), U32.to_nat(old), Nat.sub(U32.to_nat(most), U32.to_nat(old)), K.le.refl(U32.to_nat(old)), le))

def given(+k: Nat, +old: U32, +n: U32, +most: U32, +ho: {U32.is_le(old, most) == True{} : Bool}, +hn: {U32.is_lt(U32.sub(most, old), n) == False{} : Bool}) -> Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(n)), U32.to_nat(Sv.Spirv.grown(Some{k}, old, n, most))):
  +t = {total(old, n, most, ho, hn) : Gc.Le(Nat.add(U32.to_nat(old), U32.to_nat(n)), U32.to_nat(most))}
  (%Bt.u32.add.to(old, n, Nm.fits.le(Nu.n32(), Nat.add(U32.to_nat(old), U32.to_nat(n)), U32.to_nat(most), t, Na.to.fits(most))) : Gc.Le(_, U32.to_nat(Sv.Spirv.grown(Some{k}, old, n, most)));
    le.of(Sv.Spirv.grown(Some{k}, old, n, most), U32.add(old, n), Bt.grown.ok(k, old, n, most, ho, t)))

def Pick(+a: Bool, +b: Bool, +old: U32, +x: U32) -> U32:
  Bool.pick(U32, a, Bool.pick(U32, b, old, x), old)

def some.if(a: Bool, b: Bool, +k: Nat, +old: U32, +n: U32, +most: U32, +x: U32, +e: {Sv.Spirv.grown(Some{k}, old, n, most) == Pick(U32.is_le(old, most), U32.is_lt(U32.sub(most, old), n), old, x) : U32}, +ea: {U32.is_le(old, most) == a : Bool}, +eb: {U32.is_lt(U32.sub(most, old), n) == b : Bool}) -> Enough(old, n, Sv.Spirv.grown(Some{k}, old, n, most)):
  match a b:
    case True{} False{}:
      Inr{given(k, old, n, most, ea, eb)}
    case False{} _:
      Inl{Equal.sym(U32, Sv.Spirv.grown(Some{k}, old, n, most), old, (%ea : {Sv.Spirv.grown(Some{k}, old, n, most) == Pick(_, U32.is_lt(U32.sub(most, old), n), old, x) : U32}; e))}
    case True{} True{}:
      Inl{Equal.sym(U32, Sv.Spirv.grown(Some{k}, old, n, most), old, (%eb : {Sv.Spirv.grown(Some{k}, old, n, most) == Pick(True{}, _, old, x) : U32}; %ea : {Sv.Spirv.grown(Some{k}, old, n, most) == Pick(_, U32.is_lt(U32.sub(most, old), n), old, x) : U32}; e))}

# LEMMA
def grown(x: Maybe<&2, Nat>, +old: U32, +n: U32, +most: U32) -> Enough(old, n, Sv.Spirv.grown(x, old, n, most)):
  match x:
    case None{}:
      Inl{{==}}
    case Some{+k}:
      some.if(U32.is_le(old, most), U32.is_lt(U32.sub(most, old), n), k, old, n, most, U32.add(old, U32.add(n, U32.from_nat(Sv.Spirv.least(k, U32.to_nat(U32.sub(U32.sub(most, old), n)))))), {==}, {==}, {==})
