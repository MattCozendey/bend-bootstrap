# Target-agnostic proofs for Targets/shared/word.bend
# ====================================================
#
# Bit-splitting of Wo.High(kind, flags), kind-range disjointness, Flags7 bit algebra,
# Wo.Kind.word(m) bounds, Nt.Special.of specification, and HiShape extractors.

import Base
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/order.bend as Or
import ../../../Shared/proofs/order.bend as Ord
import ../../../Shared/proofs/u32_group.bend as Gr
import ../../../Program/impl.bend as Pg
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/proof.bend as Nmp
import ../../../Compiler/Native/impl.bend as Nt
import ../word.bend as Wo
import ../../../Shared/proofs/nums.bend as Nu

def Right7(x: U32) -> U32:
  U32{Sd.Word.shr_by(Nu.n32(), 7n, H.bits(x))}

def u32.cmp.to(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+wa} U32{+wb}:
      Q.cmp.to(Nu.n32(), wa, wb)

def Cat7(wf: Word(7n), wk: Word(Nu.n25())) -> Word(Nu.n32()):
  W.cat(7n, Nu.n25(), wf, wk)

def Pad7(wf: Word(7n)) -> Word(Nu.n32()):
  W.cat(7n, Nu.n25(), wf, Word.zero(Nu.n25()))

def Pad25(wk: Word(Nu.n25())) -> Word(Nu.n32()):
  W.cat(Nu.n25(), 7n, wk, Word.zero(7n))

def Pad24(wk: Word(Nu.n24())) -> Word(Nu.n32()):
  W.cat(Nu.n24(), 8n, wk, Word.zero(8n))

def Pad4(w: Word(4n)) -> Word(Nu.n32()):
  W.cat(4n, Nu.n28(), w, Word.zero(Nu.n28()))

def from.pad(+n: Nat, +m: Nat, +k: Nat, +h: {N.fits(n, k) == True{} : Bool}) ->
  {N.from(Nat.add(n, m), k) == W.cat(n, m, N.from(n, k), Word.zero(m)) : Word(Nat.add(n, m))}:
  %N.pad(k, n, m, h) : {_ == W.cat(n, m, N.from(n, k), Word.zero(m)) : Word(Nat.add(n, m))}
  W.pad.cat(n, m, N.from(n, k))

def pad.fits(+n: Nat, +m: Nat, +w: Word(n)) -> {N.fits(n, N.to(Nat.add(n, m), W.cat(n, m, w, Word.zero(m)))) == True{} : Bool}:
  %W.pad.cat(n, m, w) : {N.fits(n, N.to(Nat.add(n, m), _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nat.add(n, m), Sd.Word.pad(n, m, w)), N.to(n, w), N.to.pad(n, m, w)) : {N.fits(n, _) == True{} : Bool}
  Do.fits.to(n, w)

def word.and.pad(+n: Nat, +m: Nat, +a: Word(n), +b: Word(n)) ->
  {Word.and(Nat.add(n, m), W.cat(n, m, a, Word.zero(m)), W.cat(n, m, b, Word.zero(m))) == W.cat(n, m, Word.and(n, a, b), Word.zero(m)) : Word(Nat.add(n, m))}:
  %Equal.sym(Word(Nat.add(n, m)), Word.and(Nat.add(n, m), W.cat(n, m, a, Word.zero(m)), W.cat(n, m, b, Word.zero(m))),
    W.cat(n, m, Word.and(n, a, b), Word.and(m, Word.zero(m), Word.zero(m))), W.and.cat(n, m, a, b, Word.zero(m), Word.zero(m))) :
    {_ == W.cat(n, m, Word.and(n, a, b), Word.zero(m)) : Word(Nat.add(n, m))}
  %Equal.sym(Word(m), Word.and(m, Word.zero(m), Word.zero(m)), Word.zero(m), W.and.zero(m, Word.zero(m))) :
    {W.cat(n, m, Word.and(n, a, b), _) == W.cat(n, m, Word.and(n, a, b), Word.zero(m)) : Word(Nat.add(n, m))}
  {==}

def shl7.pad25(wk: Word(Nu.n25())) -> {U32.shln(U32{Pad25(wk)}, 7n) == U32{Cat7(Word.zero(7n), wk)} : U32}:
  match wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr7.cat7(wf: Word(7n), wk: Word(Nu.n25())) -> {Right7(U32{Cat7(wf, wk)}) == U32{Pad25(wk)} : U32}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.cat7(+wk: Word(Nu.n25()), +wf: Word(7n)) -> {Wo.High(U32{Pad25(wk)}, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}:
  %Equal.sym(U32, U32.shln(U32{Pad25(wk)}, 7n), U32{Cat7(Word.zero(7n), wk)}, shl7.pad25(wk)) : {U32.or(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Cat7(Word.zero(7n), wk), Cat7(wf, Word.zero(Nu.n25()))),
    Cat7(Word.or(7n, Word.zero(7n), wf), Word.or(Nu.n25(), wk, Word.zero(Nu.n25()))), W.or.cat(7n, Nu.n25(), Word.zero(7n), wf, wk, Word.zero(Nu.n25()))) : {U32{_} == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), wf), wf, W.zero.or(7n, wf)) : {U32{Cat7(_, Word.or(Nu.n25(), wk, Word.zero(Nu.n25())))} == U32{Cat7(wf, wk)} : U32}
  %Equal.sym(Word(Nu.n25()), Word.or(Nu.n25(), wk, Word.zero(Nu.n25())), wk, W.or.zero(Nu.n25(), wk)) : {U32{Cat7(wf, _)} == U32{Cat7(wf, wk)} : U32}
  {==}

def u32.pad7(+x: U32, +h: {N.fits(7n, U32.to_nat(x)) == True{} : Bool}) -> {x == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}:
  %Equal.sym(U32, x, U32{N.from(Nu.n32(), U32.to_nat(x))}, Dv.U32.nat(x)) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, N.from(Nu.n32(), U32.to_nat(x)), Pad7(N.from(7n, U32.to_nat(x))), from.pad(7n, Nu.n25(), U32.to_nat(x), h))

def u32.pad25(+x: U32, +h: {N.fits(Nu.n25(), U32.to_nat(x)) == True{} : Bool}) -> {x == U32{Pad25(N.from(Nu.n25(), U32.to_nat(x)))} : U32}:
  %Equal.sym(U32, x, U32{N.from(Nu.n32(), U32.to_nat(x))}, Dv.U32.nat(x)) : {_ == U32{Pad25(N.from(Nu.n25(), U32.to_nat(x)))} : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, N.from(Nu.n32(), U32.to_nat(x)), Pad25(N.from(Nu.n25(), U32.to_nat(x))), from.pad(Nu.n25(), 7n, U32.to_nat(x), h))

def u32.pad4(+m: Nat, +hm: {N.fits(4n, m) == True{} : Bool}) -> {U32.from_nat(m) == U32{Pad4(N.from(4n, m))} : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(Nu.n32(), m)}, N.u32.from(m)) : {_ == U32{Pad4(N.from(4n, m))} : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, N.from(Nu.n32(), m), Pad4(N.from(4n, m)), from.pad(4n, Nu.n28(), m, hm))

def high.eq.cat(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {Wo.High(k, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))} : U32}:
  %Equal.sym(U32, k, U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, u32.pad25(k, hk)) : {Wo.High(_, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))} : U32}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {Wo.High(U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, _) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))} : U32}
  high.cat7(N.from(Nu.n25(), U32.to_nat(k)), N.from(7n, U32.to_nat(f)))

def high.kind(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {Right7(Wo.High(k, f)) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {Right7(_) == k : U32}
  %Equal.sym(U32, Right7(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}), U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, shr7.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))) : {_ == k : U32}
  Equal.sym(U32, k, U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, u32.pad25(k, hk))

def and.cat7.eq(+wf1: Word(7n), +wk1: Word(Nu.n25()), +wf2: Word(7n), +wk2: Word(Nu.n25())) ->
  {U32.and(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == U32{Cat7(Word.and(7n, wf1, wf2), Word.and(Nu.n25(), wk1, wk2))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.and(Nu.n32(), Cat7(wf1, wk1), Cat7(wf2, wk2)), Cat7(Word.and(7n, wf1, wf2), Word.and(Nu.n25(), wk1, wk2)), W.and.cat(7n, Nu.n25(), wf1, wf2, wk1, wk2))

def and.pad7(+wf1: Word(7n), +wf2: Word(7n)) -> {U32.and(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == U32{Pad7(Word.and(7n, wf1, wf2))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.and(Nu.n32(), Pad7(wf1), Pad7(wf2)), Pad7(Word.and(7n, wf1, wf2)), word.and.pad(7n, Nu.n25(), wf1, wf2))

def and.pad25(+wk1: Word(Nu.n25()), +wk2: Word(Nu.n25())) -> {U32.and(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == U32{Pad25(Word.and(Nu.n25(), wk1, wk2))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.and(Nu.n32(), Pad25(wk1), Pad25(wk2)), Pad25(Word.and(Nu.n25(), wk1, wk2)), word.and.pad(Nu.n25(), 7n, wk1, wk2))

def high.and.flags(+k: U32, +f: U32, +m: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), m) == U32.and(f, m) : U32}:
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, m) == U32.and(f, m) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, m) == U32.and(_, m) : U32}
  %Equal.sym(U32, m, U32{Pad7(wm)}, u32.pad7(m, hm)) : {U32.and(U32{Cat7(wf, wk)}, _) == U32.and(U32{Pad7(wf)}, _) : U32}
  %Equal.sym(U32, U32.and(U32{Cat7(wf, wk)}, U32{Pad7(wm)}), U32{Cat7(Word.and(7n, wf, wm), Word.and(Nu.n25(), wk, Word.zero(Nu.n25())))}, and.cat7.eq(wf, wk, wm, Word.zero(Nu.n25()))) : {_ == U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(Word.and(7n, wf, wm))}, and.pad7(wf, wm)) : {U32{Cat7(Word.and(7n, wf, wm), Word.and(Nu.n25(), wk, Word.zero(Nu.n25())))} == _ : U32}
  Equal.cong(Word(Nu.n25()), U32, v => U32{Cat7(Word.and(7n, wf, wm), v)}, Word.and(Nu.n25(), wk, Word.zero(Nu.n25())), Word.zero(Nu.n25()), W.and.zero(Nu.n25(), wk))

def high.and.mask(+k: U32, +f: U32, +mk: U32, +mf: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hmk: {N.fits(Nu.n25(), U32.to_nat(mk)) == True{} : Bool},
  +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wmk = N.from(Nu.n25(), U32.to_nat(mk))
  +wmf = N.from(7n, U32.to_nat(mf))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, Wo.High(mk, mf), U32{Cat7(wmf, wmk)}, high.eq.cat(mk, mf, hmk, hmf)) : {U32.and(U32{Cat7(wf, wk)}, _) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(_, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, mk, U32{Pad25(wmk)}, u32.pad25(mk, hmk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, _), U32.and(f, mf)) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(_, mf)) : U32}
  %Equal.sym(U32, mf, U32{Pad7(wmf)}, u32.pad7(mf, hmf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(U32{Pad7(wf)}, _)) : U32}
  %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32{Pad25(Word.and(Nu.n25(), wk, wmk))}, and.pad25(wk, wmk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(_, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)})) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)}), U32{Pad7(Word.and(7n, wf, wmf))}, and.pad7(wf, wmf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32{Pad25(Word.and(Nu.n25(), wk, wmk))}, _) : U32}
  %Equal.sym(U32, Wo.High(U32{Pad25(Word.and(Nu.n25(), wk, wmk))}, U32{Pad7(Word.and(7n, wf, wmf))}), U32{Cat7(Word.and(7n, wf, wmf), Word.and(Nu.n25(), wk, wmk))}, high.cat7(Word.and(Nu.n25(), wk, wmk), Word.and(7n, wf, wmf))) :
    {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == _ : U32}
  and.cat7.eq(wf, wk, wmf, wmk)

def eq.pad25(+wk1: Word(Nu.n25()), +wk2: Word(Nu.n25())) -> {U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == Cmp.is_eq(Word.cmp(Nu.n25(), wk1, wk2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nu.n32(), Pad25(wk1), Pad25(wk2)), Word.cmp(Nu.n25(), wk1, wk2), W.cmp.cat(Nu.n25(), 7n, wk1, wk2, Word.zero(7n), Word.zero(7n)))

def eq.pad7(+wf1: Word(7n), +wf2: Word(7n)) -> {U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == Cmp.is_eq(Word.cmp(7n, wf1, wf2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nu.n32(), Pad7(wf1), Pad7(wf2)), Word.cmp(7n, wf1, wf2), W.cmp.cat(7n, Nu.n25(), wf1, wf2, Word.zero(Nu.n25()), Word.zero(Nu.n25())))

def high.eq(+k1: U32, +f1: U32, +k2: U32, +f2: U32,
  +hk1: {N.fits(Nu.n25(), U32.to_nat(k1)) == True{} : Bool},
  +hf1: {N.fits(7n, U32.to_nat(f1)) == True{} : Bool},
  +hk2: {N.fits(Nu.n25(), U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(Wo.High(k1, f1), Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}:
  +wk1 = N.from(Nu.n25(), U32.to_nat(k1))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +wk2 = N.from(Nu.n25(), U32.to_nat(k2))
  +wf2 = N.from(7n, U32.to_nat(f2))
  %Equal.sym(U32, Wo.High(k1, f1), U32{Cat7(wf1, wk1)}, high.eq.cat(k1, f1, hk1, hf1)) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, Wo.High(k2, f2), U32{Cat7(wf2, wk2)}, high.eq.cat(k2, f2, hk2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, _) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k1, U32{Pad25(wk1)}, u32.pad25(k1, hk1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(_, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k2, U32{Pad25(wk2)}, u32.pad25(k2, hk2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, _) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, f1, U32{Pad7(wf1)}, u32.pad7(f1, hf1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(_, f2)) : Bool}
  %Equal.sym(U32, f2, U32{Pad7(wf2)}, u32.pad7(f2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(U32{Pad7(wf1)}, _)) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}), Cmp.is_eq(Word.cmp(Nu.n25(), wk1, wk2)), eq.pad25(wk1, wk2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (_ && U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)})) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}), Cmp.is_eq(Word.cmp(7n, wf1, wf2)), eq.pad7(wf1, wf2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (Cmp.is_eq(Word.cmp(Nu.n25(), wk1, wk2)) && _) : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), Cat7(wf1, wk1), Cat7(wf2, wk2)), W.seq(Word.cmp(Nu.n25(), wk1, wk2), Word.cmp(7n, wf1, wf2)), W.cmp.cat(7n, Nu.n25(), wf1, wf2, wk1, wk2)) :
    {Cmp.is_eq(_) == (Cmp.is_eq(Word.cmp(Nu.n25(), wk1, wk2)) && Cmp.is_eq(Word.cmp(7n, wf1, wf2))) : Bool}
  H.seq.eq(Word.cmp(Nu.n25(), wk1, wk2), Word.cmp(7n, wf1, wf2))

def lt.one.fin(b: Bool, c: Cmp, hge: {Cmp.is_ge(c) == True{} : Bool}, h: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}):
  match b c hge h:
    case _ LT{} hge0 _:
      K.ff(K.P2({b == False{} : Bool}, {LT{} == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {GT{} == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), h0)

def lt.one8(w: Word(8n), h: {Cmp.is_lt(Word.cmp(8n, w, WCon{True{}, Word.zero(7n)})) == True{} : Bool}) -> {w == Word.zero(8n) : Word(8n)}:
  match w h:
    case WCon{+b, +t} h0:
      +p = lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), U321.ge.zero(7n, t), h0)
      W.con2.eq(7n, b, False{}, t, Word.zero(7n),
        K.p2.fst({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp}, p),
        W.eq.word(7n, t, Word.zero(7n), K.p2.snd({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp}, p)))

def seq.lt.hi(c: Cmp, d: Cmp, hd: {Cmp.is_ge(d) == True{} : Bool}, h: {Cmp.is_lt(W.seq(c, d)) == True{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c d hd h:
    case LT{} _ _ _:
      {==}
    case GT{} _ _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} LT{} hd0 _:
      K.ff({False{} == True{} : Bool}, hd0)
    case EQ{} EQ{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} GT{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)

def lt24.pad(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {x == U32{Pad24(Sd.Word.low(Nu.n24(), 8n, H.bits(x)))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(Nu.n24(), 8n, w)
      +hi = Sd.Word.high(Nu.n24(), 8n, w)
      +ew = W.cat.eta(Nu.n24(), 8n, w)
      +h1 : {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())))) == True{} : Bool} =
        (%W.cmp.cat(Nu.n24(), 8n, lo, Word.zero(Nu.n24()), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool};
         (%Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}))) == True{} : Bool}; h))
      %ew : {U32{_} == U32{Pad24(lo)} : U32}
      Equal.cong(Word(8n), U32, v => U32{W.cat(Nu.n24(), 8n, lo, v)}, hi, Word.zero(8n),
        lt.one8(hi, seq.lt.hi(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24())), U321.ge.zero(Nu.n24(), lo), h1)))

def lt24.fits25(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(Nu.n25(), U32.to_nat(x)) == True{} : Bool}:
  N.fits.more(Nu.n24(), 1n, U32.to_nat(x),
    (%Equal.sym(U32, x, U32{Pad24(Sd.Word.low(Nu.n24(), 8n, H.bits(x)))}, lt24.pad(x, h)) : {N.fits(Nu.n24(), U32.to_nat(_)) == True{} : Bool};
     pad.fits(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, H.bits(x)))))

def lt24.and.bit24(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {U32.and(x, 16777216) == 0 : U32}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(x))
  %Equal.sym(U32, x, U32{Pad24(lo)}, lt24.pad(x, h)) : {U32.and(_, 16777216) == 0 : U32}
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, lo, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)})),
    W.cat(Nu.n24(), 8n, Word.and(Nu.n24(), lo, Word.zero(Nu.n24())), Word.and(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)})),
    W.and.cat(Nu.n24(), 8n, lo, Word.zero(Nu.n24()), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {U32{_} == 0 : U32}
  %Equal.sym(Word(Nu.n24()), Word.and(Nu.n24(), lo, Word.zero(Nu.n24())), Word.zero(Nu.n24()), W.and.zero(Nu.n24(), lo)) : {U32{W.cat(Nu.n24(), 8n, _, Word.zero(8n))} == 0 : U32}
  {==}

def arr.kind.cat(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) ->
  {U32.or(16777216, c) == U32{W.cat(Nu.n24(), 8n, Sd.Word.low(Nu.n24(), 8n, H.bits(c)), WCon{True{}, Word.zero(7n)})} : U32}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(c))
  %Equal.sym(U32, c, U32{Pad24(lo)}, lt24.pad(c, h)) : {U32.or(16777216, _) == U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})} : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, lo, Word.zero(8n))),
    W.cat(Nu.n24(), 8n, Word.or(Nu.n24(), Word.zero(Nu.n24()), lo), Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))),
    W.or.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), lo, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {U32{_} == U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})} : U32}
  %Equal.sym(Word(Nu.n24()), Word.or(Nu.n24(), Word.zero(Nu.n24()), lo), lo, W.zero.or(Nu.n24(), lo)) : {U32{W.cat(Nu.n24(), 8n, _, WCon{True{}, Word.zero(7n)})} == U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})} : U32}
  {==}

def cat24.to.pad25(lo: Word(Nu.n24())) -> {W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)}) == Pad25(W.cat(Nu.n24(), 1n, lo, WCon{True{}, WNil{}})) : Word(Nu.n32())}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def pad25.fits(+w: Word(Nu.n25())) -> {N.fits(Nu.n25(), U32.to_nat(U32{Pad25(w)})) == True{} : Bool}:
  pad.fits(Nu.n25(), 7n, w)

def pad7.fits(+w: Word(7n)) -> {N.fits(7n, U32.to_nat(U32{Pad7(w)})) == True{} : Bool}:
  pad.fits(7n, Nu.n25(), w)

def pad25.fits.eq(+x: U32, +w: Word(Nu.n25()), e: {x == U32{Pad25(w)} : U32}) -> {N.fits(Nu.n25(), U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad25(w)}, e) : {N.fits(Nu.n25(), U32.to_nat(_)) == True{} : Bool}
  pad25.fits(w)

def fits25.max() -> {N.fits(Nu.n25(), U32.to_nat(33554431)) == True{} : Bool}:
  pad25.fits.eq(33554431, W.ones(Nu.n25()), {==})

def fits25.max_even() -> {N.fits(Nu.n25(), U32.to_nat(33554430)) == True{} : Bool}:
  pad25.fits.eq(33554430, WCon{False{}, W.ones(Nu.n24())}, {==})

def fits25.bit24() -> {N.fits(Nu.n25(), U32.to_nat(16777216)) == True{} : Bool}:
  pad25.fits.eq(16777216, W.cat(Nu.n24(), 1n, Word.zero(Nu.n24()), WCon{True{}, WNil{}}), {==})

def arr.kind.fits25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {N.fits(Nu.n25(), U32.to_nat(U32.or(16777216, c))) == True{} : Bool}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {N.fits(Nu.n25(), U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)}), Pad25(W.cat(Nu.n24(), 1n, lo, WCon{True{}, WNil{}})), cat24.to.pad25(lo)) : {N.fits(Nu.n25(), U32.to_nat(U32{_})) == True{} : Bool}
  pad25.fits(W.cat(Nu.n24(), 1n, lo, WCon{True{}, WNil{}}))

def arr.kind.ge24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_le(16777216, U32.or(16777216, c)) == True{} : Bool}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_le(16777216, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), Word.zero(Nu.n24()), lo)),
    W.cmp.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), lo, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n24(), Word.zero(Nu.n24()), lo), Nat.cmp(N.to(Nu.n24(), Word.zero(Nu.n24())), N.to(Nu.n24(), lo)), Q.cmp.to(Nu.n24(), Word.zero(Nu.n24()), lo)) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nu.n24(), Word.zero(Nu.n24())), 0n, N.to.zero(Nu.n24())) : {Cmp.is_le(Nat.cmp(_, N.to(Nu.n24(), lo))) == True{} : Bool}
  K.le.of_zero(N.to(Nu.n24(), lo))

def arr.kind.lt25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_lt(U32.or(16777216, c), 33554432) == True{} : Bool}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{False{}, WCon{True{}, Word.zero(6n)}})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(Nu.n24(), lo, Word.zero(Nu.n24()))),
    W.cmp.cat(Nu.n24(), 8n, lo, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def arr.kind.and.bit24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.and(U32.or(16777216, c), 16777216) == 16777216 : U32}:
  +lo = Sd.Word.low(Nu.n24(), 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.and(_, 16777216) == 16777216 : U32}
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(Nu.n24(), 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)})),
    W.cat(Nu.n24(), 8n, Word.and(Nu.n24(), lo, Word.zero(Nu.n24())), Word.and(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})),
    W.and.cat(Nu.n24(), 8n, lo, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {U32{_} == 16777216 : U32}
  %Equal.sym(Word(Nu.n24()), Word.and(Nu.n24(), lo, Word.zero(Nu.n24())), Word.zero(Nu.n24()), W.and.zero(Nu.n24(), lo)) : {U32{W.cat(Nu.n24(), 8n, _, WCon{True{}, Word.zero(7n)})} == 16777216 : U32}
  {==}

def shl6.pad18(w: Word(Nu.n18())) ->
  {U32.shln(U32{W.cat(Nu.n18(), 14n, w, Word.zero(14n))}, 6n) == U32{W.cat(6n, Nu.n26(), Word.zero(6n), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def cat6.to.pad24(a: Word(6n), b: Word(Nu.n18())) ->
  {W.cat(6n, Nu.n26(), a, W.cat(Nu.n18(), 8n, b, Word.zero(8n))) == Pad24(W.cat(6n, Nu.n18(), a, b)) : Word(Nu.n32())}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def HdrLo() -> Word(6n):
  WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}

def hdr.kind.cat(+m: Nat, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}) ->
  {U32.or(15, U32.shln(U32.from_nat(m), 6n)) == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, N.from(Nu.n18(), m), Word.zero(8n)))} : U32}:
  +w = N.from(Nu.n18(), m)
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(Nu.n32(), m)}, N.u32.from(m)) : {U32.or(15, U32.shln(_, 6n)) == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(Word(Nu.n32()), N.from(Nu.n32(), m), W.cat(Nu.n18(), 14n, w, Word.zero(14n)), from.pad(Nu.n18(), 14n, m, hm)) : {U32.or(15, U32.shln(U32{_}, 6n)) == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(U32, U32.shln(U32{W.cat(Nu.n18(), 14n, w, Word.zero(14n))}, 6n), U32{W.cat(6n, Nu.n26(), Word.zero(6n), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))}, shl6.pad18(w)) :
    {U32.or(15, _) == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(6n, Nu.n26(), HdrLo(), Word.zero(Nu.n26())), W.cat(6n, Nu.n26(), Word.zero(6n), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))),
    W.cat(6n, Nu.n26(), HdrLo(), Word.or(Nu.n26(), Word.zero(Nu.n26()), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))),
    W.or.cat(6n, Nu.n26(), HdrLo(), Word.zero(6n), Word.zero(Nu.n26()), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))) : {U32{_} == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(Word(Nu.n26()), Word.or(Nu.n26(), Word.zero(Nu.n26()), W.cat(Nu.n18(), 8n, w, Word.zero(8n))), W.cat(Nu.n18(), 8n, w, Word.zero(8n)), W.zero.or(Nu.n26(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))) :
    {U32{W.cat(6n, Nu.n26(), HdrLo(), _)} == U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))} : U32}
  {==}

def hdr.kind.lt24(+m: Nat, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}) -> {U32.is_lt(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 16777216) == True{} : Bool}:
  +w = N.from(Nu.n18(), m)
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n)))}, hdr.kind.cat(m, hm)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Word(Nu.n32()), W.cat(6n, Nu.n26(), HdrLo(), W.cat(Nu.n18(), 8n, w, Word.zero(8n))), Pad24(W.cat(6n, Nu.n18(), HdrLo(), w)), cat6.to.pad24(HdrLo(), w)) : {U32.is_lt(U32{_}, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), Pad24(W.cat(6n, Nu.n18(), HdrLo(), w)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(Nu.n24(), W.cat(6n, Nu.n18(), HdrLo(), w), Word.zero(Nu.n24()))),
    W.cmp.cat(Nu.n24(), 8n, W.cat(6n, Nu.n18(), HdrLo(), w), Word.zero(Nu.n24()), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def hdr.kind.ne13(+m: Nat, +hm: {N.fits(Nu.n18(), m) == True{} : Bool}) -> {U32.is_eq(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 13) == False{} : Bool}:
  +b : Word(6n) = WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(Nu.n18(), m)
  +hi = W.cat(Nu.n18(), 8n, w, Word.zero(8n))
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, Nu.n26(), HdrLo(), hi)}, hdr.kind.cat(m, hm)) : {U32.is_eq(_, 13) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(6n, Nu.n26(), HdrLo(), hi), W.cat(6n, Nu.n26(), b, Word.zero(Nu.n26()))),
    W.seq(Word.cmp(Nu.n26(), hi, Word.zero(Nu.n26())), Word.cmp(6n, HdrLo(), b)), W.cmp.cat(6n, Nu.n26(), HdrLo(), b, hi, Word.zero(Nu.n26()))) : {Cmp.is_eq(_) == False{} : Bool}
  %Equal.sym(Bool, Cmp.is_eq(W.seq(Word.cmp(Nu.n26(), hi, Word.zero(Nu.n26())), GT{})), Cmp.is_eq(Word.cmp(Nu.n26(), hi, Word.zero(Nu.n26()))) && False{}, H.seq.eq(Word.cmp(Nu.n26(), hi, Word.zero(Nu.n26())), GT{})) : {_ == False{} : Bool}
  K.and.f(Cmp.is_eq(Word.cmp(Nu.n26(), hi, Word.zero(Nu.n26()))))

def nat.lt.u32(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), u32.cmp.to(a, b)) : {Cmp.is_lt(_) == True{} : Bool}
  h

def nat.le.u32(+a: U32, +b: U32, h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), u32.cmp.to(a, b)) : {Cmp.is_le(_) == True{} : Bool}
  h

def u32.le.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_le(a, b) == True{} : Bool}, h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  Ord.le.trans(a, b, c, h1, h2)

def u32.lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Ord.lt.le(a, b, h)

def lt.one.fin.b(b: Bool, n: Nat) -> {Cmp.is_lt(Word.cmp.fin(b, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(b, False{}, Nat.cmp(n, 0n))) : Bool}:
  match b n:
    case False{} 0n:
      {==}
    case False{} 1n+_:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n+_:
      {==}

def u32.lt.one.eq(x: U32) -> {U32.is_lt(x, 1) == U32.is_eq(x, 0) : Bool}:
  match x:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Cmp, Word.cmp(Nu.n31(), t, Word.zero(Nu.n31())), Nat.cmp(N.to(Nu.n31(), t), N.to(Nu.n31(), Word.zero(Nu.n31()))), Q.cmp.to(Nu.n31(), t, Word.zero(Nu.n31()))) :
        {Cmp.is_lt(Word.cmp.fin(b, True{}, _)) == Cmp.is_eq(Word.cmp.fin(b, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(Nu.n31(), Word.zero(Nu.n31())), 0n, N.to.zero(Nu.n31())) :
        {Cmp.is_lt(Word.cmp.fin(b, True{}, Nat.cmp(N.to(Nu.n31(), t), _))) == Cmp.is_eq(Word.cmp.fin(b, False{}, Nat.cmp(N.to(Nu.n31(), t), _))) : Bool}
      lt.one.fin.b(b, N.to(Nu.n31(), t))

def sub.eq.zero.if(b: Bool, +k: U32, +a: U32, e: {U32.is_eq(k, a) == b : Bool}) -> {U32.is_eq(U32.sub(k, a), 0) == b : Bool}:
  match b e:
    case True{} e0:
      %Equal.sym(U32, k, a, Q.eq.of(k, a, e0)) : {U32.is_eq(U32.sub(_, a), 0) == True{} : Bool}
      %Equal.sym(U32, U32.sub(a, a), 0, Gr.eq([], [a], Gr.G.s{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.k{0}, {==})) : {U32.is_eq(_, 0) == True{} : Bool}
      {==}
    case False{} e0:
      Q.sub.ne(k, a, e0)

def sub.eq.zero(+k: U32, +a: U32) -> {U32.is_eq(U32.sub(k, a), 0) == U32.is_eq(k, a) : Bool}:
  sub.eq.zero.if(U32.is_eq(k, a), k, a, {==})

def sub.lt.one(+k: U32, +a: U32) -> {U32.is_lt(U32.sub(k, a), 1) == U32.is_eq(k, a) : Bool}:
  %Equal.sym(Bool, U32.is_lt(U32.sub(k, a), 1), U32.is_eq(U32.sub(k, a), 0), u32.lt.one.eq(U32.sub(k, a))) : {_ == U32.is_eq(k, a) : Bool}
  sub.eq.zero(k, a)

def nat.sub.le.self(+a: Nat, +k: Nat, hle: {Nat.is_le(a, k) == True{} : Bool}) -> {Nat.is_le(Nat.sub(k, a), k) == True{} : Bool}:
  %K.le.sub(a, k, hle) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  %K.add.comm(Nat.sub(k, a), a) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  K.le.add(Nat.sub(k, a), a)

def u32.sub.to_nat(+k: U32, +a: U32, +h: {U32.is_le(a, k) == True{} : Bool}) -> {U32.to_nat(U32.sub(k, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}:
  +hle = Q.le.nat(a, k, h)
  %Equal.sym(U32, k, U32{N.from(Nu.n32(), U32.to_nat(k))}, Dv.U32.nat(k)) : {U32.to_nat(U32.sub(_, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(U32, a, U32{N.from(Nu.n32(), U32.to_nat(a))}, Dv.U32.nat(a)) : {U32.to_nat(U32.sub(U32{N.from(Nu.n32(), U32.to_nat(k))}, _)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(Word(Nu.n32()), Word.sub(Nu.n32(), N.from(Nu.n32(), U32.to_nat(k)), N.from(Nu.n32(), U32.to_nat(a))), N.from(Nu.n32(), Nat.sub(U32.to_nat(k), U32.to_nat(a))), N.sub.le(U32.to_nat(k), U32.to_nat(a), Nu.n32(), hle)) :
    {U32.to_nat(U32{_}) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  N.fits.eq(Nu.n32(), Nat.sub(U32.to_nat(k), U32.to_nat(a)), N.fits.le(Nu.n32(), Nat.sub(U32.to_nat(k), U32.to_nat(a)), U32.to_nat(k), nat.sub.le.self(U32.to_nat(a), U32.to_nat(k), hle), Do.fits.u32(k)))

def nat.sub.lt(a: Nat, k: Nat, d: Nat, h1: {Nat.is_le(a, k) == True{} : Bool}, h2: {Nat.is_lt(k, d) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(k, a), Nat.sub(d, a)) == True{} : Bool}:
  match a k d h1 h2:
    case 0n +k0 +d0 _ h20:
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : {Nat.is_lt(_, Nat.sub(d0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : {Nat.is_lt(k0, _) == True{} : Bool}
      h20
    case 1n+p 0n d0 h10 _:
      K.ff({Nat.is_lt(0n, Nat.sub(d0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_lt(Nat.sub(q, p), 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.lt(p, q, r, h10, h20)

def nat.sub.le(a: Nat, d: Nat, k: Nat, h1: {Nat.is_le(a, d) == True{} : Bool}, h2: {Nat.is_le(d, k) == True{} : Bool}) -> {Nat.is_le(Nat.sub(d, a), Nat.sub(k, a)) == True{} : Bool}:
  match a d k h1 h2:
    case 0n +d0 +k0 _ h20:
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : {Nat.is_le(_, Nat.sub(k0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : {Nat.is_le(d0, _) == True{} : Bool}
      h20
    case 1n+p 0n k0 h10 _:
      K.ff({Nat.is_le(0n, Nat.sub(k0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_le(Nat.sub(q, p), 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.le(p, q, r, h10, h20)

def range.in(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edb: {U32.sub(d, a) == b : U32},
  +hak: {U32.is_le(a, k) == True{} : Bool}, +hkd: {U32.is_lt(k, d) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, a), b) == True{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == True{} : Bool}
  nat.lt.u32(U32.sub(k, a), U32.sub(d, a),
    (%Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, hak)) : {Nat.is_lt(_, U32.to_nat(U32.sub(d, a))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) : {Nat.is_lt(Nat.sub(U32.to_nat(k), U32.to_nat(a)), _) == True{} : Bool};
     nat.sub.lt(U32.to_nat(a), U32.to_nat(k), U32.to_nat(d), Q.le.nat(a, k, hak), Q.lt.nat(k, d, hkd))))

def range.hi(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool}, +edb: {U32.sub(d, a) == b : U32},
  +hdk: {U32.is_le(d, k) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == False{} : Bool}
  Q.le.not(U32.sub(d, a), U32.sub(k, a),
    nat.le.u32(U32.sub(d, a), U32.sub(k, a),
      (%Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) : {Nat.is_le(_, U32.to_nat(U32.sub(k, a))) == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, Ord.le.trans(a, d, k, had, hdk))) : {Nat.is_le(Nat.sub(U32.to_nat(d), U32.to_nat(a)), _) == True{} : Bool};
       nat.sub.le(U32.to_nat(a), U32.to_nat(d), U32.to_nat(k), Q.le.nat(a, d, had), Q.le.nat(d, k, hdk)))))

def nat.sub.anti(x: Nat, y: Nat, m: Nat, h1: {Nat.is_le(x, y) == True{} : Bool}, h2: {Nat.is_le(y, m) == True{} : Bool}) -> {Nat.is_le(Nat.sub(m, y), Nat.sub(m, x)) == True{} : Bool}:
  match x y m h1 h2:
    case 0n 0n +m0 _ _:
      K.le.refl(Nat.sub(m0, 0n))
    case 0n 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 0n 1n++q 1n++r _ h20:
      %Equal.sym(Nat, Nat.sub(1n+r, 0n), 1n+r, K.sub.zero(1n+r)) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool}
      K.le.succ(Nat.sub(r, q), r, (%K.sub.zero(r) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool}; nat.sub.anti(0n, q, r, K.le.of_zero(q), h20)))
    case 1n+p 0n m0 h10 _:
      K.ff({Nat.is_le(Nat.sub(m0, 0n), Nat.sub(m0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.anti(p, q, r, h10, h20)

def nat.lt.le.pred(k: Nat, a: Nat, ha: {Nat.is_le(1n, a) == True{} : Bool}, hk: {Nat.is_lt(k, a) == True{} : Bool}) -> {Nat.is_le(k, Nat.sub(a, 1n)) == True{} : Bool}:
  match a ha hk:
    case 0n ha0 _:
      K.ff({Nat.is_le(k, 0n) == True{} : Bool}, ha0)
    case 1n++p _ hk0:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(k, _) == True{} : Bool}
      K.lt.le(k, 1n+p, hk0)

def range.lo(+k: U32, +a: U32, +b: U32,
  +ha: {U32.is_le(1, a) == True{} : Bool}, +hb: {U32.is_le(b, U32.sub(0, a)) == True{} : Bool},
  +hka: {U32.is_lt(k, a) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  +a1 = U32.sub(a, 1)
  +hka1_n : {Nat.is_le(U32.to_nat(k), U32.to_nat(a1)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(a1), Nat.sub(U32.to_nat(a), 1n), u32.sub.to_nat(a, 1, ha)) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     nat.lt.le.pred(U32.to_nat(k), U32.to_nat(a), Q.le.nat(1, a, ha), Q.lt.nat(k, a, hka)))
  +d = U32.sub(a1, k)
  +ed_n : {Nat.is_le(U32.to_nat(d), U32.to_nat(a1)) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(d), Nat.sub(U32.to_nat(a1), U32.to_nat(k)), u32.sub.to_nat(a1, k, nat.le.u32(k, a1, hka1_n))) : {Nat.is_le(_, U32.to_nat(a1)) == True{} : Bool};
     nat.sub.le.self(U32.to_nat(k), U32.to_nat(a1), hka1_n))
  +h0a_le : {U32.is_le(U32.sub(0, a), U32.sub(k, a)) == True{} : Bool} =
    (%Equal.sym(U32, U32.sub(0, a), U32.sub(4294967295, a1), Gr.eq([], [a], Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, {==})) : {U32.is_le(_, U32.sub(k, a)) == True{} : Bool};
     %Equal.sym(U32, U32.sub(k, a), U32.sub(4294967295, d), Gr.eq([], [k, a], Gr.G.s{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.s{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{0n}}}, {==})) : {U32.is_le(U32.sub(4294967295, a1), _) == True{} : Bool};
     nat.le.u32(U32.sub(4294967295, a1), U32.sub(4294967295, d),
       (%Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, a1)), Nat.sub(U32.to_nat(4294967295), U32.to_nat(a1)), u32.sub.to_nat(4294967295, a1, Ord.never.le(a1))) : {Nat.is_le(_, U32.to_nat(U32.sub(4294967295, d))) == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, d)), Nat.sub(U32.to_nat(4294967295), U32.to_nat(d)), u32.sub.to_nat(4294967295, d, Ord.never.le(d))) : {Nat.is_le(Nat.sub(U32.to_nat(4294967295), U32.to_nat(a1)), _) == True{} : Bool};
        nat.sub.anti(U32.to_nat(d), U32.to_nat(a1), U32.to_nat(4294967295), ed_n, Q.le.nat(a1, 4294967295, Ord.never.le(a1))))))
  Q.le.not(b, U32.sub(k, a), Ord.le.trans(b, U32.sub(0, a), U32.sub(k, a), hb, h0a_le))

def full.ne.lt(b: Bool) -> {Bool.not(Cmp.is_eq(Bool.pick(Cmp, b, EQ{}, LT{}))) == Cmp.is_lt(Bool.pick(Cmp, b, EQ{}, LT{})) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.ne.max.lt(x: U32) -> {U32.is_ne(x, 4294967295) == U32.is_lt(x, 4294967295) : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), w, W.ones(Nu.n32())), Bool.pick(Cmp, N.full(Nu.n32(), w), EQ{}, LT{}), Q.lt.ones(Nu.n32(), w)) : {Bool.not(Cmp.is_eq(_)) == Cmp.is_lt(_) : Bool}
      full.ne.lt(N.full(Nu.n32(), w))

def u32.lt.zero(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Q.le.not(0, x, nat.le.u32(0, x, K.le.of_zero(U32.to_nat(x))))

def sub1.ne.max.if(b: Bool, +x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}, e: {U32.is_eq(U32.sub(x1, 1), 4294967295) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} e0:
      +ex : {x1 == 0 : U32} =
        (%Equal.sym(U32, x1, U32.add(U32.sub(x1, 1), 1), Gr.eq([], [x1], Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, {==})) : {_ == 0 : U32};
         Equal.cong(U32, U32, v => U32.add(v, 1), U32.sub(x1, 1), 4294967295, Q.eq.of(U32.sub(x1, 1), 4294967295, e0)))
      K.ft({False{} == True{} : Bool}, (%ex : {U32.is_eq(_, 0) == False{} : Bool}; h))

def sub1.ne.max(+x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}) -> {U32.is_ne(U32.sub(x1, 1), 4294967295) == True{} : Bool}:
  sub1.ne.max.if(U32.is_eq(U32.sub(x1, 1), 4294967295), x1, h, {==})

def cmp.or.eq(c: Cmp, d: Cmp) -> {Cmp.is_eq(Or.Cmp.or(c, u => d)) == (Cmp.is_eq(d) && Cmp.is_eq(c)) : Bool}:
  match c:
    case LT{}:
      Equal.sym(Bool, Cmp.is_eq(d) && False{}, False{}, K.and.f(Cmp.is_eq(d)))
    case EQ{}:
      Equal.sym(Bool, Cmp.is_eq(d) && True{}, Cmp.is_eq(d), K.and.t(Cmp.is_eq(d)))
    case GT{}:
      Equal.sym(Bool, Cmp.is_eq(d) && False{}, False{}, K.and.f(Cmp.is_eq(d)))

def fin.eq(+a: Bool, +b: Bool, +c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(a, b, c)) == (Cmp.is_eq(Bool.cmp(a, b)) && Cmp.is_eq(c)) : Bool}:
  %Equal.sym(Cmp, Word.cmp.fin(a, b, c), Or.Cmp.or(c, u => Bool.cmp(a, b)), Ord.fin.or(a, b, c)) : {Cmp.is_eq(_) == (Cmp.is_eq(Bool.cmp(a, b)) && Cmp.is_eq(c)) : Bool}
  cmp.or.eq(c, Bool.cmp(a, b))

def K64() -> Word(Nu.n24()):
  WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n18())}}}}}}

def bool.or.eq(b: Bool, x: Bool) -> {x == ((Cmp.is_eq(Bool.cmp(b, False{})) && x) || (Cmp.is_eq(Bool.cmp(b, True{})) && x)) : Bool}:
  match b:
    case False{}:
      Equal.sym(Bool, x || False{}, x, K.or.f(x))
    case True{}:
      {==}

def kind.bool.mask.of(wk: Word(Nu.n25())) ->
  {U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64) == (U32.is_eq(U32{Pad25(wk)}, 64) || U32.is_eq(U32{Pad25(wk)}, 65)) : Bool}:
  match wk:
    case WCon{+b, +t}:
      +m : Word(Nu.n25()) = WCon{False{}, W.ones(Nu.n24())}
      %Equal.sym(U32, U32.and(U32{Pad25(WCon{b, t})}, U32{Pad25(m)}), U32{Pad25(Word.and(Nu.n25(), WCon{b, t}, m))}, and.pad25(WCon{b, t}, m)) :
        {U32.is_eq(_, 64) == (U32.is_eq(U32{Pad25(WCon{b, t})}, 64) || U32.is_eq(U32{Pad25(WCon{b, t})}, 65)) : Bool}
      %Equal.sym(Word(Nu.n24()), Word.and(Nu.n24(), t, W.ones(Nu.n24())), t, W.and.ones(Nu.n24(), t)) :
        {U32.is_eq(U32{Pad25(WCon{Bool.and(b, False{}), _})}, 64) == (U32.is_eq(U32{Pad25(WCon{b, t})}, 64) || U32.is_eq(U32{Pad25(WCon{b, t})}, 65)) : Bool}
      %Equal.sym(Bool, Bool.and(b, False{}), False{}, K.and.f(b)) :
        {U32.is_eq(U32{Pad25(WCon{_, t})}, 64) == (U32.is_eq(U32{Pad25(WCon{b, t})}, 64) || U32.is_eq(U32{Pad25(WCon{b, t})}, 65)) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, U32{Pad25(WCon{False{}, K64()})}), Cmp.is_eq(Word.cmp(Nu.n25(), WCon{False{}, t}, WCon{False{}, K64()})), eq.pad25(WCon{False{}, t}, WCon{False{}, K64()})) :
        {_ == (U32.is_eq(U32{Pad25(WCon{b, t})}, 64) || U32.is_eq(U32{Pad25(WCon{b, t})}, 65)) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{b, t})}, U32{Pad25(WCon{False{}, K64()})}), Cmp.is_eq(Word.cmp(Nu.n25(), WCon{b, t}, WCon{False{}, K64()})), eq.pad25(WCon{b, t}, WCon{False{}, K64()})) :
        {Cmp.is_eq(Word.cmp(Nu.n25(), WCon{False{}, t}, WCon{False{}, K64()})) == (_ || U32.is_eq(U32{Pad25(WCon{b, t})}, 65)) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{b, t})}, U32{Pad25(WCon{True{}, K64()})}), Cmp.is_eq(Word.cmp(Nu.n25(), WCon{b, t}, WCon{True{}, K64()})), eq.pad25(WCon{b, t}, WCon{True{}, K64()})) :
        {Cmp.is_eq(Word.cmp(Nu.n25(), WCon{False{}, t}, WCon{False{}, K64()})) == (Cmp.is_eq(Word.cmp(Nu.n25(), WCon{b, t}, WCon{False{}, K64()})) || _) : Bool}
      +c = Word.cmp(Nu.n24(), t, K64())
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)), Cmp.is_eq(c), fin.eq(False{}, False{}, c)) :
        {_ == (Cmp.is_eq(Word.cmp.fin(b, False{}, c)) || Cmp.is_eq(Word.cmp.fin(b, True{}, c))) : Bool}
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(b, False{}, c)), Cmp.is_eq(Bool.cmp(b, False{})) && Cmp.is_eq(c), fin.eq(b, False{}, c)) :
        {Cmp.is_eq(c) == (_ || Cmp.is_eq(Word.cmp.fin(b, True{}, c))) : Bool}
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(b, True{}, c)), Cmp.is_eq(Bool.cmp(b, True{})) && Cmp.is_eq(c), fin.eq(b, True{}, c)) :
        {Cmp.is_eq(c) == ((Cmp.is_eq(Bool.cmp(b, False{})) && Cmp.is_eq(c)) || _) : Bool}
      bool.or.eq(b, Cmp.is_eq(c))

def kind.bool.mask(+k: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}) ->
  {U32.is_eq(U32.and(k, 33554430), 64) == (U32.is_eq(k, 64) || U32.is_eq(k, 65)) : Bool}:
  %Equal.sym(U32, k, U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, u32.pad25(k, hk)) : {U32.is_eq(U32.and(_, 33554430), 64) == (U32.is_eq(_, 64) || U32.is_eq(_, 65)) : Bool}
  kind.bool.mask.of(N.from(Nu.n25(), U32.to_nat(k)))

def SpecialIs(s: Nt.Special, +k: List<&2, Word(8n)>) -> Data:
  match s:
    case Nt.Special.zero{}:
      {k == Nt.Name.zero() : List<&2, Word(8n)>}
    case Nt.Special.succ{}:
      {k == Nt.Name.succ() : List<&2, Word(8n)>}
    case Nt.Special.wnil{}:
      {k == Pg.Program.name.wnil() : List<&2, Word(8n)>}
    case Nt.Special.wcon{}:
      {k == Pg.Program.name.wcon() : List<&2, Word(8n)>}
    case Nt.Special.u32{}:
      {k == Nt.Name.u32() : List<&2, Word(8n)>}
    case Nt.Special.none{}:
      K.P2({Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
        K.P2({Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
          K.P2({Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
            K.P2({Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool},
              {Sd.Name.is_eq(k, Nt.Name.u32()) == False{} : Bool}))))

def may.false.ne(+k: List<&2, Word(8n)>, +t: List<&2, Word(8n)>, hm: {Nt.Special.may(k) == False{} : Bool}, ht: {Nt.Special.may(t) == True{} : Bool}) -> {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Nmp.name.ne(k, t, ek => K.ff(Empty, Equal.trans(Bool, False{}, Nt.Special.may(t), True{},
    (%ek : {False{} == Nt.Special.may(_) : Bool}; Equal.sym(Bool, Nt.Special.may(k), False{}, hm)), ht)))

def same.false(+k: List<&2, Word(8n)>, +t: List<&2, Word(8n)>, e: {Sd.Name.same(k, t) == False{} : Bool}) -> {Sd.Name.is_eq(k, t) == False{} : Bool}:
  %Nmp.name.and(k, True{}, t) : {_ == False{} : Bool}
  e

def special.step(b: Bool, +s: Nt.Special, +t: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, -r: Unit -> Nt.Special,
  e: {Sd.Name.same(k, t) == b : Bool},
  ht: {k == t : List<&2, Word(8n)>} -> SpecialIs(s, k),
  hf: {Sd.Name.is_eq(k, t) == False{} : Bool} -> SpecialIs(r(Unit{}), k)) -> SpecialIs(Nt.Special.if(b, s, r), k):
  match b e:
    case True{} e0:
      ht(Nmp.same.eq(k, t, e0))
    case False{} e0:
      hf(same.false(k, t, e0))

def special.pick.is(may: Bool, +k: List<&2, Word(8n)>, +hm: {Nt.Special.may(k) == may : Bool}) -> SpecialIs(Nt.Special.pick(may, k), k):
  match may hm:
    case False{} +hm0:
      (may.false.ne(k, Nt.Name.zero(), hm0, {==}),
       (may.false.ne(k, Nt.Name.succ(), hm0, {==}),
        (may.false.ne(k, Pg.Program.name.wnil(), hm0, {==}),
         (may.false.ne(k, Pg.Program.name.wcon(), hm0, {==}),
          may.false.ne(k, Nt.Name.u32(), hm0, {==})))))
    case True{} _:
      special.step(Sd.Name.same(k, Nt.Name.zero()), Nt.Special.zero{}, Nt.Name.zero(), k,
        u => Nt.Special.if(Sd.Name.same(k, Nt.Name.succ()), Nt.Special.succ{}, u2 => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u3 => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u4 => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{})))),
        {==}, q => q, f0 =>
        special.step(Sd.Name.same(k, Nt.Name.succ()), Nt.Special.succ{}, Nt.Name.succ(), k,
          u2 => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u3 => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u4 => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{}))),
          {==}, q => q, f1 =>
          special.step(Sd.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, Pg.Program.name.wnil(), k,
            u3 => Nt.Special.if(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u4 => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{})),
            {==}, q => q, f2 =>
            special.step(Sd.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, Pg.Program.name.wcon(), k,
              u4 => Nt.Special.if(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{}),
              {==}, q => q, f3 =>
              special.step(Sd.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, Nt.Name.u32(), k, u5 => Nt.Special.none{},
                {==}, q => q, f4 => (f0, (f1, (f2, (f3, f4)))))))))

def special.of.is(+k: List<&2, Word(8n)>) -> SpecialIs(Nt.Special.of(k), k):
  special.pick.is(Nt.Special.may(k), k, {==})

def nat.fits.eq(+m: Nat) -> {Nt.Nat.fits(m) == N.fits(Nu.n32(), m) : Bool}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(Nu.n32(), m)}, N.u32.from(m)) : {Nat.is_eq(U32.to_nat(_), m) == N.fits(Nu.n32(), m) : Bool}
  {==}

def bool.and.comm(a: Bool, b: Bool) -> {(a && b) == (b && a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bool.not.not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def nat.lt16.fits(+m: Nat, h: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {N.fits(4n, m) == True{} : Bool}:
  N.fits.le(4n, m, 15n, K.lt.le(m, Nu.n16(), h), {==})

def Flags7(w: Word(4n), d: Bool, u: Bool) -> Word(7n):
  W.cat(4n, 3n, w, WCon{d, WCon{True{}, WCon{u, WNil{}}}})

def ptr.flags.cat(d: Bool, u: Bool, w: Word(4n)) ->
  {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), U32{Pad4(w)}))) == U32{Pad7(Flags7(w, d, u))} : U32}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def flags7.and.cat(+w: Word(4n), +d: Bool, +u: Bool, +m4: Word(4n), +m3: Word(3n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}) == U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}:
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}), U32{Pad7(Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)))}, and.pad7(Flags7(w, d, u), W.cat(4n, 3n, m4, m3))) :
    {_ == U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}
  Equal.cong(Word(7n), U32, v => U32{Pad7(v)}, Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)), W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)),
    W.and.cat(4n, 3n, w, m4, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3))

def flags7.and.lo0(+d: Bool, +u: Bool, +w: Word(4n), +m3: Word(3n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}) == U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}:
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, flags7.and.cat(w, d, u, Word.zero(4n), m3)) :
    {_ == U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}
  {==}

def w3.mask(+d: Bool, +u: Bool, +m0: Bool, +m1: Bool, +m2: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{m0, WCon{m1, WCon{m2, WNil{}}}}) ==
   WCon{m0 && d, WCon{m1, WCon{m2 && u, WNil{}}}} : Word(3n)}:
  %Equal.sym(Bool, d && m0, m0 && d, bool.and.comm(d, m0)) : {WCon{_, WCon{m1, WCon{u && m2, WNil{}}}} == WCon{m0 && d, WCon{m1, WCon{m2 && u, WNil{}}}} : Word(3n)}
  %Equal.sym(Bool, u && m2, m2 && u, bool.and.comm(u, m2)) : {WCon{m0 && d, WCon{m1, WCon{_, WNil{}}}} == WCon{m0 && d, WCon{m1, WCon{m2 && u, WNil{}}}} : Word(3n)}
  {==}

def w3.eq16(d: Bool) -> {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}))}, 16) == d : Bool}:
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def w3.eq64(u: Bool) -> {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}))}, 64) == u : Bool}:
  match u:
    case False{}:
      {==}
    case True{}:
      {==}

def flags7.and32(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Pad7(Flags7(w, d, u))}, 32) == 32 : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, 32), U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, flags7.and.lo0(d, u, w, m3)) : {_ == 32 : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.mask(d, u, False{}, True{}, False{})) : {U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))} == 32 : U32}
  {==}

def flags7.and16(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 16), 16) == d : Bool}:
  +m3 : Word(3n) = WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, 16), U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, flags7.and.lo0(d, u, w, m3)) : {U32.is_eq(_, 16) == d : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}, w3.mask(d, u, True{}, False{}, False{})) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 16) == d : Bool}
  w3.eq16(d)

def flags7.and64(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 64), 64) == u : Bool}:
  +m3 : Word(3n) = WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, 64), U32{Pad7(W.cat(4n, 3n, Word.zero(4n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, flags7.and.lo0(d, u, w, m3)) : {U32.is_eq(_, 64) == u : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}, w3.mask(d, u, False{}, False{}, True{})) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 64) == u : Bool}
  w3.eq64(u)

def flags7.and47(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Pad7(Flags7(w, d, u))}, 47) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, 47), U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, flags7.and.cat(w, d, u, W.ones(4n), m3)) :
    {_ == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) : {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.mask(d, u, False{}, True{}, False{})) :
    {U32{Pad7(W.cat(4n, 3n, w, _))} == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  {==}

def flags7.ne16(d: Bool, u: Bool, w: Word(4n)) -> {U32.is_eq(U32{Pad7(Flags7(w, d, u))}, 16) == False{} : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def flags7.and63.ne16(d: Bool, u: Bool, w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 63), 16) == False{} : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def or32.pad4(w: Word(4n)) -> {U32.or(32, U32{Pad4(w)}) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def or32.eq(+m: Nat, +p: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}, +hp: {Nat.is_lt(p, Nu.n16()) == True{} : Bool}) ->
  {U32.is_eq(U32.or(32, U32.from_nat(m)), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}:
  +hm4 = nat.lt16.fits(m, hm)
  +hp4 = nat.lt16.fits(p, hp)
  +wm = N.from(4n, m)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, hm4)) : {U32.is_eq(U32.or(32, _), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(U32.or(32, U32{Pad4(wm)}), U32.or(32, _)) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wm)}), U32{Pad7(Flags7(wm, False{}, False{}))}, or32.pad4(wm)) : {U32.is_eq(_, U32.or(32, U32{Pad4(wp)})) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : {U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, _) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, U32{Pad7(Flags7(wp, False{}, False{}))}), Cmp.is_eq(Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))),
    eq.pad7(Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))) : {_ == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, wm, wp)),
    W.cmp.cat(4n, 3n, wm, wp, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) : {Cmp.is_eq(_) == Nat.is_eq(m, p) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(4n, wm, wp), Nat.cmp(m, p), Q.cmp(4n, m, p, hm4, hp4))

def or32.ne0(+p: Nat, +hp: {Nat.is_lt(p, Nu.n16()) == True{} : Bool}) -> {U32.is_eq(0, U32.or(32, U32.from_nat(p))) == False{} : Bool}:
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, nat.lt16.fits(p, hp))) : {U32.is_eq(0, U32.or(32, _)) == False{} : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : {U32.is_eq(0, _) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Word.zero(7n))}, U32{Pad7(Flags7(wp, False{}, False{}))}), Cmp.is_eq(Word.cmp(7n, Word.zero(7n), Flags7(wp, False{}, False{}))),
    eq.pad7(Word.zero(7n), Flags7(wp, False{}, False{}))) : {_ == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, W.cat(4n, 3n, Word.zero(4n), Word.zero(3n)), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, Word.zero(4n), wp)),
    W.cmp.cat(4n, 3n, Word.zero(4n), wp, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) : {Cmp.is_eq(_) == False{} : Bool}
  {==}

def word.kind.nat(+m: Nat) -> {Wo.Kind.word(m) == U32.from_nat(Nat.add(Nu.n18(), m)) : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(Nu.n32(), m)}, N.u32.from(m)) : {U32.add(18, _) == U32.from_nat(Nat.add(Nu.n18(), m)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Nu.n18(), m)), U32{N.from(Nu.n32(), Nat.add(Nu.n18(), m))}, N.u32.from(Nat.add(Nu.n18(), m))) : {U32.add(18, U32{N.from(Nu.n32(), m)}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, v => U32{v}, Word.add(Nu.n32(), N.from(Nu.n32(), Nu.n18()), N.from(Nu.n32(), m)), N.from(Nu.n32(), Nat.add(Nu.n18(), m)), N.add(Nu.n18(), m, Nu.n32()))

def word.kind.fits6(+m: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {N.fits(6n, Nat.add(Nu.n18(), m)) == True{} : Bool}:
  N.fits.le(6n, Nat.add(Nu.n18(), m), Nu.n50(), K.le.mono(Nu.n18(), m, Nu.n32(), hm), {==})

def word.kind.to_nat(+m: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {U32.to_nat(Wo.Kind.word(m)) == Nat.add(Nu.n18(), m) : Nat}:
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(Nu.n18(), m)), word.kind.nat(m)) : {U32.to_nat(_) == Nat.add(Nu.n18(), m) : Nat}
  U321.to.from(Nat.add(Nu.n18(), m), N.fits.more(6n, Nu.n26(), Nat.add(Nu.n18(), m), word.kind.fits6(m, hm)))

def word.kind.fits25(+m: Nat, +hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {N.fits(Nu.n25(), U32.to_nat(Wo.Kind.word(m))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(Nu.n18(), m), word.kind.to_nat(m, hm)) : {N.fits(Nu.n25(), _) == True{} : Bool}
  N.fits.more(6n, Nu.n19(), Nat.add(Nu.n18(), m), word.kind.fits6(m, hm))

def word.kind.ge18(+m: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {U32.is_le(18, Wo.Kind.word(m)) == True{} : Bool}:
  nat.le.u32(18, Wo.Kind.word(m), (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(Nu.n18(), m), word.kind.to_nat(m, hm)) : {Nat.is_le(Nu.n18(), _) == True{} : Bool}; K.le.add(Nu.n18(), m)))

def word.kind.le50(+m: Nat, +hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {U32.is_le(Wo.Kind.word(m), 50) == True{} : Bool}:
  nat.le.u32(Wo.Kind.word(m), 50, (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(Nu.n18(), m), word.kind.to_nat(m, hm)) : {Nat.is_le(_, Nu.n50()) == True{} : Bool}; K.le.mono(Nu.n18(), m, Nu.n32(), hm)))

def word.kind.lt64(+m: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 64) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 64, word.kind.le50(m, hm), {==})

def word.kind.lt24(+m: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 16777216) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, word.kind.le50(m, hm), {==})

def word.kind.ge19(+p: Nat, hp: {Nat.is_le(1n+p, Nu.n32()) == True{} : Bool}) -> {U32.is_le(19, Wo.Kind.word(1n+p)) == True{} : Bool}:
  nat.le.u32(19, Wo.Kind.word(1n+p),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(1n+p)), Nat.add(Nu.n18(), 1n+p), word.kind.to_nat(1n+p, hp)) : {Nat.is_le(Nu.n19(), _) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(Nu.n18(), 1n+p), 19n+p, K.add.succ(Nu.n18(), p)) : {Nat.is_le(Nu.n19(), _) == True{} : Bool};
     K.le.add(Nu.n19(), p)))

def word.kind.sub18(+m: Nat) -> {U32.sub(Wo.Kind.word(m), 18) == U32.from_nat(m) : U32}:
  Gr.eq([], [U32.from_nat(m)], Gr.G.s{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{18}}, Gr.G.v{0n}, {==})

def word.kind.eq(+m: Nat, +k: Nat, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}, hk: {Nat.is_le(k, Nu.n32()) == True{} : Bool}) ->
  {U32.is_eq(Wo.Kind.word(m), Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}:
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(Nu.n18(), m)), word.kind.nat(m)) : {U32.is_eq(_, Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, Wo.Kind.word(k), U32.from_nat(Nat.add(Nu.n18(), k)), word.kind.nat(k)) : {U32.is_eq(U32.from_nat(Nat.add(Nu.n18(), m)), _) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(Nu.n18(), m)), U32{N.from(Nu.n32(), Nat.add(Nu.n18(), m))}, N.u32.from(Nat.add(Nu.n18(), m))) : {U32.is_eq(_, U32.from_nat(Nat.add(Nu.n18(), k))) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(Nu.n18(), k)), U32{N.from(Nu.n32(), Nat.add(Nu.n18(), k))}, N.u32.from(Nat.add(Nu.n18(), k))) : {U32.is_eq(U32{N.from(Nu.n32(), Nat.add(Nu.n18(), m))}, _) == Nat.is_eq(m, k) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nu.n32(), N.from(Nu.n32(), Nat.add(Nu.n18(), m)), N.from(Nu.n32(), Nat.add(Nu.n18(), k))), Nat.cmp(m, k),
    Q.cmp(Nu.n32(), Nat.add(Nu.n18(), m), Nat.add(Nu.n18(), k), N.fits.more(6n, Nu.n26(), Nat.add(Nu.n18(), m), word.kind.fits6(m, hm)), N.fits.more(6n, Nu.n26(), Nat.add(Nu.n18(), k), word.kind.fits6(k, hk))))

def shl.ne.max(u: U32) -> {U32.is_eq(U32.shl(u), 4294967295) == False{} : Bool}:
  match u:
    case U32{WCon{+b, +t}}:
      fin.eq(False{}, True{}, Word.cmp(Nu.n31(), Word.shl.put(Nu.n31(), b, t), W.ones(Nu.n31())))

def HiShape(+hi: U32, +k: U32, +f: U32) -> Data:
  K.P2({hi == Wo.High(k, f) : U32},
    K.P2({N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool},
         {N.fits(7n, U32.to_nat(f)) == True{} : Bool}))

def shape.kind(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f)) -> {Right7(hi) == k : U32}:
  (ehi, (hk, hf)) = hs
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {Right7(_) == k : U32}
  high.kind(k, f, hk, hf)

def shape.and.flags(+hi: U32, +k: U32, +f: U32, +m: U32, hs: HiShape(hi, k, f), +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(hi, m) == U32.and(f, m) : U32}:
  (ehi, (hk, hf)) = hs
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, m) == U32.and(f, m) : U32}
  high.and.flags(k, f, m, hk, hf, hm)

def shape.and.mask(+hi: U32, +k: U32, +f: U32, +mk: U32, +mf: U32, hs: HiShape(hi, k, f),
  +hmk: {N.fits(Nu.n25(), U32.to_nat(mk)) == True{} : Bool}, +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(hi, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  (ehi, (hk, hf)) = hs
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  high.and.mask(k, f, mk, mf, hk, hf, hmk, hmf)

def shape.eq(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(Nu.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(hi, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}:
  (ehi, (hk, hf)) = hs
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}
  high.eq(k, f, k2, f2, hk, hf, hk2, hf2)

def shape.eq.ne_kind(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(Nu.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(k, k2) == False{} : Bool}) -> {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(hi, Wo.High(k2, f2)), U32.is_eq(k, k2) && U32.is_eq(f, f2), shape.eq(hi, k, f, k2, f2, hs, hk2, hf2)) : {_ == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(k, k2), False{}, hne) : {_ && U32.is_eq(f, f2) == False{} : Bool}
  {==}

def fit.ok(+ok: Bool, +w: Nt.Wd, h: {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h0)

def kind.pair.fits(q: Bk.Quan) -> {N.fits(Nu.n25(), U32.to_nat(Wo.Kind.pair(q))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt16(q: Bk.Quan) -> {U32.is_lt(Wo.Kind.pair(q), 16) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def arr.flags.fits(u: Bool) -> {N.fits(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))) == True{} : Bool}:
  match u:
    case True{}:
      {==}
    case False{}:
      {==}

def flat.code.lt24(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}:
  +h1 = K.and.l(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s) && U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), h)
  K.and.r(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s), U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), h1)

# Shared Few / Seven <-> N.fits bridges (used by both Wasm and Spirv linkers)
# ---------------------------------------------------------------------------

def Few(k: U32) -> Data:
  {U32.is_lt(k, 33554432) == True{} : Bool}

def Seven(f: U32) -> Data:
  {U32.is_lt(f, 128) == True{} : Bool}

def lt.one(+p: Nat, w: Word(1n+p), h: {Cmp.is_lt(Word.cmp(1n+p, w, WCon{True{}, Word.zero(p)})) == True{} : Bool}) -> {w == Word.zero(1n+p) : Word(1n+p)}:
  match w h:
    case WCon{+b, +t} h0:
      +q = lt.one.fin(b, Word.cmp(p, t, Word.zero(p)), U321.ge.zero(p, t), h0)
      W.con2.eq(p, b, False{}, t, Word.zero(p),
        K.p2.fst({b == False{} : Bool}, {Word.cmp(p, t, Word.zero(p)) == EQ{} : Cmp}, q),
        W.eq.word(p, t, Word.zero(p), K.p2.snd({b == False{} : Bool}, {Word.cmp(p, t, Word.zero(p)) == EQ{} : Cmp}, q)))

def few.pad(k: U32, h: Few(k)) -> {k == U32{Pad25(Sd.Word.low(Nu.n25(), 7n, H.bits(k)))} : U32}:
  match k:
    case U32{+w}:
      +lo = Sd.Word.low(Nu.n25(), 7n, w)
      +hi = Sd.Word.high(Nu.n25(), 7n, w)
      +ew = W.cat.eta(Nu.n25(), 7n, w)
      +h1 : {Cmp.is_lt(W.seq(Word.cmp(7n, hi, WCon{True{}, Word.zero(6n)}), Word.cmp(Nu.n25(), lo, Word.zero(Nu.n25())))) == True{} : Bool} =
        (%W.cmp.cat(Nu.n25(), 7n, lo, Word.zero(Nu.n25()), hi, WCon{True{}, Word.zero(6n)}) : {Cmp.is_lt(_) == True{} : Bool};
         (%Equal.sym(Word(Nu.n32()), W.cat(Nu.n25(), 7n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(Nu.n25(), 7n, Word.zero(Nu.n25()), WCon{True{}, Word.zero(6n)}))) == True{} : Bool}; h))
      %ew : {U32{_} == U32{Pad25(lo)} : U32}
      Equal.cong(Word(7n), U32, v => U32{W.cat(Nu.n25(), 7n, lo, v)}, hi, Word.zero(7n),
        lt.one(6n, hi, seq.lt.hi(Word.cmp(7n, hi, WCon{True{}, Word.zero(6n)}), Word.cmp(Nu.n25(), lo, Word.zero(Nu.n25())), U321.ge.zero(Nu.n25(), lo), h1)))

def seven.pad(f: U32, h: Seven(f)) -> {f == U32{Pad7(Sd.Word.low(7n, Nu.n25(), H.bits(f)))} : U32}:
  match f:
    case U32{+w}:
      +lo = Sd.Word.low(7n, Nu.n25(), w)
      +hi = Sd.Word.high(7n, Nu.n25(), w)
      +ew = W.cat.eta(7n, Nu.n25(), w)
      +h1 : {Cmp.is_lt(W.seq(Word.cmp(Nu.n25(), hi, WCon{True{}, Word.zero(Nu.n24())}), Word.cmp(7n, lo, Word.zero(7n)))) == True{} : Bool} =
        (%W.cmp.cat(7n, Nu.n25(), lo, Word.zero(7n), hi, WCon{True{}, Word.zero(Nu.n24())}) : {Cmp.is_lt(_) == True{} : Bool};
         (%Equal.sym(Word(Nu.n32()), W.cat(7n, Nu.n25(), lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(7n, Nu.n25(), Word.zero(7n), WCon{True{}, Word.zero(Nu.n24())}))) == True{} : Bool}; h))
      %ew : {U32{_} == U32{Pad7(lo)} : U32}
      Equal.cong(Word(Nu.n25()), U32, v => U32{W.cat(7n, Nu.n25(), lo, v)}, hi, Word.zero(Nu.n25()),
        lt.one(Nu.n24(), hi, seq.lt.hi(Word.cmp(Nu.n25(), hi, WCon{True{}, Word.zero(Nu.n24())}), Word.cmp(7n, lo, Word.zero(7n)), U321.ge.zero(7n, lo), h1)))

def few.to.fits25(+k: U32, h: Few(k)) -> {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}:
  %Equal.sym(U32, k, U32{Pad25(Sd.Word.low(Nu.n25(), 7n, H.bits(k)))}, few.pad(k, h)) : {N.fits(Nu.n25(), U32.to_nat(_)) == True{} : Bool}
  pad25.fits(Sd.Word.low(Nu.n25(), 7n, H.bits(k)))

def seven.to.fits7(+f: U32, h: Seven(f)) -> {N.fits(7n, U32.to_nat(f)) == True{} : Bool}:
  %Equal.sym(U32, f, U32{Pad7(Sd.Word.low(7n, Nu.n25(), H.bits(f)))}, seven.pad(f, h)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Sd.Word.low(7n, Nu.n25(), H.bits(f)))

def fits7.to.seven(+f: U32, +h: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> Seven(f):
  +wf = N.from(7n, U32.to_nat(f))
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, h)) : {U32.is_lt(_, 128) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), Pad7(wf), W.cat(7n, Nu.n25(), Word.zero(7n), WCon{True{}, Word.zero(Nu.n24())})),
    W.seq(Word.cmp(Nu.n25(), Word.zero(Nu.n25()), WCon{True{}, Word.zero(Nu.n24())}), Word.cmp(7n, wf, Word.zero(7n))),
    W.cmp.cat(7n, Nu.n25(), wf, Word.zero(7n), Word.zero(Nu.n25()), WCon{True{}, Word.zero(Nu.n24())})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# Shift, bit-extraction, comparison, and flag-mask theorems on Wo.High(k, f)
# --------------------------------------------------------------------------

def shrn7.cat7(wf: Word(7n), wk: Word(Nu.n25())) -> {U32.shrn(U32{Cat7(wf, wk)}, 7n) == U32{Pad25(wk)} : U32}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def bit4.cat7(wf: Word(7n), wk: Word(Nu.n25())) -> {U321.Bit(U32.shrn(U32{Cat7(wf, wk)}, 4n)) == U321.Bit(U32.shrn(U32{Pad7(wf)}, 4n)) : Bool}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def bit5.cat7(wf: Word(7n), wk: Word(Nu.n25())) -> {U321.Bit(U32.shrn(U32{Cat7(wf, wk)}, 5n)) == U321.Bit(U32.shrn(U32{Pad7(wf)}, 5n)) : Bool}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def bit6.cat7(wf: Word(7n), wk: Word(Nu.n25())) -> {U321.Bit(U32.shrn(U32{Cat7(wf, wk)}, 6n)) == U321.Bit(U32.shrn(U32{Pad7(wf)}, 6n)) : Bool}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.shrn7(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {U32.shrn(Wo.High(k, f), 7n) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {U32.shrn(_, 7n) == k : U32}
  %Equal.sym(U32, U32.shrn(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, 7n), U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, shrn7.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))) : {_ == k : U32}
  Equal.sym(U32, k, U32{Pad25(N.from(Nu.n25(), U32.to_nat(k)))}, u32.pad25(k, hk))

def high.bit4(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {U321.Bit(U32.shrn(Wo.High(k, f), 4n)) == U321.Bit(U32.shrn(f, 4n)) : Bool}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {U321.Bit(U32.shrn(_, 4n)) == U321.Bit(U32.shrn(f, 4n)) : Bool}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {U321.Bit(U32.shrn(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, 4n)) == U321.Bit(U32.shrn(_, 4n)) : Bool}
  bit4.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))

def high.bit5(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {U321.Bit(U32.shrn(Wo.High(k, f), 5n)) == U321.Bit(U32.shrn(f, 5n)) : Bool}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {U321.Bit(U32.shrn(_, 5n)) == U321.Bit(U32.shrn(f, 5n)) : Bool}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {U321.Bit(U32.shrn(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, 5n)) == U321.Bit(U32.shrn(_, 5n)) : Bool}
  bit5.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))

def high.bit6(+k: U32, +f: U32, +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {U321.Bit(U32.shrn(Wo.High(k, f), 6n)) == U321.Bit(U32.shrn(f, 6n)) : Bool}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {U321.Bit(U32.shrn(_, 6n)) == U321.Bit(U32.shrn(f, 6n)) : Bool}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {U321.Bit(U32.shrn(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))}, 6n)) == U321.Bit(U32.shrn(_, 6n)) : Bool}
  bit6.cat7(N.from(7n, U32.to_nat(f)), N.from(Nu.n25(), U32.to_nat(k)))

def cmp.cat7(+wf1: Word(7n), +wk1: Word(Nu.n25()), +wf2: Word(7n), +wk2: Word(Nu.n25())) ->
  {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(U32.cmp(U32{Pad25(wk1)}, U32{Pad25(wk2)}), U32.cmp(U32{Pad7(wf1)}, U32{Pad7(wf2)})) : Cmp}:
  %Equal.sym(Cmp, U32.cmp(U32{Pad25(wk1)}, U32{Pad25(wk2)}), Word.cmp(Nu.n25(), wk1, wk2), W.cmp.cat(Nu.n25(), 7n, wk1, wk2, Word.zero(7n), Word.zero(7n))) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(_, U32.cmp(U32{Pad7(wf1)}, U32{Pad7(wf2)})) : Cmp}
  %Equal.sym(Cmp, U32.cmp(U32{Pad7(wf1)}, U32{Pad7(wf2)}), Word.cmp(7n, wf1, wf2), W.cmp.cat(7n, Nu.n25(), wf1, wf2, Word.zero(Nu.n25()), Word.zero(Nu.n25()))) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(Word.cmp(Nu.n25(), wk1, wk2), _) : Cmp}
  W.cmp.cat(7n, Nu.n25(), wf1, wf2, wk1, wk2)

def high.cmp(+k1: U32, +f1: U32, +k2: U32, +f2: U32,
  +hk1: {N.fits(Nu.n25(), U32.to_nat(k1)) == True{} : Bool}, +hf1: {N.fits(7n, U32.to_nat(f1)) == True{} : Bool},
  +hk2: {N.fits(Nu.n25(), U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.cmp(Wo.High(k1, f1), Wo.High(k2, f2)) == W.seq(U32.cmp(k1, k2), U32.cmp(f1, f2)) : Cmp}:
  +wk1 = N.from(Nu.n25(), U32.to_nat(k1))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +wk2 = N.from(Nu.n25(), U32.to_nat(k2))
  +wf2 = N.from(7n, U32.to_nat(f2))
  %Equal.sym(U32, Wo.High(k1, f1), U32{Cat7(wf1, wk1)}, high.eq.cat(k1, f1, hk1, hf1)) : {U32.cmp(_, Wo.High(k2, f2)) == W.seq(U32.cmp(k1, k2), U32.cmp(f1, f2)) : Cmp}
  %Equal.sym(U32, Wo.High(k2, f2), U32{Cat7(wf2, wk2)}, high.eq.cat(k2, f2, hk2, hf2)) : {U32.cmp(U32{Cat7(wf1, wk1)}, _) == W.seq(U32.cmp(k1, k2), U32.cmp(f1, f2)) : Cmp}
  %Equal.sym(U32, k1, U32{Pad25(wk1)}, u32.pad25(k1, hk1)) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(U32.cmp(_, k2), U32.cmp(f1, f2)) : Cmp}
  %Equal.sym(U32, k2, U32{Pad25(wk2)}, u32.pad25(k2, hk2)) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(U32.cmp(U32{Pad25(wk1)}, _), U32.cmp(f1, f2)) : Cmp}
  %Equal.sym(U32, f1, U32{Pad7(wf1)}, u32.pad7(f1, hf1)) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(U32.cmp(U32{Pad25(wk1)}, U32{Pad25(wk2)}), U32.cmp(_, f2)) : Cmp}
  %Equal.sym(U32, f2, U32{Pad7(wf2)}, u32.pad7(f2, hf2)) : {U32.cmp(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == W.seq(U32.cmp(U32{Pad25(wk1)}, U32{Pad25(wk2)}), U32.cmp(U32{Pad7(wf1)}, _)) : Cmp}
  cmp.cat7(wf1, wk1, wf2, wk2)

def high.lt(+k: U32, +f: U32, +j: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hj: {N.fits(Nu.n25(), U32.to_nat(j)) == True{} : Bool}) -> {U32.is_lt(Wo.High(k, f), Wo.High(j, 0)) == U32.is_lt(k, j) : Bool}:
  %Equal.sym(Cmp, U32.cmp(Wo.High(k, f), Wo.High(j, 0)), W.seq(U32.cmp(k, j), U32.cmp(f, 0)), high.cmp(k, f, j, 0, hk, hf, hj, {==})) : {Cmp.is_lt(_) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, Cmp.is_lt(W.seq(U32.cmp(k, j), U32.cmp(f, 0))), U32.is_lt(k, j) || (U32.is_eq(k, j) && U32.is_lt(f, 0)), H.seq.lt(U32.cmp(k, j), U32.cmp(f, 0))) : {_ == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, U32.is_lt(f, 0), False{}, u32.lt.zero(f)) : {(U32.is_lt(k, j) || (U32.is_eq(k, j) && _)) == U32.is_lt(k, j) : Bool}
  %Equal.sym(Bool, U32.is_eq(k, j) && False{}, False{}, K.and.f(U32.is_eq(k, j))) : {(U32.is_lt(k, j) || _) == U32.is_lt(k, j) : Bool}
  K.or.f(U32.is_lt(k, j))

def word.or.ones(n: Nat, a: Word(n)) -> {Word.or(n, a, W.ones(n)) == W.ones(n) : Word(n)}:
  match n a:
    case 0n WNil{}: {==}
    case 1n++p WCon{+x, +t}: W.con2.eq(p, x || True{}, True{}, Word.or(p, t, W.ones(p)), W.ones(p), K.or.t(x), word.or.ones(p, t))

def or.pad7(+wf1: Word(7n), +wf2: Word(7n)) -> {U32.or(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == U32{Pad7(Word.or(7n, wf1, wf2))} : U32}:
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Pad7(wf1), Pad7(wf2)), Cat7(Word.or(7n, wf1, wf2), Word.or(Nu.n25(), Word.zero(Nu.n25()), Word.zero(Nu.n25()))), W.or.cat(7n, Nu.n25(), wf1, wf2, Word.zero(Nu.n25()), Word.zero(Nu.n25()))) : {U32{_} == U32{Pad7(Word.or(7n, wf1, wf2))} : U32}
  {==}

def fits7.and(+f: U32, +m: U32, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}, +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) -> {N.fits(7n, U32.to_nat(U32.and(f, m))) == True{} : Bool}:
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {N.fits(7n, U32.to_nat(U32.and(_, m))) == True{} : Bool}
  %Equal.sym(U32, m, U32{Pad7(wm)}, u32.pad7(m, hm)) : {N.fits(7n, U32.to_nat(U32.and(U32{Pad7(wf)}, _))) == True{} : Bool}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(Word.and(7n, wf, wm))}, and.pad7(wf, wm)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Word.and(7n, wf, wm))

def high.or.flags(+k: U32, +f: U32, +m: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) -> {U32.or(Wo.High(k, f), m) == Wo.High(k, U32.or(f, m)) : U32}:
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.or(_, m) == Wo.High(k, U32.or(f, m)) : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.or(U32{Cat7(wf, wk)}, m) == Wo.High(_, U32.or(f, m)) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.or(U32{Cat7(wf, wk)}, m) == Wo.High(U32{Pad25(wk)}, U32.or(_, m)) : U32}
  %Equal.sym(U32, m, U32{Pad7(wm)}, u32.pad7(m, hm)) : {U32.or(U32{Cat7(wf, wk)}, _) == Wo.High(U32{Pad25(wk)}, U32.or(U32{Pad7(wf)}, _)) : U32}
  %Equal.sym(U32, U32.or(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(Word.or(7n, wf, wm))}, or.pad7(wf, wm)) : {U32.or(U32{Cat7(wf, wk)}, U32{Pad7(wm)}) == Wo.High(U32{Pad25(wk)}, _) : U32}
  %Equal.sym(U32, Wo.High(U32{Pad25(wk)}, U32{Pad7(Word.or(7n, wf, wm))}), U32{Cat7(Word.or(7n, wf, wm), wk)}, high.cat7(wk, Word.or(7n, wf, wm))) : {U32.or(U32{Cat7(wf, wk)}, U32{Pad7(wm)}) == _ : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Cat7(wf, wk), Pad7(wm)), Cat7(Word.or(7n, wf, wm), Word.or(Nu.n25(), wk, Word.zero(Nu.n25()))), W.or.cat(7n, Nu.n25(), wf, wm, wk, Word.zero(Nu.n25()))) : {U32{_} == U32{Cat7(Word.or(7n, wf, wm), wk)} : U32}
  Equal.cong(Word(Nu.n25()), U32, v => U32{Cat7(Word.or(7n, wf, wm), v)}, Word.or(Nu.n25(), wk, Word.zero(Nu.n25())), wk, W.or.zero(Nu.n25(), wk))

def high.or.no_u(+k: U32, +f: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {U32.or(Wo.High(k, f), 4294967231) == U32.or(f, 4294967231) : U32}:
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +m = Sd.Word.low(7n, Nu.n25(), H.bits(4294967231))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.or(_, 4294967231) == U32.or(f, 4294967231) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.or(U32{Cat7(wf, wk)}, 4294967231) == U32.or(_, 4294967231) : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Cat7(wf, wk), Cat7(m, W.ones(Nu.n25()))), Cat7(Word.or(7n, wf, m), Word.or(Nu.n25(), wk, W.ones(Nu.n25()))), W.or.cat(7n, Nu.n25(), wf, m, wk, W.ones(Nu.n25()))) : {U32{_} == U32.or(U32{Pad7(wf)}, 4294967231) : U32}
  %Equal.sym(Word(Nu.n25()), Word.or(Nu.n25(), wk, W.ones(Nu.n25())), W.ones(Nu.n25()), word.or.ones(Nu.n25(), wk)) : {U32{Cat7(Word.or(7n, wf, m), _)} == U32.or(U32{Pad7(wf)}, 4294967231) : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), Pad7(wf), Cat7(m, W.ones(Nu.n25()))), Cat7(Word.or(7n, wf, m), Word.or(Nu.n25(), Word.zero(Nu.n25()), W.ones(Nu.n25()))), W.or.cat(7n, Nu.n25(), wf, m, Word.zero(Nu.n25()), W.ones(Nu.n25()))) : {U32{Cat7(Word.or(7n, wf, m), W.ones(Nu.n25()))} == U32{_} : U32}
  {==}

def high.clear.mask(+k: U32, +f: U32, +mf: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), Wo.High(33554431, mf)) == Wo.High(k, U32.and(f, mf)) : U32}:
  %Equal.sym(U32, U32.and(Wo.High(k, f), Wo.High(33554431, mf)), Wo.High(U32.and(k, 33554431), U32.and(f, mf)), high.and.mask(k, f, 33554431, mf, hk, hf, fits25.max(), hmf)) : {_ == Wo.High(k, U32.and(f, mf)) : U32}
  +wk = N.from(Nu.n25(), U32.to_nat(k))
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {Wo.High(U32.and(_, 33554431), U32.and(f, mf)) == Wo.High(_, U32.and(f, mf)) : U32}
  %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(W.ones(Nu.n25()))}), U32{Pad25(Word.and(Nu.n25(), wk, W.ones(Nu.n25())))}, and.pad25(wk, W.ones(Nu.n25()))) : {Wo.High(_, U32.and(f, mf)) == Wo.High(U32{Pad25(wk)}, U32.and(f, mf)) : U32}
  Equal.cong(Word(Nu.n25()), U32, v => Wo.High(U32{Pad25(v)}, U32.and(f, mf)), Word.and(Nu.n25(), wk, W.ones(Nu.n25())), wk, W.and.ones(Nu.n25(), wk))

def high.clear.data(+k: U32, +f: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), 4294967215) == Wo.High(k, U32.and(f, 47)) : U32}:
  high.clear.mask(k, f, 47, hk, hf, {==})

def high.clear.unique(+k: U32, +f: U32,
  +hk: {N.fits(Nu.n25(), U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), 4294967231) == Wo.High(k, U32.and(f, 63)) : U32}:
  high.clear.mask(k, f, 63, hk, hf, {==})

# Owned pointer flags (unifying Wasm Owned/Ptr.flags and Spirv Flags7)
# --------------------------------------------------------------------

def Owned(u: Bool, f: U32) -> U32:
  match u:
    case False{}: f
    case True{}: U32.or(64, f)

def owned.pad4(u: Bool, d: Bool, w: Word(4n)) ->
  {Owned(u, Bool.pick(U32, d, U32.or(48, U32{Pad4(w)}), U32.or(32, U32{Pad4(w)}))) == U32{Pad7(Flags7(w, d, u))} : U32}:
  match u d w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def ptr.flags.pick(d: Bool, +m: Nat) -> {Wo.Ptr.flags(d, m) == Bool.pick(U32, d, U32.or(48, U32.from_nat(m)), U32.or(32, U32.from_nat(m))) : U32}:
  match d:
    case False{}: {==}
    case True{}: {==}

def owned.eq.flags7(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) ->
  {Owned(u, Wo.Ptr.flags(d, m)) == U32{Pad7(Flags7(N.from(4n, m), d, u))} : U32}:
  +wm = N.from(4n, m)
  %Equal.sym(U32, Wo.Ptr.flags(d, m), Bool.pick(U32, d, U32.or(48, U32.from_nat(m)), U32.or(32, U32.from_nat(m))), ptr.flags.pick(d, m)) : {Owned(u, _) == U32{Pad7(Flags7(wm, d, u))} : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, nat.lt16.fits(m, hm))) :
    {Owned(u, Bool.pick(U32, d, U32.or(48, _), U32.or(32, _))) == U32{Pad7(Flags7(wm, d, u))} : U32}
  owned.pad4(u, d, wm)

def flags7.bit4(d: Bool, u: Bool, w: Word(4n)) -> {U321.Bit(U32.shrn(U32{Pad7(Flags7(w, d, u))}, 4n)) == d : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def flags7.bit5(d: Bool, u: Bool, w: Word(4n)) -> {U321.Bit(U32.shrn(U32{Pad7(Flags7(w, d, u))}, 5n)) == True{} : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def flags7.bit6(d: Bool, u: Bool, w: Word(4n)) -> {U321.Bit(U32.shrn(U32{Pad7(Flags7(w, d, u))}, 6n)) == u : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def pad7.w4(w: Word(4n)) -> {U32{Pad7(W.cat(4n, 3n, w, Word.zero(3n)))} == U32{Pad4(w)} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}: {==}

def flags7.and15(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Pad7(Flags7(w, d, u))}, 15) == U32{Pad4(w)} : U32}:
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, 15), U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, Word.zero(3n))))}, flags7.and.cat(w, d, u, W.ones(4n), Word.zero(3n))) : {_ == U32{Pad4(w)} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) : {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, Word.zero(3n))))} == U32{Pad4(w)} : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, Word.zero(3n)), Word.zero(3n), W.and.zero(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}})) : {U32{Pad7(W.cat(4n, 3n, w, _))} == U32{Pad4(w)} : U32}
  pad7.w4(w)

def w3.or16(d: Bool, u: Bool) -> {Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}) == WCon{True{}, WCon{True{}, WCon{u, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def flags7.or16(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.or(U32{Pad7(Flags7(w, d, u))}, 16) == U32{Pad7(Flags7(w, True{}, u))} : U32}:
  +m3 : Word(3n) = WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.or(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}), U32{Pad7(Word.or(7n, Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m3)))}, or.pad7(Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m3))) : {_ == U32{Pad7(Flags7(w, True{}, u))} : U32}
  %Equal.sym(Word(7n), Word.or(7n, Flags7(w, d, u), W.cat(4n, 3n, Word.zero(4n), m3)), W.cat(4n, 3n, Word.or(4n, w, Word.zero(4n)), Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)), W.or.cat(4n, 3n, w, Word.zero(4n), WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)) : {U32{Pad7(_)} == U32{Pad7(Flags7(w, True{}, u))} : U32}
  %Equal.sym(Word(4n), Word.or(4n, w, Word.zero(4n)), w, W.or.zero(4n, w)) : {U32{Pad7(W.cat(4n, 3n, _, Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == U32{Pad7(Flags7(w, True{}, u))} : U32}
  Equal.cong(Word(3n), U32, v => U32{Pad7(W.cat(4n, 3n, w, v))}, Word.or(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{True{}, WCon{True{}, WCon{u, WNil{}}}}, w3.or16(d, u))

def owned.fits7(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {N.fits(7n, U32.to_nat(Owned(u, Wo.Ptr.flags(d, m)))) == True{} : Bool}:
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(N.from(4n, m), d, u))}, owned.eq.flags7(u, d, m, hm)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Flags7(N.from(4n, m), d, u))

def owned.bit4(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Wo.Ptr.flags(d, m)), 4n)) == d : Bool}:
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(N.from(4n, m), d, u))}, owned.eq.flags7(u, d, m, hm)) : {U321.Bit(U32.shrn(_, 4n)) == d : Bool}
  flags7.bit4(d, u, N.from(4n, m))

def owned.bit5(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Wo.Ptr.flags(d, m)), 5n)) == True{} : Bool}:
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(N.from(4n, m), d, u))}, owned.eq.flags7(u, d, m, hm)) : {U321.Bit(U32.shrn(_, 5n)) == True{} : Bool}
  flags7.bit5(d, u, N.from(4n, m))

def owned.bit6(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U321.Bit(U32.shrn(Owned(u, Wo.Ptr.flags(d, m)), 6n)) == u : Bool}:
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(N.from(4n, m), d, u))}, owned.eq.flags7(u, d, m, hm)) : {U321.Bit(U32.shrn(_, 6n)) == u : Bool}
  flags7.bit6(d, u, N.from(4n, m))

def owned.and15(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.and(Owned(u, Wo.Ptr.flags(d, m)), 15) == U32.from_nat(m) : U32}:
  +wm = N.from(4n, m)
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(wm, d, u))}, owned.eq.flags7(u, d, m, hm)) : {U32.and(_, 15) == U32.from_nat(m) : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, nat.lt16.fits(m, hm))) : {U32.and(U32{Pad7(Flags7(wm, d, u))}, 15) == _ : U32}
  flags7.and15(d, u, wm)

def owned.and47(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.and(Owned(u, Wo.Ptr.flags(d, m)), 47) == U32.or(Wo.Flag.ptr(), U32.from_nat(m)) : U32}:
  +wm = N.from(4n, m)
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(wm, d, u))}, owned.eq.flags7(u, d, m, hm)) : {U32.and(_, 47) == U32.or(Wo.Flag.ptr(), U32.from_nat(m)) : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, nat.lt16.fits(m, hm))) : {U32.and(U32{Pad7(Flags7(wm, d, u))}, 47) == U32.or(32, _) : U32}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wm)}), U32{Pad7(Flags7(wm, False{}, False{}))}, or32.pad4(wm)) : {U32.and(U32{Pad7(Flags7(wm, d, u))}, 47) == _ : U32}
  flags7.and47(d, u, wm)

def owned.and63.ne16(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.is_eq(U32.and(Owned(u, Wo.Ptr.flags(d, m)), 63), 16) == False{} : Bool}:
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(N.from(4n, m), d, u))}, owned.eq.flags7(u, d, m, hm)) : {U32.is_eq(U32.and(_, 63), 16) == False{} : Bool}
  flags7.and63.ne16(d, u, N.from(4n, m))

def owned.or16(+u: Bool, +d: Bool, +m: Nat, +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> {U32.or(Owned(u, Wo.Ptr.flags(d, m)), 16) == Owned(u, Wo.Ptr.flags(True{}, m)) : U32}:
  +wm = N.from(4n, m)
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(d, m)), U32{Pad7(Flags7(wm, d, u))}, owned.eq.flags7(u, d, m, hm)) : {U32.or(_, 16) == Owned(u, Wo.Ptr.flags(True{}, m)) : U32}
  %Equal.sym(U32, Owned(u, Wo.Ptr.flags(True{}, m)), U32{Pad7(Flags7(wm, True{}, u))}, owned.eq.flags7(u, True{}, m, hm)) : {U32.or(U32{Pad7(Flags7(wm, d, u))}, 16) == _ : U32}
  flags7.or16(d, u, wm)

# Header, Word-kind, Num-kind, Flat-kind, Bool-word, and Nt.{Test,Op} helpers
# ---------------------------------------------------------------------------

def hdr.low6(x: U32) -> {U32.and(63, U32.or(15, U32.shln(x, 6n))) == 15 : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def hdr.ne.of(b: Bool, +m: Nat, +j: U32, hj: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}, e: {U32.is_eq(Wo.Kind.hdr(m), j) == b : Bool}) -> {b == False{} : Bool}:
  match b e:
    case False{} _: {==}
    case True{} +e0:
      +ej = U321.u32.eq(Wo.Kind.hdr(m), j, e0)
      +h15 : {U32.and(63, j) == 15 : U32} = (%ej : {U32.and(63, _) == 15 : U32}; hdr.low6(U32.from_nat(m)))
      %h15 : {U32.is_eq(_, 15) == False{} : Bool}
      hj

def hdr.ne.low(+m: Nat, +j: U32, hj: {U32.is_eq(U32.and(63, j), 15) == False{} : Bool}) -> {U32.is_eq(Wo.Kind.hdr(m), j) == False{} : Bool}:
  hdr.ne.of(U32.is_eq(Wo.Kind.hdr(m), j), m, j, hj, {==})

def word.kind.ne_lt18(+m: Nat, +j: U32, hm: {Nat.is_le(m, Nu.n32()) == True{} : Bool}, hj: {U32.is_lt(j, 18) == True{} : Bool}) -> {U32.is_eq(Wo.Kind.word(m), j) == False{} : Bool}:
  Q.eq.sym(j, Wo.Kind.word(m), False{}, Q.lt.ne(j, Wo.Kind.word(m), Q.lt.le.trans(j, 18, Wo.Kind.word(m), hj, word.kind.ge18(m, hm))))

def test.run.ok_out(c: Bool, -a: Maybe<&2, Bool>, -b: Bool, e: {Nt.Test.run.if(c, a) == Some{b} : Maybe<&2, Bool>}) -> K.P2({c == True{} : Bool}, {a == Some{b} : Maybe<&2, Bool>}):
  match c e:
    case True{} e0: ({==}, e0)
    case False{} e0: K.none.some(Bool, K.P2({False{} == True{} : Bool}, {a == Some{b} : Maybe<&2, Bool>}), b, e0)

def fit.some_ok(ok: Bool, -w: Nt.Wd, h: {Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(ok, w)) == True{} : Bool}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _: {==}
    case False{} h0: h0
