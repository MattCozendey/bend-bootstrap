# Target-agnostic proofs for Targets/shared/word.bend
# ====================================================
#
# Bit-splitting of Wo.High(kind, flags), kind-range disjointness, Flags7 bit algebra,
# Wo.Kind.word(m) bounds, Nt.Special.of specification, and HiShape extractors.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/eight.bend as Ei
import ../../../Shared/proofs/double.bend as Do
import ../../../Shared/proofs/u32_group.bend as Gr
import ../../../Program/impl.bend as Pg
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Nmp
import ../../../Compiler/Native/impl.bend as Nt
import ../word.bend as Wo

def Right7(x: U32) -> U32:
  U32{Sd.Word.shr_by(32n, 7n, H.bits(x))}

def u32.cmp.to(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+wa} U32{+wb}:
      Q.cmp.to(32n, wa, wb)

def Cat7(wf: Word(7n), wk: Word(25n)) -> Word(32n):
  W.cat(7n, 25n, wf, wk)

def Pad7(wf: Word(7n)) -> Word(32n):
  W.cat(7n, 25n, wf, Word.zero(25n))

def Pad25(wk: Word(25n)) -> Word(32n):
  W.cat(25n, 7n, wk, Word.zero(7n))

def Pad24(wk: Word(24n)) -> Word(32n):
  W.cat(24n, 8n, wk, Word.zero(8n))

def shl7.pad25(wk: Word(25n)) -> {U32.shln(U32{Pad25(wk)}, 7n) == U32{Cat7(Word.zero(7n), wk)} : U32}:
  match wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr7.cat7(wf: Word(7n), wk: Word(25n)) -> {Right7(U32{Cat7(wf, wk)}) == U32{Pad25(wk)} : U32}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.cat7(+wk: Word(25n), +wf: Word(7n)) -> {Wo.High(U32{Pad25(wk)}, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}:
  %Equal.sym(U32, U32.shln(U32{Pad25(wk)}, 7n), U32{Cat7(Word.zero(7n), wk)}, shl7.pad25(wk)) :
    {U32.or(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, Cat7(Word.zero(7n), wk), Pad7(wf)), Cat7(wf, wk),
    (%Equal.sym(Word(32n), Word.or(32n, Cat7(Word.zero(7n), wk), Cat7(wf, Word.zero(25n))),
       Cat7(Word.or(7n, Word.zero(7n), wf), Word.or(25n, wk, Word.zero(25n))),
       W.or.cat(7n, 25n, Word.zero(7n), wf, wk, Word.zero(25n))) : {_ == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), wf), wf, W.zero.or(7n, wf)) : {Cat7(_, Word.or(25n, wk, Word.zero(25n))) == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(25n), Word.or(25n, wk, Word.zero(25n)), wk, W.or.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)};
     {==}))

def u32.pad7(+x: U32, +h: {N.fits(7n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}:
  %U321.back(x) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad7(N.from(7n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), Pad7(N.from(7n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 7n, 25n, h)),
      W.pad.cat(7n, 25n, N.from(7n, U32.to_nat(x)))))

def u32.pad25(+x: U32, +h: {N.fits(25n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}:
  %U321.back(x) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad25(N.from(25n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), Pad25(N.from(25n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 25n, 7n, h)),
      W.pad.cat(25n, 7n, N.from(25n, U32.to_nat(x)))))

def high.eq.cat(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {Wo.High(k, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}:
  %Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)) : {Wo.High(_, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {Wo.High(U32{Pad25(N.from(25n, U32.to_nat(k)))}, _) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  high.cat7(N.from(25n, U32.to_nat(k)), N.from(7n, U32.to_nat(f)))

def high.kind(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {Right7(Wo.High(k, f)) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {Right7(_) == k : U32}
  Equal.trans(U32, Right7(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}), U32{Pad25(N.from(25n, U32.to_nat(k)))}, k,
    shr7.cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k))),
    Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)))

def and.cat7.eq(+wf1: Word(7n), +wk1: Word(25n), +wf2: Word(7n), +wk2: Word(25n)) ->
  {U32.and(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == U32{Cat7(Word.and(7n, wf1, wf2), Word.and(25n, wk1, wk2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Cat7(wf1, wk1), Cat7(wf2, wk2)),
    Cat7(Word.and(7n, wf1, wf2), Word.and(25n, wk1, wk2)),
    W.and.cat(7n, 25n, wf1, wf2, wk1, wk2))

def and.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.and(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == U32{Pad7(Word.and(7n, wf1, wf2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad7(wf1), Pad7(wf2)), Pad7(Word.and(7n, wf1, wf2)),
    (%Equal.sym(Word(32n), Word.and(32n, Pad7(wf1), Pad7(wf2)), Cat7(Word.and(7n, wf1, wf2), Word.and(25n, Word.zero(25n), Word.zero(25n))),
       W.and.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n))) : {_ == Pad7(Word.and(7n, wf1, wf2)) : Word(32n)};
     {==}))

def and.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.and(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == U32{Pad25(Word.and(25n, wk1, wk2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad25(wk1), Pad25(wk2)), Pad25(Word.and(25n, wk1, wk2)),
    (%Equal.sym(Word(32n), Word.and(32n, Pad25(wk1), Pad25(wk2)), W.cat(25n, 7n, Word.and(25n, wk1, wk2), Word.and(7n, Word.zero(7n), Word.zero(7n))),
       W.and.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n))) : {_ == Pad25(Word.and(25n, wk1, wk2)) : Word(32n)};
     {==}))

def high.and.flags(+k: U32, +f: U32, +m: U32,
  +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), m) == U32.and(f, m) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, m) == U32.and(f, m) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, m) == U32.and(_, m) : U32}
  %Equal.sym(U32, m, U32{Pad7(wm)}, u32.pad7(m, hm)) : {U32.and(U32{Cat7(wf, wk)}, _) == U32.and(U32{Pad7(wf)}, _) : U32}
  %Equal.sym(U32, U32.and(U32{Cat7(wf, wk)}, U32{Pad7(wm)}), U32{Cat7(Word.and(7n, wf, wm), Word.and(25n, wk, Word.zero(25n)))}, and.cat7.eq(wf, wk, wm, Word.zero(25n))) :
    {_ == U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(Word.and(7n, wf, wm))}, and.pad7(wf, wm)) :
    {U32{Cat7(Word.and(7n, wf, wm), Word.and(25n, wk, Word.zero(25n)))} == _ : U32}
  Equal.cong(Word(25n), U32, v => U32{Cat7(Word.and(7n, wf, wm), v)}, Word.and(25n, wk, Word.zero(25n)), Word.zero(25n), W.and.zero(25n, wk))

def high.and.mask(+k: U32, +f: U32, +mk: U32, +mf: U32,
  +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hmk: {N.fits(25n, U32.to_nat(mk)) == True{} : Bool},
  +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wmk = N.from(25n, U32.to_nat(mk))
  +wmf = N.from(7n, U32.to_nat(mf))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, Wo.High(mk, mf), U32{Cat7(wmf, wmk)}, high.eq.cat(mk, mf, hmk, hmf)) : {U32.and(U32{Cat7(wf, wk)}, _) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(_, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, mk, U32{Pad25(wmk)}, u32.pad25(mk, hmk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, _), U32.and(f, mf)) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(_, mf)) : U32}
  %Equal.sym(U32, mf, U32{Pad7(wmf)}, u32.pad7(mf, hmf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(U32{Pad7(wf)}, _)) : U32}
  %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32{Pad25(Word.and(25n, wk, wmk))}, and.pad25(wk, wmk)) :
    {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(_, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)})) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)}), U32{Pad7(Word.and(7n, wf, wmf))}, and.pad7(wf, wmf)) :
    {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, _) : U32}
  Equal.trans(U32, U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}), U32{Cat7(Word.and(7n, wf, wmf), Word.and(25n, wk, wmk))},
    Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, U32{Pad7(Word.and(7n, wf, wmf))}),
    and.cat7.eq(wf, wk, wmf, wmk),
    Equal.sym(U32, Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, U32{Pad7(Word.and(7n, wf, wmf))}),
      U32{Cat7(Word.and(7n, wf, wmf), Word.and(25n, wk, wmk))},
      high.cat7(Word.and(25n, wk, wmk), Word.and(7n, wf, wmf))))

def eq.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == Cmp.is_eq(Word.cmp(25n, wk1, wk2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Pad25(wk1), Pad25(wk2)), Word.cmp(25n, wk1, wk2),
    W.cmp.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n)))

def eq.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == Cmp.is_eq(Word.cmp(7n, wf1, wf2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Pad7(wf1), Pad7(wf2)), Word.cmp(7n, wf1, wf2),
    W.cmp.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n)))

def high.eq(+k1: U32, +f1: U32, +k2: U32, +f2: U32,
  +hk1: {N.fits(25n, U32.to_nat(k1)) == True{} : Bool},
  +hf1: {N.fits(7n, U32.to_nat(f1)) == True{} : Bool},
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(Wo.High(k1, f1), Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}:
  +wk1 = N.from(25n, U32.to_nat(k1))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +wk2 = N.from(25n, U32.to_nat(k2))
  +wf2 = N.from(7n, U32.to_nat(f2))
  %Equal.sym(U32, Wo.High(k1, f1), U32{Cat7(wf1, wk1)}, high.eq.cat(k1, f1, hk1, hf1)) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, Wo.High(k2, f2), U32{Cat7(wf2, wk2)}, high.eq.cat(k2, f2, hk2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, _) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k1, U32{Pad25(wk1)}, u32.pad25(k1, hk1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(_, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k2, U32{Pad25(wk2)}, u32.pad25(k2, hk2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, _) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, f1, U32{Pad7(wf1)}, u32.pad7(f1, hf1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(_, f2)) : Bool}
  %Equal.sym(U32, f2, U32{Pad7(wf2)}, u32.pad7(f2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(U32{Pad7(wf1)}, _)) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}), Cmp.is_eq(Word.cmp(25n, wk1, wk2)), eq.pad25(wk1, wk2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (_ && U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)})) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}), Cmp.is_eq(Word.cmp(7n, wf1, wf2)), eq.pad7(wf1, wf2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (Cmp.is_eq(Word.cmp(25n, wk1, wk2)) && _) : Bool}
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(32n, Cat7(wf1, wk1), Cat7(wf2, wk2))), Cmp.is_eq(W.seq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2))),
    Cmp.is_eq(Word.cmp(25n, wk1, wk2)) && Cmp.is_eq(Word.cmp(7n, wf1, wf2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Cat7(wf1, wk1), Cat7(wf2, wk2)), W.seq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2)),
      W.cmp.cat(7n, 25n, wf1, wf2, wk1, wk2)),
    H.seq.eq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2)))

def lt.one.fin(b: Bool, c: Cmp, +w: Word(7n), hge: {Cmp.is_ge(c) == True{} : Bool}, h: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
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

def lt.one8.of(+b: Bool, +t: Word(7n), p: K.P2({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp})) -> {WCon{b, t} == Word.zero(8n) : Word(8n)}:
  (eb, ec) = p
  W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec))

def lt.one8(w: Word(8n), h: {Cmp.is_lt(Word.cmp(8n, w, WCon{True{}, Word.zero(7n)})) == True{} : Bool}) -> {w == Word.zero(8n) : Word(8n)}:
  match w h:
    case WCon{+b, +t} h0:
      lt.one8.of(b, t, lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0))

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

def lt24.pad(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {x == U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(24n, 8n, w)
      +hi = Sd.Word.high(24n, 8n, w)
      +ew = W.cat.eta(24n, 8n, w)
      +h1 : {Cmp.is_lt(Word.cmp(32n, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool} =
        (%Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool}; h)
      +h2 : {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)))) == True{} : Bool} =
        (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool}; h1)
      +ehi = lt.one8(hi, seq.lt.hi(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)), U321.ge.zero(24n, lo), h2))
      Equal.cong(Word(32n), U32, v => U32{v}, w, Pad24(lo),
        Equal.trans(Word(32n), w, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, lo, Word.zero(8n)),
          Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew),
          Equal.cong(Word(8n), Word(32n), v => W.cat(24n, 8n, lo, v), hi, Word.zero(8n), ehi)))

def pad24.fits(+w: Word(24n)) -> {N.fits(24n, U32.to_nat(U32{Pad24(w)})) == True{} : Bool}:
  %W.pad.cat(24n, 8n, w) : {N.fits(24n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w)), N.to(24n, w), N.to.pad(24n, 8n, w)) : {N.fits(24n, _) == True{} : Bool}
  Do.fits.to(24n, w)

def lt24.fits(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(24n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))}, lt24.pad(x, h)) : {N.fits(24n, U32.to_nat(_)) == True{} : Bool}
  pad24.fits(Sd.Word.low(24n, 8n, H.bits(x)))

def fits24.fits25(+x: U32, h: {N.fits(24n, U32.to_nat(x)) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  N.fits.more(24n, 1n, U32.to_nat(x), h)

def lt24.fits25(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  fits24.fits25(x, lt24.fits(x, h))

def lt24.and.bit24(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {U32.and(x, 16777216) == 0 : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(x))
  %Equal.sym(U32, x, U32{Pad24(lo)}, lt24.pad(x, h)) : {U32.and(_, 16777216) == 0 : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, W.cat(24n, 8n, lo, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    Word.zero(32n),
    (%Equal.sym(Word(32n), Word.and(32n, W.cat(24n, 8n, lo, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
       W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)})),
       W.and.cat(24n, 8n, lo, Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {_ == Word.zero(32n) : Word(32n)};
     %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, Word.zero(8n)) == Word.zero(32n) : Word(32n)};
     {==}))

def arr.kind.cat(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) ->
  {U32.or(16777216, c) == U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, H.bits(c)), WCon{True{}, Word.zero(7n)})} : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, c, U32{Pad24(lo)}, lt24.pad(c, h)) : {U32.or(16777216, _) == U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, Word.zero(8n))),
    W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}),
    (%Equal.sym(Word(32n), Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, Word.zero(8n))),
       W.cat(24n, 8n, Word.or(24n, Word.zero(24n), lo), Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))),
       W.or.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {_ == W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) : Word(32n)};
     %Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), lo), lo, W.zero.or(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) : Word(32n)};
     {==}))

def cat24.to.pad25(lo: Word(24n)) ->
  {W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) == Pad25(W.cat(24n, 1n, lo, WCon{True{}, WNil{}})) : Word(32n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def pad25.fits(+w: Word(25n)) -> {N.fits(25n, U32.to_nat(U32{Pad25(w)})) == True{} : Bool}:
  %W.pad.cat(25n, 7n, w) : {N.fits(25n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(25n, 7n, w)), N.to(25n, w), N.to.pad(25n, 7n, w)) : {N.fits(25n, _) == True{} : Bool}
  Do.fits.to(25n, w)

def pad25.fits.eq(+x: U32, +w: Word(25n), e: {x == U32{Pad25(w)} : U32}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad25(w)}, e) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool}
  pad25.fits(w)

def fits25.max() -> {N.fits(25n, U32.to_nat(33554431)) == True{} : Bool}:
  pad25.fits.eq(33554431, W.ones(25n), {==})

def fits25.max_even() -> {N.fits(25n, U32.to_nat(33554430)) == True{} : Bool}:
  pad25.fits.eq(33554430, WCon{False{}, W.ones(24n)}, {==})

def fits25.bit24() -> {N.fits(25n, U32.to_nat(16777216)) == True{} : Bool}:
  pad25.fits.eq(16777216, W.cat(24n, 1n, Word.zero(24n), WCon{True{}, WNil{}}), {==})

def arr.kind.fits25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(U32.or(16777216, c))) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Word(32n), W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), Pad25(W.cat(24n, 1n, lo, WCon{True{}, WNil{}})), cat24.to.pad25(lo)) : {N.fits(25n, U32.to_nat(U32{_})) == True{} : Bool}
  pad25.fits(W.cat(24n, 1n, lo, WCon{True{}, WNil{}}))

def arr.kind.ge24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_le(16777216, U32.or(16777216, c)) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_le(16777216, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, Word.zero(24n), lo)),
    W.cmp.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(24n, Word.zero(24n), lo), Nat.cmp(0n, N.to(24n, lo)),
    Equal.trans(Cmp, Word.cmp(24n, Word.zero(24n), lo), Nat.cmp(N.to(24n, Word.zero(24n)), N.to(24n, lo)), Nat.cmp(0n, N.to(24n, lo)),
      Q.cmp.to(24n, Word.zero(24n), lo), Equal.cong(Nat, Cmp, v => Nat.cmp(v, N.to(24n, lo)), N.to(24n, Word.zero(24n)), 0n, N.to.zero(24n)))) : {Cmp.is_le(_) == True{} : Bool}
  K.le.of_zero(N.to(24n, lo))

def arr.kind.lt25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_lt(U32.or(16777216, c), 33554432) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{False{}, WCon{True{}, Word.zero(6n)}})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(24n, lo, Word.zero(24n))),
    W.cmp.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def arr.kind.and.bit24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.and(U32.or(16777216, c), 16777216) == 16777216 : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.and(_, 16777216) == 16777216 : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}),
    (%Equal.sym(Word(32n), Word.and(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
       W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})),
       W.and.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {_ == W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}) : Word(32n)};
     %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}) : Word(32n)};
     {==}))

def shl6.pad18(w: Word(18n)) ->
  {U32.shln(U32{W.cat(18n, 14n, w, Word.zero(14n))}, 6n) == U32{W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def cat6.to.pad24(a: Word(6n), b: Word(18n)) ->
  {W.cat(6n, 26n, a, W.cat(18n, 8n, b, Word.zero(8n))) == Pad24(W.cat(6n, 18n, a, b)) : Word(32n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}:
      match b:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
          {==}

def hdr.kind.cat(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) ->
  {U32.or(15, U32.shln(U32.from_nat(m), 6n)) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, N.from(18n, m), Word.zero(8n)))} : U32}:
  +w = N.from(18n, m)
  +ef : {U32.from_nat(m) == U32{W.cat(18n, 14n, w, Word.zero(14n))} : U32} =
    Equal.trans(U32, U32.from_nat(m), U32{N.from(32n, m)}, U32{W.cat(18n, 14n, w, Word.zero(14n))}, N.u32.from(m),
      Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, m), W.cat(18n, 14n, w, Word.zero(14n)),
        Equal.trans(Word(32n), N.from(32n, m), Sd.Word.pad(18n, 14n, w), W.cat(18n, 14n, w, Word.zero(14n)),
          Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, w), N.from(32n, m), N.pad(m, 18n, 14n, hm)),
          W.pad.cat(18n, 14n, w))))
  %Equal.sym(U32, U32.from_nat(m), U32{W.cat(18n, 14n, w, Word.zero(14n))}, ef) :
    {U32.or(15, U32.shln(_, 6n)) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(U32, U32.shln(U32{W.cat(18n, 14n, w, Word.zero(14n))}, 6n), U32{W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))}, shl6.pad18(w)) :
    {U32.or(15, _) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(26n)),
      W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))),
    W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))),
    (%Equal.sym(Word(32n), Word.or(32n, W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(26n)),
         W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))),
       W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.or(26n, Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n)))),
       W.or.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(6n), Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n)))) :
       {_ == W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))) : Word(32n)};
     %Equal.sym(Word(26n), Word.or(26n, Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n))), W.cat(18n, 8n, w, Word.zero(8n)), W.zero.or(26n, W.cat(18n, 8n, w, Word.zero(8n)))) :
       {W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, _) == W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))) : Word(32n)};
     {==}))

def hdr.kind.lt24(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) -> {U32.is_lt(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 16777216) == True{} : Bool}:
  +a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(18n, m)
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n)))}, hdr.kind.cat(m, hm)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Word(32n), W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n))), Pad24(W.cat(6n, 18n, a, w)), cat6.to.pad24(a, w)) : {U32.is_lt(U32{_}, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, W.cat(6n, 18n, a, w), Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(24n, W.cat(6n, 18n, a, w), Word.zero(24n))),
    W.cmp.cat(24n, 8n, W.cat(6n, 18n, a, w), Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def hdr.kind.ne13(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) -> {U32.is_eq(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 13) == False{} : Bool}:
  +a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +b : Word(6n) = WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(18n, m)
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n)))}, hdr.kind.cat(m, hm)) : {U32.is_eq(_, 13) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n))), W.cat(6n, 26n, b, Word.zero(26n))),
    W.seq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), Word.cmp(6n, a, b)),
    W.cmp.cat(6n, 26n, a, b, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n))) : {Cmp.is_eq(_) == False{} : Bool}
  Equal.trans(Bool, Cmp.is_eq(W.seq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), GT{})),
    Cmp.is_eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n))) && False{}, False{},
    H.seq.eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), GT{}),
    K.and.f(Cmp.is_eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)))))

def nat.lt.u32(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_lt(U32.cmp(a, b)), Cmp.is_lt(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), u32.cmp.to(a, b)), h)

def nat.le.u32(+a: U32, +b: U32, h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, Cmp.is_le(U32.cmp(a, b)), Cmp.is_le(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), u32.cmp.to(a, b)), h)

def u32.le.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_le(a, b) == True{} : Bool}, h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  nat.le.u32(a, c, K.le.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), Q.le.nat(a, b, h1), Q.le.nat(b, c, h2)))

def u32.lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  nat.le.u32(a, b, K.lt.weak(U32.to_nat(a), U32.to_nat(b), Q.lt.nat(a, b, h)))

def lt.one.fin0(n: Nat) -> {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(n, 0n))) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.one.fin1(n: Nat) -> {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(n, 0n))) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def u32.lt.one.eq(x: U32) -> {U32.is_lt(x, 1) == U32.is_eq(x, 0) : Bool}:
  match x:
    case U32{WCon{False{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      lt.one.fin0(N.to(31n, t))
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      lt.one.fin1(N.to(31n, t))

def sub.eq.zero.if(b: Bool, +k: U32, +a: U32, e: {U32.is_eq(k, a) == b : Bool}) -> {U32.is_eq(U32.sub(k, a), 0) == b : Bool}:
  match b e:
    case True{} e0:
      +eka = Q.eq.of(k, a, e0)
      %Equal.sym(U32, k, a, eka) : {U32.is_eq(U32.sub(_, a), 0) == True{} : Bool}
      +ea = U321.back(a)
      %ea : {U32.is_eq(U32.sub(_, _), 0) == True{} : Bool}
      %Equal.sym(U32, U32.from_nat(U32.to_nat(a)), U32{N.from(32n, U32.to_nat(a))}, N.u32.from(U32.to_nat(a))) :
        {U32.is_eq(U32.sub(_, _), 0) == True{} : Bool}
      %Equal.sym(Word(32n), Word.sub(32n, N.from(32n, U32.to_nat(a)), N.from(32n, U32.to_nat(a))), N.from(32n, 0n), N.sub(0n, U32.to_nat(a), 32n)) :
        {U32.is_eq(U32{_}, 0) == True{} : Bool}
      {==}
    case False{} e0:
      Q.sub.ne(k, a, e0)

def sub.eq.zero(+k: U32, +a: U32) -> {U32.is_eq(U32.sub(k, a), 0) == U32.is_eq(k, a) : Bool}:
  sub.eq.zero.if(U32.is_eq(k, a), k, a, {==})

def sub.lt.one(+k: U32, +a: U32) -> {U32.is_lt(U32.sub(k, a), 1) == U32.is_eq(k, a) : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, a), 1), U32.is_eq(U32.sub(k, a), 0), U32.is_eq(k, a),
    u32.lt.one.eq(U32.sub(k, a)), sub.eq.zero(k, a))

def nat.sub.le.self(+a: Nat, +k: Nat, hle: {Nat.is_le(a, k) == True{} : Bool}) -> {Nat.is_le(Nat.sub(k, a), k) == True{} : Bool}:
  %K.le.sub(a, k, hle) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  %K.add.comm(Nat.sub(k, a), a) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  K.le.add(Nat.sub(k, a), a)

def u32.sub.to_nat(+k: U32, +a: U32, +h: {U32.is_le(a, k) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(k, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}:
  +hle = Q.le.nat(a, k, h)
  +ek = Equal.trans(U32, k, U32.from_nat(U32.to_nat(k)), U32{N.from(32n, U32.to_nat(k))}, Equal.sym(U32, U32.from_nat(U32.to_nat(k)), k, U321.back(k)), N.u32.from(U32.to_nat(k)))
  +ea = Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), U32{N.from(32n, U32.to_nat(a))}, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, U321.back(a)), N.u32.from(U32.to_nat(a)))
  %Equal.sym(U32, k, U32{N.from(32n, U32.to_nat(k))}, ek) : {U32.to_nat(U32.sub(_, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(U32, a, U32{N.from(32n, U32.to_nat(a))}, ea) : {U32.to_nat(U32.sub(U32{N.from(32n, U32.to_nat(k))}, _)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(Word(32n), Word.sub(32n, N.from(32n, U32.to_nat(k)), N.from(32n, U32.to_nat(a))), N.from(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a))), N.sub.le(U32.to_nat(k), U32.to_nat(a), 32n, hle)) :
    {U32.to_nat(U32{_}) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  N.fits.eq(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a)), N.fits.le(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a)), U32.to_nat(k), nat.sub.le.self(U32.to_nat(a), U32.to_nat(k), hle), Do.fits.u32(k)))

def nat.sub.lt(a: Nat, k: Nat, d: Nat, h1: {Nat.is_le(a, k) == True{} : Bool}, h2: {Nat.is_lt(k, d) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(k, a), Nat.sub(d, a)) == True{} : Bool}:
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

def nat.sub.le(a: Nat, d: Nat, k: Nat, h1: {Nat.is_le(a, d) == True{} : Bool}, h2: {Nat.is_le(d, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(d, a), Nat.sub(k, a)) == True{} : Bool}:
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
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edb: {U32.sub(d, a) == b : U32},
  +hak: {U32.is_le(a, k) == True{} : Bool},
  +hkd: {U32.is_lt(k, d) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == True{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == True{} : Bool}
  nat.lt.u32(U32.sub(k, a), U32.sub(d, a),
    (%Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, hak)) :
       {Nat.is_lt(_, U32.to_nat(U32.sub(d, a))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) :
       {Nat.is_lt(Nat.sub(U32.to_nat(k), U32.to_nat(a)), _) == True{} : Bool};
     nat.sub.lt(U32.to_nat(a), U32.to_nat(k), U32.to_nat(d), Q.le.nat(a, k, hak), Q.lt.nat(k, d, hkd))))

def range.hi(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edb: {U32.sub(d, a) == b : U32},
  +hdk: {U32.is_le(d, k) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == False{} : Bool}
  +hak = u32.le.trans(a, d, k, had, hdk)
  Q.le.not(U32.sub(d, a), U32.sub(k, a),
    nat.le.u32(U32.sub(d, a), U32.sub(k, a),
      (%Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) :
         {Nat.is_le(_, U32.to_nat(U32.sub(k, a))) == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, hak)) :
         {Nat.is_le(Nat.sub(U32.to_nat(d), U32.to_nat(a)), _) == True{} : Bool};
       nat.sub.le(U32.to_nat(a), U32.to_nat(d), U32.to_nat(k), Q.le.nat(a, d, had), Q.le.nat(d, k, hdk)))))

def full.le(b: Bool) -> {Cmp.is_le(Bool.pick(Cmp, b, EQ{}, LT{})) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.le.max(+x: U32) -> {U32.is_le(x, 4294967295) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, W.ones(32n)), Bool.pick(Cmp, N.full(32n, w), EQ{}, LT{}), Q.lt.ones(32n, w)) : {Cmp.is_le(_) == True{} : Bool}
      full.le(N.full(32n, w))

def nat.sub.anti(x: Nat, y: Nat, m: Nat, h1: {Nat.is_le(x, y) == True{} : Bool}, h2: {Nat.is_le(y, m) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(m, y), Nat.sub(m, x)) == True{} : Bool}:
  match x y m h1 h2:
    case 0n 0n +m0 _ _:
      K.le.refl(Nat.sub(m0, 0n))
    case 0n 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 0n 1n++q 1n++r _ h20:
      %Equal.sym(Nat, Nat.sub(1n+r, 0n), 1n+r, K.sub.zero(1n+r)) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool}
      K.le.succ(Nat.sub(r, q), r,
        (%K.sub.zero(r) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool};
         nat.sub.anti(0n, q, r, K.le.of_zero(q), h20)))
    case 1n+p 0n m0 h10 _:
      K.ff({Nat.is_le(Nat.sub(m0, 0n), Nat.sub(m0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.anti(p, q, r, h10, h20)

def u32.sub.zero.a(+a: U32) -> {U32.sub(0, a) == U32.sub(4294967295, U32.sub(a, 1)) : U32}:
  Gr.eq([], [a],
    Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}},
    Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, {==})

def u32.sub.wrap.eq(+k: U32, +a: U32) -> {U32.sub(k, a) == U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)) : U32}:
  Gr.eq([], [k, a],
    Gr.G.s{Gr.G.v{0n}, Gr.G.v{1n}},
    Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.s{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{0n}}}, {==})

def nat.lt.le.pred(k: Nat, a: Nat, ha: {Nat.is_le(1n, a) == True{} : Bool}, hk: {Nat.is_lt(k, a) == True{} : Bool}) ->
  {Nat.is_le(k, Nat.sub(a, 1n)) == True{} : Bool}:
  match a ha hk:
    case 0n ha0 _:
      K.ff({Nat.is_le(k, 0n) == True{} : Bool}, ha0)
    case 1n++p _ hk0:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(k, _) == True{} : Bool}
      K.lt.le(k, 1n+p, hk0)

def range.lo(+k: U32, +a: U32, +b: U32,
  +ha: {U32.is_le(1, a) == True{} : Bool},
  +hb: {U32.is_le(b, U32.sub(0, a)) == True{} : Bool},
  +hka: {U32.is_lt(k, a) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  +ea1 = u32.sub.to_nat(a, 1, ha)
  +hka1_n : {Nat.is_le(U32.to_nat(k), U32.to_nat(U32.sub(a, 1))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(a, 1)), Nat.sub(U32.to_nat(a), 1n), ea1) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     nat.lt.le.pred(U32.to_nat(k), U32.to_nat(a), Q.le.nat(1, a, ha), Q.lt.nat(k, a, hka)))
  +hka1 = nat.le.u32(k, U32.sub(a, 1), hka1_n)
  +ed_n : {Nat.is_le(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(a, 1), k)), Nat.sub(U32.to_nat(U32.sub(a, 1)), U32.to_nat(k)), u32.sub.to_nat(U32.sub(a, 1), k, hka1)) :
      {Nat.is_le(_, U32.to_nat(U32.sub(a, 1))) == True{} : Bool};
     nat.sub.le.self(U32.to_nat(k), U32.to_nat(U32.sub(a, 1)), hka1_n))
  +h0a_le : {U32.is_le(U32.sub(0, a), U32.sub(k, a)) == True{} : Bool} =
    (%Equal.sym(U32, U32.sub(0, a), U32.sub(4294967295, U32.sub(a, 1)), u32.sub.zero.a(a)) : {U32.is_le(_, U32.sub(k, a)) == True{} : Bool};
     %Equal.sym(U32, U32.sub(k, a), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)), u32.sub.wrap.eq(k, a)) :
       {U32.is_le(U32.sub(4294967295, U32.sub(a, 1)), _) == True{} : Bool};
     nat.le.u32(U32.sub(4294967295, U32.sub(a, 1)), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)),
       (%Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, U32.sub(a, 1))), Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(a, 1))), u32.sub.to_nat(4294967295, U32.sub(a, 1), u32.le.max(U32.sub(a, 1)))) :
          {Nat.is_le(_, U32.to_nat(U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)))) == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, U32.sub(U32.sub(a, 1), k))), Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(U32.sub(a, 1), k))), u32.sub.to_nat(4294967295, U32.sub(U32.sub(a, 1), k), u32.le.max(U32.sub(U32.sub(a, 1), k)))) :
          {Nat.is_le(Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(a, 1))), _) == True{} : Bool};
        nat.sub.anti(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1)), U32.to_nat(4294967295), ed_n, Q.le.nat(U32.sub(a, 1), 4294967295, u32.le.max(U32.sub(a, 1)))))))
  Q.le.not(b, U32.sub(k, a), u32.le.trans(b, U32.sub(0, a), U32.sub(k, a), hb, h0a_le))

def full.ne.lt(b: Bool) -> {Bool.not(Cmp.is_eq(Bool.pick(Cmp, b, EQ{}, LT{}))) == Cmp.is_lt(Bool.pick(Cmp, b, EQ{}, LT{})) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.ne.max.lt(x: U32) -> {U32.is_ne(x, 4294967295) == U32.is_lt(x, 4294967295) : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, W.ones(32n)), Bool.pick(Cmp, N.full(32n, w), EQ{}, LT{}), Q.lt.ones(32n, w)) :
        {Bool.not(Cmp.is_eq(_)) == Cmp.is_lt(_) : Bool}
      full.ne.lt(N.full(32n, w))

def u32.lt.zero(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Q.le.not(0, x, nat.le.u32(0, x, K.le.of_zero(U32.to_nat(x))))

def sub1.eq.max(+x1: U32, h: {U32.is_eq(U32.sub(x1, 1), 4294967295) == True{} : Bool}) -> {x1 == 0 : U32}:
  +e1 = Q.eq.of(U32.sub(x1, 1), 4294967295, h)
  Equal.trans(U32, x1, U32.add(U32.sub(x1, 1), 1), 0,
    Gr.eq([], [x1], Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, {==}),
    Equal.cong(U32, U32, v => U32.add(v, 1), U32.sub(x1, 1), 4294967295, e1))

def sub1.ne.max.if(b: Bool, +x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}, e: {U32.is_eq(U32.sub(x1, 1), 4294967295) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} e0:
      +ex = sub1.eq.max(x1, e0)
      K.ft({False{} == True{} : Bool}, (%ex : {U32.is_eq(_, 0) == False{} : Bool}; h))

def sub1.ne.max(+x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}) -> {U32.is_ne(U32.sub(x1, 1), 4294967295) == True{} : Bool}:
  sub1.ne.max.if(U32.is_eq(U32.sub(x1, 1), 4294967295), x1, h, {==})

def fin.eq.same(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.eq.ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.eq.tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def bool.bit.mask(+w: Word(24n)) ->
  {U32.is_eq(U32.and(U32{Pad25(WCon{False{}, w})}, 33554430), 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}:
  +m : Word(25n) = WCon{False{}, W.ones(24n)}
  %Equal.sym(U32, U32.and(U32{Pad25(WCon{False{}, w})}, U32{Pad25(m)}), U32{Pad25(Word.and(25n, WCon{False{}, w}, m))}, and.pad25(WCon{False{}, w}, m)) :
    {U32.is_eq(_, 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}
  %Equal.sym(Word(24n), Word.and(24n, w, W.ones(24n)), w, W.and.ones(24n, w)) :
    {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}
  {==}

def bool.bit.mask1(+w: Word(24n)) ->
  {U32.is_eq(U32.and(U32{Pad25(WCon{True{}, w})}, 33554430), 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}:
  +m : Word(25n) = WCon{False{}, W.ones(24n)}
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(U32, U32.and(U32{Pad25(WCon{True{}, w})}, U32{Pad25(m)}), U32{Pad25(Word.and(25n, WCon{True{}, w}, m))}, and.pad25(WCon{True{}, w}, m)) :
    {U32.is_eq(_, 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Word(24n), Word.and(24n, w, W.ones(24n)), w, W.and.ones(24n, w)) :
    {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, w})}, U32{Pad25(WCon{False{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{False{}, k64})),
    eq.pad25(WCon{False{}, w}, WCon{False{}, k64})) :
    {_ == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, w})}, U32{Pad25(WCon{True{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, w}, WCon{True{}, k64})),
    eq.pad25(WCon{True{}, w}, WCon{True{}, k64})) :
    {Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{False{}, k64})) == _ : Bool}
  fin.eq.same(Word.cmp(24n, w, k64))

def bool.bit.ne0(+w: Word(24n)) -> {U32.is_eq(U32{Pad25(WCon{False{}, w})}, 65) == False{} : Bool}:
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, w})}, U32{Pad25(WCon{True{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{True{}, k64})),
    eq.pad25(WCon{False{}, w}, WCon{True{}, k64})) : {_ == False{} : Bool}
  fin.eq.ft(Word.cmp(24n, w, k64))

def bool.bit.ne1(+w: Word(24n)) -> {U32.is_eq(U32{Pad25(WCon{True{}, w})}, 64) == False{} : Bool}:
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, w})}, U32{Pad25(WCon{False{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, w}, WCon{False{}, k64})),
    eq.pad25(WCon{True{}, w}, WCon{False{}, k64})) : {_ == False{} : Bool}
  fin.eq.tf(Word.cmp(24n, w, k64))

def kind.bool.mask.of(wk: Word(25n)) ->
  {U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64) == (U32.is_eq(U32{Pad25(wk)}, 64) || U32.is_eq(U32{Pad25(wk)}, 65)) : Bool}:
  match wk:
    case WCon{False{}, +t}:
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 65), False{}, bool.bit.ne0(t)) :
        {U32.is_eq(U32.and(U32{Pad25(WCon{False{}, t})}, 33554430), 64) == (U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || _) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.and(U32{Pad25(WCon{False{}, t})}, 33554430), 64), U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64),
        U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || False{},
        bool.bit.mask(t), Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || False{}, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64), K.or.f(U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64))))
    case WCon{True{}, +t}:
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, t})}, 64), False{}, bool.bit.ne1(t)) :
        {U32.is_eq(U32.and(U32{Pad25(WCon{True{}, t})}, 33554430), 64) == (_ || U32.is_eq(U32{Pad25(WCon{True{}, t})}, 65)) : Bool}
      bool.bit.mask1(t)

def kind.bool.mask(+k: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}) ->
  {U32.is_eq(U32.and(k, 33554430), 64) == (U32.is_eq(k, 64) || U32.is_eq(k, 65)) : Bool}:
  +wk = N.from(25n, U32.to_nat(k))
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.is_eq(U32.and(_, 33554430), 64) == (U32.is_eq(_, 64) || U32.is_eq(_, 65)) : Bool}
  kind.bool.mask.of(wk)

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

def may.false.ne(+k: List<&2, Word(8n)>, +t: List<&2, Word(8n)>, hm: {Nt.Special.may(k) == False{} : Bool}, ht: {Nt.Special.may(t) == True{} : Bool}) ->
  {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Nmp.name.ne(k, t, ek => K.ff(Empty, Equal.trans(Bool, False{}, Nt.Special.may(t), True{},
    (%ek : {False{} == Nt.Special.may(_) : Bool}; Equal.sym(Bool, Nt.Special.may(k), False{}, hm)), ht)))

def same.false(+k: List<&2, Word(8n)>, +t: List<&2, Word(8n)>, e: {Nm.Name.same(k, t) == False{} : Bool}) -> {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Equal.trans(Bool, Sd.Name.is_eq(k, t), Nm.Name.same(k, t), False{},
    Equal.sym(Bool, Nm.Name.same(k, t), Sd.Name.is_eq(k, t), Nmp.same.is(k, t)), e)

def special.pick4(b4: Bool, +k: List<&2, Word(8n)>,
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  f2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
  f3: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool},
  e4: {Nm.Name.same(k, Nt.Name.u32()) == b4 : Bool}) ->
  SpecialIs(Nt.Special.if(b4, Nt.Special.u32{}, u => Nt.Special.none{}), k):
  match b4 e4:
    case True{} e40:
      Nmp.same.eq(k, Nt.Name.u32(), e40)
    case False{} e40:
      (f0, (f1, (f2, (f3, same.false(k, Nt.Name.u32(), e40)))))

def special.pick3(b3: Bool, +k: List<&2, Word(8n)>,
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  f2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
  e3: {Nm.Name.same(k, Pg.Program.name.wcon()) == b3 : Bool}) ->
  SpecialIs(Nt.Special.if(b3, Nt.Special.wcon{}, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u2 => Nt.Special.none{})), k):
  match b3 e3:
    case True{} e30:
      Nmp.same.eq(k, Pg.Program.name.wcon(), e30)
    case False{} e30:
      special.pick4(Nm.Name.same(k, Nt.Name.u32()), k, f0, f1, f2, same.false(k, Pg.Program.name.wcon(), e30), {==})

def special.pick2(b2: Bool, +k: List<&2, Word(8n)>,
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  e2: {Nm.Name.same(k, Pg.Program.name.wnil()) == b2 : Bool}) ->
  SpecialIs(Nt.Special.if(b2, Nt.Special.wnil{}, u => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u2 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u3 => Nt.Special.none{}))), k):
  match b2 e2:
    case True{} e20:
      Nmp.same.eq(k, Pg.Program.name.wnil(), e20)
    case False{} e20:
      special.pick3(Nm.Name.same(k, Pg.Program.name.wcon()), k, f0, f1, same.false(k, Pg.Program.name.wnil(), e20), {==})

def special.pick1(b1: Bool, +k: List<&2, Word(8n)>,
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  e1: {Nm.Name.same(k, Nt.Name.succ()) == b1 : Bool}) ->
  SpecialIs(Nt.Special.if(b1, Nt.Special.succ{}, u => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u2 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u3 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u4 => Nt.Special.none{})))), k):
  match b1 e1:
    case True{} e10:
      Nmp.same.eq(k, Nt.Name.succ(), e10)
    case False{} e10:
      special.pick2(Nm.Name.same(k, Pg.Program.name.wnil()), k, f0, same.false(k, Nt.Name.succ(), e10), {==})

def special.pick0(b0: Bool, +k: List<&2, Word(8n)>, e0: {Nm.Name.same(k, Nt.Name.zero()) == b0 : Bool}) ->
  SpecialIs(Nt.Special.if(b0, Nt.Special.zero{}, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.succ()), Nt.Special.succ{}, u2 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u3 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u4 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{}))))), k):
  match b0 e0:
    case True{} e00:
      Nmp.same.eq(k, Nt.Name.zero(), e00)
    case False{} e00:
      special.pick1(Nm.Name.same(k, Nt.Name.succ()), k, same.false(k, Nt.Name.zero(), e00), {==})

def special.pick.is(may: Bool, +k: List<&2, Word(8n)>, +hm: {Nt.Special.may(k) == may : Bool}) -> SpecialIs(Nt.Special.pick(may, k), k):
  match may hm:
    case False{} +hm0:
      (may.false.ne(k, Nt.Name.zero(), hm0, {==}),
       (may.false.ne(k, Nt.Name.succ(), hm0, {==}),
        (may.false.ne(k, Pg.Program.name.wnil(), hm0, {==}),
         (may.false.ne(k, Pg.Program.name.wcon(), hm0, {==}),
          may.false.ne(k, Nt.Name.u32(), hm0, {==})))))
    case True{} _:
      special.pick0(Nm.Name.same(k, Nt.Name.zero()), k, {==})

def special.of.is(+k: List<&2, Word(8n)>) -> SpecialIs(Nt.Special.of(k), k):
  special.pick.is(Nt.Special.may(k), k, {==})

def nat.fits.eq(+m: Nat) -> {Nt.Nat.fits(m) == N.fits(32n, m) : Bool}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {Nat.is_eq(U32.to_nat(_), m) == N.fits(32n, m) : Bool}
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

def nat.lt16.fits(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {N.fits(4n, m) == True{} : Bool}:
  match m h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n h0:
      K.ff({N.fits(4n, 16n) == True{} : Bool}, h0)
    case 17n+p h0:
      K.ff({N.fits(4n, 17n+p) == True{} : Bool}, h0)

def Pad4(w: Word(4n)) -> Word(32n):
  W.cat(4n, 28n, w, Word.zero(28n))

def u32.pad4(+m: Nat, +hm: {N.fits(4n, m) == True{} : Bool}) -> {U32.from_nat(m) == U32{Pad4(N.from(4n, m))} : U32}:
  Equal.trans(U32, U32.from_nat(m), U32{N.from(32n, m)}, U32{Pad4(N.from(4n, m))}, N.u32.from(m),
    Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, m), Pad4(N.from(4n, m)),
      Equal.trans(Word(32n), N.from(32n, m), Sd.Word.pad(4n, 28n, N.from(4n, m)), Pad4(N.from(4n, m)),
        Equal.sym(Word(32n), Sd.Word.pad(4n, 28n, N.from(4n, m)), N.from(32n, m), N.pad(m, 4n, 28n, hm)),
        W.pad.cat(4n, 28n, N.from(4n, m)))))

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

def pad7.fits(+w: Word(7n)) -> {N.fits(7n, U32.to_nat(U32{Pad7(w)})) == True{} : Bool}:
  %W.pad.cat(7n, 25n, w) : {N.fits(7n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(7n, 25n, w)), N.to(7n, w), N.to.pad(7n, 25n, w)) : {N.fits(7n, _) == True{} : Bool}
  Do.fits.to(7n, w)

def flags7.and.cat(+w: Word(4n), +d: Bool, +u: Bool, +m4: Word(4n), +m3: Word(3n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}) == U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}:
  Equal.trans(U32,
    U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}),
    U32{Pad7(Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)))},
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    and.pad7(Flags7(w, d, u), W.cat(4n, 3n, m4, m3)),
    Equal.cong(Word(7n), U32, v => U32{Pad7(v)},
      Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)),
      W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)),
      W.and.cat(4n, 3n, w, m4, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))

def w3.and.bit1(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}) == WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.and.bit0(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}) == WCon{d, WCon{False{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.and.bit2(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}) == WCon{False{}, WCon{False{}, WCon{u, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.eq16(d: Bool) ->
  {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}))}, 16) == d : Bool}:
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def w3.eq64(u: Bool) ->
  {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}))}, 64) == u : Bool}:
  match u:
    case False{}:
      {==}
    case True{}:
      {==}

def flags7.and32(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Pad7(Flags7(w, d, u))}, 32) == 32 : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {_ == 32 : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == 32 : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.and.bit1(d, u)) :
    {U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))} == 32 : U32}
  {==}

def flags7.and16(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 16), 16) == d : Bool}:
  +m3 : Word(3n) = WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 16) == d : Bool}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, 16) == d : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}, w3.and.bit0(d, u)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 16) == d : Bool}
  w3.eq16(d)

def flags7.and64(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 64), 64) == u : Bool}:
  +m3 : Word(3n) = WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 64) == u : Bool}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, 64) == u : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}, w3.and.bit2(d, u)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 64) == u : Bool}
  w3.eq64(u)

def flags7.and47(+d: Bool, +u: Bool, +w: Word(4n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, 47) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, W.ones(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, W.ones(4n), m3)) : {_ == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) :
    {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.and.bit1(d, u)) :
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

def or32.eq(+m: Nat, +p: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.or(32, U32.from_nat(m)), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}:
  +hm4 = nat.lt16.fits(m, hm)
  +hp4 = nat.lt16.fits(p, hp)
  +wm = N.from(4n, m)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, hm4)) : {U32.is_eq(U32.or(32, _), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(U32.or(32, U32{Pad4(wm)}), U32.or(32, _)) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wm)}), U32{Pad7(Flags7(wm, False{}, False{}))}, or32.pad4(wm)) :
    {U32.is_eq(_, U32.or(32, U32{Pad4(wp)})) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) :
    {U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, _) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, U32{Pad7(Flags7(wp, False{}, False{}))}),
    Cmp.is_eq(Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))),
    eq.pad7(Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))) : {_ == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, wm, wp)),
    W.cmp.cat(4n, 3n, wm, wp, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    {Cmp.is_eq(_) == Nat.is_eq(m, p) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(4n, wm, wp), Nat.cmp(m, p), Q.cmp(4n, m, p, hm4, hp4))

def or32.ne0(+p: Nat, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) -> {U32.is_eq(0, U32.or(32, U32.from_nat(p))) == False{} : Bool}:
  +hp4 = nat.lt16.fits(p, hp)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(0, U32.or(32, _)) == False{} : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : {U32.is_eq(0, _) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Word.zero(7n))}, U32{Pad7(Flags7(wp, False{}, False{}))}),
    Cmp.is_eq(Word.cmp(7n, Word.zero(7n), Flags7(wp, False{}, False{}))),
    eq.pad7(Word.zero(7n), Flags7(wp, False{}, False{}))) : {_ == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, W.cat(4n, 3n, Word.zero(4n), Word.zero(3n)), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, Word.zero(4n), wp)),
    W.cmp.cat(4n, 3n, Word.zero(4n), wp, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    {Cmp.is_eq(_) == False{} : Bool}
  {==}

def word.kind.nat(+m: Nat) -> {Wo.Kind.word(m) == U32.from_nat(Nat.add(18n, m)) : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.add(18, _) == U32.from_nat(Nat.add(18n, m)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, m)), U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) : {U32.add(18, U32{N.from(32n, m)}) == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, N.from(32n, 18n), N.from(32n, m)), N.from(32n, Nat.add(18n, m)), N.add(18n, m, 32n))

def word.kind.fits6(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {N.fits(6n, Nat.add(18n, m)) == True{} : Bool}:
  N.fits.le(6n, Nat.add(18n, m), 50n, K.le.mono(18n, m, 32n, hm), {==})

def word.kind.to_nat(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.to_nat(Wo.Kind.word(m)) == Nat.add(18n, m) : Nat}:
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(18n, m)), word.kind.nat(m)) : {U32.to_nat(_) == Nat.add(18n, m) : Nat}
  U321.to.from(Nat.add(18n, m), N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm)))

def word.kind.fits25(+m: Nat, +hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(Wo.Kind.word(m))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {N.fits(25n, _) == True{} : Bool}
  N.fits.more(6n, 19n, Nat.add(18n, m), word.kind.fits6(m, hm))

def word.kind.ge18(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(18, Wo.Kind.word(m)) == True{} : Bool}:
  nat.le.u32(18, Wo.Kind.word(m),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {Nat.is_le(18n, _) == True{} : Bool};
     K.le.add(18n, m)))

def word.kind.le50(+m: Nat, +hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(Wo.Kind.word(m), 50) == True{} : Bool}:
  nat.le.u32(Wo.Kind.word(m), 50,
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {Nat.is_le(_, 50n) == True{} : Bool};
     K.le.mono(18n, m, 32n, hm)))

def word.kind.lt64(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 64) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 64, word.kind.le50(m, hm), {==})

def word.kind.lt24(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 16777216) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, word.kind.le50(m, hm), {==})

def word.kind.ge19(+p: Nat, hp: {Nat.is_le(1n+p, 32n) == True{} : Bool}) -> {U32.is_le(19, Wo.Kind.word(1n+p)) == True{} : Bool}:
  nat.le.u32(19, Wo.Kind.word(1n+p),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(1n+p)), Nat.add(18n, 1n+p), word.kind.to_nat(1n+p, hp)) : {Nat.is_le(19n, _) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(18n, 1n+p), 19n+p, K.add.succ(18n, p)) : {Nat.is_le(19n, _) == True{} : Bool};
     K.le.add(19n, p)))

def word.kind.sub18(+m: Nat) -> {U32.sub(Wo.Kind.word(m), 18) == U32.from_nat(m) : U32}:
  Gr.eq([], [U32.from_nat(m)], Gr.G.s{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{18}}, Gr.G.v{0n}, {==})

def word.kind.eq(+m: Nat, +k: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}, hk: {Nat.is_le(k, 32n) == True{} : Bool}) ->
  {U32.is_eq(Wo.Kind.word(m), Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}:
  +em = word.kind.nat(m)
  +ek = word.kind.nat(k)
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(18n, m)), em) : {U32.is_eq(_, Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, Wo.Kind.word(k), U32.from_nat(Nat.add(18n, k)), ek) : {U32.is_eq(U32.from_nat(Nat.add(18n, m)), _) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, m)), U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) :
    {U32.is_eq(_, U32.from_nat(Nat.add(18n, k))) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, k)), U32{N.from(32n, Nat.add(18n, k))}, N.u32.from(Nat.add(18n, k))) :
    {U32.is_eq(U32{N.from(32n, Nat.add(18n, m))}, _) == Nat.is_eq(m, k) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, N.from(32n, Nat.add(18n, m)), N.from(32n, Nat.add(18n, k))), Nat.cmp(m, k),
    Q.cmp(32n, Nat.add(18n, m), Nat.add(18n, k),
      N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm)),
      N.fits.more(6n, 26n, Nat.add(18n, k), word.kind.fits6(k, hk))))

def shl.ne.max(u: U32) -> {U32.is_eq(U32.shl(u), 4294967295) == False{} : Bool}:
  match u:
    case U32{WCon{+b, +t}}:
      fin.eq.ft(Word.cmp(31n, Word.shl.put(31n, b, t), W.ones(31n)))

def HiShape(+hi: U32, +k: U32, +f: U32) -> Data:
  K.P2({hi == Wo.High(k, f) : U32},
    K.P2({N.fits(25n, U32.to_nat(k)) == True{} : Bool},
         {N.fits(7n, U32.to_nat(f)) == True{} : Bool}))

def shape.kind(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f)) -> {Right7(hi) == k : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {Right7(_) == k : U32}
  high.kind(k, f, hk, hf)

def shape.and.flags(+hi: U32, +k: U32, +f: U32, +m: U32, hs: HiShape(hi, k, f), +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(hi, m) == U32.and(f, m) : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, m) == U32.and(f, m) : U32}
  high.and.flags(k, f, m, hk, hf, hm)

def shape.and.mask(+hi: U32, +k: U32, +f: U32, +mk: U32, +mf: U32, hs: HiShape(hi, k, f),
  +hmk: {N.fits(25n, U32.to_nat(mk)) == True{} : Bool}, +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(hi, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  high.and.mask(k, f, mk, mf, hk, hf, hmk, hmf)

def shape.eq(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(hi, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}
  high.eq(k, f, k2, f2, hk, hf, hk2, hf2)

def shape.eq.ne_kind(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(k, k2) == False{} : Bool}) -> {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(hi, Wo.High(k2, f2)), U32.is_eq(k, k2) && U32.is_eq(f, f2), False{},
    shape.eq(hi, k, f, k2, f2, hs, hk2, hf2),
    (%Equal.sym(Bool, U32.is_eq(k, k2), False{}, hne) : {_ && U32.is_eq(f, f2) == False{} : Bool}; {==}))

def fit.ok(+ok: Bool, +w: Nt.Wd, h: {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h0)

def kind.pair.fits(q: Bk.Quan) -> {N.fits(25n, U32.to_nat(Wo.Kind.pair(q))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt24(q: Bk.Quan) -> {U32.is_lt(Wo.Kind.pair(q), 16777216) == True{} : Bool}:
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

def flat.code.lt24(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}:
  +h1 = K.and.l(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s) && U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), h)
  K.and.r(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s), U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), h1)
