# A word that a turn with the cells may touch is none of those that may differ
# ============================================================================
#
# For ./lanes_follow_bulk.bend: LEMMA outer. As ./lanes_follow_far.bend, for the words that Touch.may of ../../Machine/proofs/host/mark.bend lets such a turn touch. This file is made, one case for each number of six bits

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/may.bend as Hm
import ./lanes_follow.bend as F

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(+i: U32, +a: Bool, +b: Bool) -> Data:
  {F.Free(i, a, b) == False{} : Bool}

def May(+i: U32) -> Bool:
  U32.is_le(16, i) && Bool.not(My.Among([34, 38, 46, 47, 48, 49], i))

def low(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bool, +b: Bool, h: Yes(May(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}))) -> Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}, a, b):
  match b0 b1 b2 b3 b4 b5:
    case False{} False{} False{} False{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} False{} False{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} False{} False{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} False{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} True{} False{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} True{} False{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} True{} False{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} True{} False{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} False{} True{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} False{} True{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} False{} True{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} True{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} True{} True{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} True{} True{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} True{} True{} False{} False{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} True{} True{} False{} False{}:
      K.ff(Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} False{} False{} True{} False{}:
      {==}
    case True{} False{} False{} False{} True{} False{}:
      {==}
    case False{} True{} False{} False{} True{} False{}:
      {==}
    case True{} True{} False{} False{} True{} False{}:
      {==}
    case False{} False{} True{} False{} True{} False{}:
      {==}
    case True{} False{} True{} False{} True{} False{}:
      {==}
    case False{} True{} True{} False{} True{} False{}:
      {==}
    case True{} True{} True{} False{} True{} False{}:
      {==}
    case False{} False{} False{} True{} True{} False{}:
      {==}
    case True{} False{} False{} True{} True{} False{}:
      {==}
    case False{} True{} False{} True{} True{} False{}:
      {==}
    case True{} True{} False{} True{} True{} False{}:
      {==}
    case False{} False{} True{} True{} True{} False{}:
      {==}
    case True{} False{} True{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{} True{} False{}:
      {==}
    case False{} False{} False{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{} False{} True{}:
      {==}
    case False{} True{} False{} False{} False{} True{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} True{} False{} False{} True{}:
      {==}
    case False{} False{} False{} True{} False{} True{}:
      {==}
    case True{} False{} False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} True{} False{} True{}:
      {==}
    case True{} True{} False{} True{} False{} True{}:
      {==}
    case False{} False{} True{} True{} False{} True{}:
      {==}
    case True{} False{} True{} True{} False{} True{}:
      {==}
    case False{} True{} True{} True{} False{} True{}:
      K.ff(Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} True{} True{} False{} True{}:
      K.ff(Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} False{} False{} True{} True{}:
      K.ff(Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} False{} False{} True{} True{}:
      K.ff(Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} False{} False{} True{} True{}:
      {==}
    case True{} True{} False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{} True{} True{}:
      {==}
    case True{} False{} True{} False{} True{} True{}:
      {==}
    case False{} True{} True{} False{} True{} True{}:
      {==}
    case True{} True{} True{} False{} True{} True{}:
      {==}
    case False{} False{} False{} True{} True{} True{}:
      {==}
    case True{} False{} False{} True{} True{} True{}:
      {==}
    case False{} True{} False{} True{} True{} True{}:
      {==}
    case True{} True{} False{} True{} True{} True{}:
      {==}
    case False{} False{} True{} True{} True{} True{}:
      {==}
    case True{} False{} True{} True{} True{} True{}:
      {==}
    case False{} True{} True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} True{} True{} True{}:
      {==}

def high(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +w: Word(Nu.n26()), +a: Bool, +b: Bool, z: {Sr.Zero(Nu.n26(), w) == False{} : Bool}) -> Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, a, b):
  match b0 b1 b2 b3 b4 b5:
    case False{} False{} False{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} False{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} True{}:
      Sr.lowest(Nu.n26(), x => Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b), w, z, Hm.Cases.may(Nu.n26(), False{}))

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +w: Word(Nu.n26()), +a: Bool, +b: Bool, +e: {Sr.Zero(Nu.n26(), w) == z : Bool}, h: Yes(May(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}))) -> Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, a, b):
  match z:
    case True{}:
      +q = {Equal.sym(Word(Nu.n26()), w, Word.zero(Nu.n26()), Sr.zero.is(Nu.n26(), w, e)) : {Word.zero(Nu.n26()) == w : Word(Nu.n26())}}
      %q : Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, a, b)
      low(b0, b1, b2, b3, b4, b5, a, b, (%Sr.zero.is(Nu.n26(), w, e) : Yes(May(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}})); h))
    case False{}:
      high(b0, b1, b2, b3, b4, b5, w, a, b, e)

# LEMMA
def outer(i: U32, +a: Bool, +b: Bool, h: Yes(May(i))) -> Off(i, a, b):
  match i h:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +w}}}}}}} h:
      by(Sr.Zero(Nu.n26(), w), b0, b1, b2, b3, b4, b5, w, a, b, {==}, h)
