# The words that may differ, by their numbers
# ==========================================
#
# For ./lanes_like.bend. F.Free of ./lanes_follow.bend asks whether the program asked, and whether an answer waits, for the words 3, 4 and 5 alone (LEMMA free.any)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/may.bend as Hm
import ./lanes_follow.bend as F

# the word is the status, or a part of a question or of its answer
def Talk(+i: U32) -> Bool:
  U32.is_eq(i, 0) || (U32.is_eq(i, 3) || (U32.is_eq(i, 4) || U32.is_eq(i, 5)))

def Same(+i: U32, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Data:
  {F.Free(i, a, b) == F.Free(i, c, d) : Bool}

def low(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, h: {Talk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}) == False{} : Bool}) -> Same(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}, a, b, c, d):
  match b0 b1 b2 b3 b4 b5 h:
    case False{} False{} False{} False{} False{} False{} h: K.ft(Same(0, a, b, c, d), h)
    case True{} False{} False{} False{} False{} False{} _: {==}
    case False{} True{} False{} False{} False{} False{} _: {==}
    case True{} True{} False{} False{} False{} False{} h: K.ft(Same(3, a, b, c, d), h)
    case False{} False{} True{} False{} False{} False{} h: K.ft(Same(4, a, b, c, d), h)
    case True{} False{} True{} False{} False{} False{} h: K.ft(Same(5, a, b, c, d), h)
    case False{} True{} True{} False{} False{} False{} _: {==}
    case True{} True{} True{} False{} False{} False{} _: {==}
    case False{} False{} False{} True{} False{} False{} _: {==}
    case True{} False{} False{} True{} False{} False{} _: {==}
    case False{} True{} False{} True{} False{} False{} _: {==}
    case True{} True{} False{} True{} False{} False{} _: {==}
    case False{} False{} True{} True{} False{} False{} _: {==}
    case True{} False{} True{} True{} False{} False{} _: {==}
    case False{} True{} True{} True{} False{} False{} _: {==}
    case True{} True{} True{} True{} False{} False{} _: {==}
    case False{} False{} False{} False{} True{} False{} _: {==}
    case True{} False{} False{} False{} True{} False{} _: {==}
    case False{} True{} False{} False{} True{} False{} _: {==}
    case True{} True{} False{} False{} True{} False{} _: {==}
    case False{} False{} True{} False{} True{} False{} _: {==}
    case True{} False{} True{} False{} True{} False{} _: {==}
    case False{} True{} True{} False{} True{} False{} _: {==}
    case True{} True{} True{} False{} True{} False{} _: {==}
    case False{} False{} False{} True{} True{} False{} _: {==}
    case True{} False{} False{} True{} True{} False{} _: {==}
    case False{} True{} False{} True{} True{} False{} _: {==}
    case True{} True{} False{} True{} True{} False{} _: {==}
    case False{} False{} True{} True{} True{} False{} _: {==}
    case True{} False{} True{} True{} True{} False{} _: {==}
    case False{} True{} True{} True{} True{} False{} _: {==}
    case True{} True{} True{} True{} True{} False{} _: {==}
    case False{} False{} False{} False{} False{} True{} _: {==}
    case True{} False{} False{} False{} False{} True{} _: {==}
    case False{} True{} False{} False{} False{} True{} _: {==}
    case True{} True{} False{} False{} False{} True{} _: {==}
    case False{} False{} True{} False{} False{} True{} _: {==}
    case True{} False{} True{} False{} False{} True{} _: {==}
    case False{} True{} True{} False{} False{} True{} _: {==}
    case True{} True{} True{} False{} False{} True{} _: {==}
    case False{} False{} False{} True{} False{} True{} _: {==}
    case True{} False{} False{} True{} False{} True{} _: {==}
    case False{} True{} False{} True{} False{} True{} _: {==}
    case True{} True{} False{} True{} False{} True{} _: {==}
    case False{} False{} True{} True{} False{} True{} _: {==}
    case True{} False{} True{} True{} False{} True{} _: {==}
    case False{} True{} True{} True{} False{} True{} _: {==}
    case True{} True{} True{} True{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{} True{} _: {==}
    case True{} False{} False{} False{} True{} True{} _: {==}
    case False{} True{} False{} False{} True{} True{} _: {==}
    case True{} True{} False{} False{} True{} True{} _: {==}
    case False{} False{} True{} False{} True{} True{} _: {==}
    case True{} False{} True{} False{} True{} True{} _: {==}
    case False{} True{} True{} False{} True{} True{} _: {==}
    case True{} True{} True{} False{} True{} True{} _: {==}
    case False{} False{} False{} True{} True{} True{} _: {==}
    case True{} False{} False{} True{} True{} True{} _: {==}
    case False{} True{} False{} True{} True{} True{} _: {==}
    case True{} True{} False{} True{} True{} True{} _: {==}
    case False{} False{} True{} True{} True{} True{} _: {==}
    case True{} False{} True{} True{} True{} True{} _: {==}
    case False{} True{} True{} True{} True{} True{} _: {==}
    case True{} True{} True{} True{} True{} True{} _: {==}

def high(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +w: Word(Nu.n26()), +a: Bool, +b: Bool, +c: Bool, +d: Bool, z: {Sr.Zero(Nu.n26(), w) == False{} : Bool}) -> Same(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, a, b, c, d):
  match b0 b1 b2 b3 b4 b5:
    case False{} False{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => Same(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, a, b, c, d), w, z, Hm.Cases.may(Nu.n26(), False{}))

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +w: Word(Nu.n26()), +a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: {Sr.Zero(Nu.n26(), w) == z : Bool}, h: {Talk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}) == False{} : Bool}) -> Same(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, a, b, c, d):
  match z:
    case True{}:
      +q = {Equal.sym(Word(Nu.n26()), w, Word.zero(Nu.n26()), Sr.zero.is(Nu.n26(), w, e)) : {Word.zero(Nu.n26()) == w : Word(Nu.n26())}}
      %q : Same(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, a, b, c, d)
      low(b0, b1, b2, b3, b4, b5, a, b, c, d, (%Sr.zero.is(Nu.n26(), w, e) : {Talk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}) == False{} : Bool}; h))
    case False{}:
      high(b0, b1, b2, b3, b4, b5, w, a, b, c, d, e)

# LEMMA
def free.any(i: U32, +a: Bool, +b: Bool, +c: Bool, +d: Bool, h: {Talk(i) == False{} : Bool}) -> Same(i, a, b, c, d):
  match i h:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +w}}}}}}} h:
      by(Sr.Zero(Nu.n26(), w), b0, b1, b2, b3, b4, b5, w, a, b, c, d, {==}, h)
