# The words that a turn may read and that may differ
# ==================================================
#
# For Turn.law of ./lanes_follow_way.bend. The words of the model are like those of the lane but for some (Free of ./lanes_follow.bend). Of those a
# turn may read at most four: how many pages there are (34, 38), and an answer that waits (4, 5). LEMMA open.
# The cases are all numbers below 64.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/host/serve.bend as Sr
import ../../Machine/proofs/host/may.bend as Hm
import ../../Machine/proofs/may_loose.bend as Ls
import ./lanes_follow.bend as F

def Which(+i: U32, +t: Bool) -> Bool:
  U32.is_eq(34, i) || (U32.is_eq(38, i) || (Bool.not(t) && (U32.is_eq(4, i) || U32.is_eq(5, i))))

def Fact(+i: U32, +t: Bool) -> Data:
  {(Bool.not(F.Free(i, False{}, t)) || (Bool.not(Ls.Reads(i)) || Which(i, t))) == True{} : Bool}

def low(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, t: Bool) -> Fact(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}, t):
  match b0 b1 b2 b3 b4 b5 t:
    case False{} False{} False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{} False{} False{}: {==}
    case True{} False{} False{} False{} False{} False{} True{}: {==}
    case True{} False{} False{} False{} False{} False{} False{}: {==}
    case False{} True{} False{} False{} False{} False{} True{}: {==}
    case False{} True{} False{} False{} False{} False{} False{}: {==}
    case True{} True{} False{} False{} False{} False{} True{}: {==}
    case True{} True{} False{} False{} False{} False{} False{}: {==}
    case False{} False{} True{} False{} False{} False{} True{}: {==}
    case False{} False{} True{} False{} False{} False{} False{}: {==}
    case True{} False{} True{} False{} False{} False{} True{}: {==}
    case True{} False{} True{} False{} False{} False{} False{}: {==}
    case False{} True{} True{} False{} False{} False{} True{}: {==}
    case False{} True{} True{} False{} False{} False{} False{}: {==}
    case True{} True{} True{} False{} False{} False{} True{}: {==}
    case True{} True{} True{} False{} False{} False{} False{}: {==}
    case False{} False{} False{} True{} False{} False{} True{}: {==}
    case False{} False{} False{} True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{} False{} False{} True{}: {==}
    case True{} False{} False{} True{} False{} False{} False{}: {==}
    case False{} True{} False{} True{} False{} False{} True{}: {==}
    case False{} True{} False{} True{} False{} False{} False{}: {==}
    case True{} True{} False{} True{} False{} False{} True{}: {==}
    case True{} True{} False{} True{} False{} False{} False{}: {==}
    case False{} False{} True{} True{} False{} False{} True{}: {==}
    case False{} False{} True{} True{} False{} False{} False{}: {==}
    case True{} False{} True{} True{} False{} False{} True{}: {==}
    case True{} False{} True{} True{} False{} False{} False{}: {==}
    case False{} True{} True{} True{} False{} False{} True{}: {==}
    case False{} True{} True{} True{} False{} False{} False{}: {==}
    case True{} True{} True{} True{} False{} False{} True{}: {==}
    case True{} True{} True{} True{} False{} False{} False{}: {==}
    case False{} False{} False{} False{} True{} False{} True{}: {==}
    case False{} False{} False{} False{} True{} False{} False{}: {==}
    case True{} False{} False{} False{} True{} False{} True{}: {==}
    case True{} False{} False{} False{} True{} False{} False{}: {==}
    case False{} True{} False{} False{} True{} False{} True{}: {==}
    case False{} True{} False{} False{} True{} False{} False{}: {==}
    case True{} True{} False{} False{} True{} False{} True{}: {==}
    case True{} True{} False{} False{} True{} False{} False{}: {==}
    case False{} False{} True{} False{} True{} False{} True{}: {==}
    case False{} False{} True{} False{} True{} False{} False{}: {==}
    case True{} False{} True{} False{} True{} False{} True{}: {==}
    case True{} False{} True{} False{} True{} False{} False{}: {==}
    case False{} True{} True{} False{} True{} False{} True{}: {==}
    case False{} True{} True{} False{} True{} False{} False{}: {==}
    case True{} True{} True{} False{} True{} False{} True{}: {==}
    case True{} True{} True{} False{} True{} False{} False{}: {==}
    case False{} False{} False{} True{} True{} False{} True{}: {==}
    case False{} False{} False{} True{} True{} False{} False{}: {==}
    case True{} False{} False{} True{} True{} False{} True{}: {==}
    case True{} False{} False{} True{} True{} False{} False{}: {==}
    case False{} True{} False{} True{} True{} False{} True{}: {==}
    case False{} True{} False{} True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{} True{} False{} True{}: {==}
    case True{} True{} False{} True{} True{} False{} False{}: {==}
    case False{} False{} True{} True{} True{} False{} True{}: {==}
    case False{} False{} True{} True{} True{} False{} False{}: {==}
    case True{} False{} True{} True{} True{} False{} True{}: {==}
    case True{} False{} True{} True{} True{} False{} False{}: {==}
    case False{} True{} True{} True{} True{} False{} True{}: {==}
    case False{} True{} True{} True{} True{} False{} False{}: {==}
    case True{} True{} True{} True{} True{} False{} True{}: {==}
    case True{} True{} True{} True{} True{} False{} False{}: {==}
    case False{} False{} False{} False{} False{} True{} True{}: {==}
    case False{} False{} False{} False{} False{} True{} False{}: {==}
    case True{} False{} False{} False{} False{} True{} True{}: {==}
    case True{} False{} False{} False{} False{} True{} False{}: {==}
    case False{} True{} False{} False{} False{} True{} True{}: {==}
    case False{} True{} False{} False{} False{} True{} False{}: {==}
    case True{} True{} False{} False{} False{} True{} True{}: {==}
    case True{} True{} False{} False{} False{} True{} False{}: {==}
    case False{} False{} True{} False{} False{} True{} True{}: {==}
    case False{} False{} True{} False{} False{} True{} False{}: {==}
    case True{} False{} True{} False{} False{} True{} True{}: {==}
    case True{} False{} True{} False{} False{} True{} False{}: {==}
    case False{} True{} True{} False{} False{} True{} True{}: {==}
    case False{} True{} True{} False{} False{} True{} False{}: {==}
    case True{} True{} True{} False{} False{} True{} True{}: {==}
    case True{} True{} True{} False{} False{} True{} False{}: {==}
    case False{} False{} False{} True{} False{} True{} True{}: {==}
    case False{} False{} False{} True{} False{} True{} False{}: {==}
    case True{} False{} False{} True{} False{} True{} True{}: {==}
    case True{} False{} False{} True{} False{} True{} False{}: {==}
    case False{} True{} False{} True{} False{} True{} True{}: {==}
    case False{} True{} False{} True{} False{} True{} False{}: {==}
    case True{} True{} False{} True{} False{} True{} True{}: {==}
    case True{} True{} False{} True{} False{} True{} False{}: {==}
    case False{} False{} True{} True{} False{} True{} True{}: {==}
    case False{} False{} True{} True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{} False{} True{} True{}: {==}
    case True{} False{} True{} True{} False{} True{} False{}: {==}
    case False{} True{} True{} True{} False{} True{} True{}: {==}
    case False{} True{} True{} True{} False{} True{} False{}: {==}
    case True{} True{} True{} True{} False{} True{} True{}: {==}
    case True{} True{} True{} True{} False{} True{} False{}: {==}
    case False{} False{} False{} False{} True{} True{} True{}: {==}
    case False{} False{} False{} False{} True{} True{} False{}: {==}
    case True{} False{} False{} False{} True{} True{} True{}: {==}
    case True{} False{} False{} False{} True{} True{} False{}: {==}
    case False{} True{} False{} False{} True{} True{} True{}: {==}
    case False{} True{} False{} False{} True{} True{} False{}: {==}
    case True{} True{} False{} False{} True{} True{} True{}: {==}
    case True{} True{} False{} False{} True{} True{} False{}: {==}
    case False{} False{} True{} False{} True{} True{} True{}: {==}
    case False{} False{} True{} False{} True{} True{} False{}: {==}
    case True{} False{} True{} False{} True{} True{} True{}: {==}
    case True{} False{} True{} False{} True{} True{} False{}: {==}
    case False{} True{} True{} False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{} True{} True{} False{}: {==}
    case True{} True{} True{} False{} True{} True{} True{}: {==}
    case True{} True{} True{} False{} True{} True{} False{}: {==}
    case False{} False{} False{} True{} True{} True{} True{}: {==}
    case False{} False{} False{} True{} True{} True{} False{}: {==}
    case True{} False{} False{} True{} True{} True{} True{}: {==}
    case True{} False{} False{} True{} True{} True{} False{}: {==}
    case False{} True{} False{} True{} True{} True{} True{}: {==}
    case False{} True{} False{} True{} True{} True{} False{}: {==}
    case True{} True{} False{} True{} True{} True{} True{}: {==}
    case True{} True{} False{} True{} True{} True{} False{}: {==}
    case False{} False{} True{} True{} True{} True{} True{}: {==}
    case False{} False{} True{} True{} True{} True{} False{}: {==}
    case True{} False{} True{} True{} True{} True{} True{}: {==}
    case True{} False{} True{} True{} True{} True{} False{}: {==}
    case False{} True{} True{} True{} True{} True{} True{}: {==}
    case False{} True{} True{} True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{} True{} True{} True{}: {==}
    case True{} True{} True{} True{} True{} True{} False{}: {==}

def High(+i: U32, +t: Bool) -> Data:
  {F.Free(i, False{}, t) == False{} : Bool}

def high(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +w: Word(Nu.n26()), +t: Bool, z: {Sr.Zero(Nu.n26(), w) == False{} : Bool}) -> High(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, t):
  match b0 b1 b2 b3 b4 b5:
    case False{} False{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} False{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} False{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} False{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} False{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} False{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} False{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case False{} True{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))
    case True{} True{} True{} True{} True{} True{}: Sr.lowest(Nu.n26(), x => High(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, x}}}}}}}, t), w, z, Hm.Cases.may(Nu.n26(), False{}))

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +w: Word(Nu.n26()), +t: Bool, +e: {Sr.Zero(Nu.n26(), w) == z : Bool}) -> Fact(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, t):
  match z:
    case True{}:
      %Equal.sym(Word(Nu.n26()), w, Word.zero(Nu.n26()), Sr.zero.is(Nu.n26(), w, e)) : Fact(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, t)
      low(b0, b1, b2, b3, b4, b5, t)
    case False{}:
      +i : U32 = U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}
      %Equal.sym(Bool, F.Free(i, False{}, t), False{}, high(b0, b1, b2, b3, b4, b5, w, t, e)) : {(Bool.not(_) || (Bool.not(Ls.Reads(i)) || Which(i, t))) == True{} : Bool}
      {==}

def fact(i: U32, +t: Bool) -> Fact(i, t):
  match i:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +w}}}}}}}:
      by(Sr.Zero(Nu.n26(), w), b0, b1, b2, b3, b4, b5, w, t, {==})

def pass(a: Bool, +b: Bool, +c: Bool, h: {(Bool.not(a) || (Bool.not(b) || c)) == True{} : Bool}, x: {a == True{} : Bool}, +y: {b == True{} : Bool}) -> {c == True{} : Bool}:
  match a:
    case True{}:
      (%y : {(Bool.not(_) || c) == True{} : Bool}; h)
    case False{}:
      K.ff({c == True{} : Bool}, x)

# LEMMA
def open(+i: U32, +t: Bool, f: {F.Free(i, False{}, t) == True{} : Bool}, +r: {Ls.Reads(i) == True{} : Bool}) -> {Which(i, t) == True{} : Bool}:
  pass(F.Free(i, False{}, t), Ls.Reads(i), Which(i, t), fact(i, t), f, r)
