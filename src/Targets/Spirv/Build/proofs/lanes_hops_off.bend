# A word that a turn may read is none of those that may differ
# ============================================================
#
# For ./lanes_hops_ends.bend: LEMMA off. As ./lanes_follow_far.bend, for the words below 64 too: a turn reads none of the words of control that the lane and the model may have in two ways (Reads of ../../Machine/proofs/may.bend)

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/may.bend as My
import ../../Machine/proofs/host/serve.bend as Sr
import ./lanes_follow.bend as F
import ./lanes_follow_far.bend as Ff

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def low(b0: Bool, b1: Bool, b2: Bool, b3: Bool, b4: Bool, b5: Bool, +a: Bool, +b: Bool, h: Yes(My.Reads(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}))) -> Ff.Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, Word.zero(Nu.n26())}}}}}}}, a, b):
  match b0 b1 b2 b3 b4 b5:
    case False{} False{} False{} False{} False{} False{}:
      {==}
    case True{} False{} False{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} False{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} True{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} True{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} True{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} True{} False{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} False{} False{} True{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} False{} False{} True{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case False{} True{} False{} True{} False{} False{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{} False{} False{}:
      {==}
    case False{} True{} True{} True{} False{} False{}:
      {==}
    case True{} True{} True{} True{} False{} False{}:
      {==}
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
      K.ff(Ff.Off(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
    case True{} True{} False{} False{} False{} True{}:
      {==}
    case False{} False{} True{} False{} False{} True{}:
      {==}
    case True{} False{} True{} False{} False{} True{}:
      {==}
    case False{} True{} True{} False{} False{} True{}:
      K.ff(Ff.Off(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(Nu.n26())}}}}}}}, a, b), h)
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
      {==}
    case True{} True{} True{} True{} False{} True{}:
      {==}
    case False{} False{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} False{} True{} True{}:
      {==}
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

def by(z: Bool, +b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +w: Word(Nu.n26()), +a: Bool, +b: Bool, +e: {Sr.Zero(Nu.n26(), w) == z : Bool}, h: Yes(My.Reads(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}))) -> Ff.Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, w}}}}}}}, a, b):
  match z:
    case True{}:
      +q = {Equal.sym(Word(Nu.n26()), w, Word.zero(Nu.n26()), Sr.zero.is(Nu.n26(), w, e)) : {Word.zero(Nu.n26()) == w : Word(Nu.n26())}}
      %q : Ff.Off(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}}, a, b)
      low(b0, b1, b2, b3, b4, b5, a, b, (%Sr.zero.is(Nu.n26(), w, e) : Yes(My.Reads(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, _}}}}}}})); h))
    case False{}:
      Ff.high(b0, b1, b2, b3, b4, b5, w, a, b, e)

# LEMMA
def off(i: U32, +a: Bool, +b: Bool, h: Yes(My.Reads(i))) -> Ff.Off(i, a, b):
  match i h:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, +w}}}}}}} h:
      by(Sr.Zero(Nu.n26(), w), b0, b1, b2, b3, b4, b5, w, a, b, {==}, h)
