import Base
import ../../../../Shared/proofs/kit.bend as K
import ./may_loose.bend as Ls
import ./together.bend as T

# The words of control that a turn at the depth 0 touches
# =======================================================
#
# The rule of ./may_loose.bend, but such a turn may write the words 64 and 65 too: a call at the depth 0 saves there where it comes back to. LEMMA loose: what each turn may touch, such a turn may touch.

def Writes(+two: U32, +i: U32) -> Bool:
  Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], i)) && (U32.is_lt(i, 128) || U32.is_lt(i, Ls.End(two)))

def Touch.may(+two: U32, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Ls.Reads.in(two, i)
    case T.Touch{True{}, b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Writes(two, i)

def Touches.may(+two: U32, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(two, t) && Touches.may(two, rest)

# a list with fewer words forbids less
def shorter(hs: List<&2, U32>, +ks: List<&2, U32>, +i: U32, h: Ls.Yes(Bool.not(Ls.Among(List.append(&2, U32, hs, ks), i)))) -> Ls.Yes(Bool.not(Ls.Among(hs, i))):
  match hs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Ls.drop.if(U32.is_eq(x, i), Ls.Among(List.append(&2, U32, rest, ks), i), Ls.Among(rest, i), h, g => shorter(rest, ks, i, g))

def loose.touch(+two: U32, t: T.Touch, h: Ls.Yes(Ls.Touch.may(two, t))) -> Ls.Yes(Touch.may(two, t)):
  match t h:
    case T.Touch{False{}, _, _} h0:
      h0
    case T.Touch{True{}, +b, +i} h0:
      Ls.by(Bool.not(U32.is_eq(b, 0)), Ls.Writes(two, i), Writes(two, i), +g => Ls.under(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], i)), Ls.Under(two, i), +g0 => shorter([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5], [64, 65], i, g0), g), h0)

# LEMMA
def loose(ts: T.Touches(), +two: U32, +h: Ls.Yes(Ls.Touches.may(two, ts))) -> Ls.Yes(Touches.may(two, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Touch.may(two, t), Touches.may(two, rest), loose.touch(two, t, K.and.l(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)), loose(rest, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)))
