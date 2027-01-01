import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/impl.bend as Sh
import ./together.bend as T
import ./may_loose.bend as Ls

# The words of control that the turns of a program touch, with its start
# ======================================================================
#
# As ./may_loose.bend, but such a turn may write the words 52 and 53 too, those of Wait.wide of ../group.bend: the start of the program writes them once (./may_start.bend), and no code of a function does.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Writes(+two: U32, +i: U32) -> Bool:
  Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i)) && Ls.Under(two, i)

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

def no.more(a: Bool, +b: Bool, +c: Bool, h: Yes(Bool.not(a || b)), f: Yes(Bool.not(b)) -> Yes(Bool.not(c))) -> Yes(Bool.not(a || c)):
  match a:
    case True{}:
      h
    case False{}:
      f(h)

def shorter(hs: List<&2, U32>, +ws: List<&2, U32>, +i: U32, h: Yes(Bool.not(Ls.Among(List.append(&2, U32, hs, ws), i)))) -> Yes(Bool.not(Ls.Among(hs, i))):
  match hs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      no.more(U32.is_eq(a, i), Ls.Among(List.append(&2, U32, rest, ws), i), Ls.Among(rest, i), h, g => shorter(rest, ws, i, g))

# What each turn of a function may touch, such a turn may touch
def wide.touch(+two: U32, t: T.Touch, h: Yes(Ls.Touch.may(two, t))) -> Yes(Touch.may(two, t)):
  match t h:
    case T.Touch{False{}, _, _} h0:
      h0
    case T.Touch{True{}, +b, +i} h0:
      Ls.by(Bool.not(U32.is_eq(b, 0)), Ls.Writes(two, i), Writes(two, i), +g => Ls.under(Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), Bool.not(Ls.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], i)), Ls.Under(two, i), +g0 => shorter([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], [52, 53, 40, 41, 54, 55, 5, 64, 65], i, g0), g), h0)

def wide(ts: T.Touches(), +two: U32, +h: Yes(Ls.Touches.may(two, ts))) -> Yes(Touches.may(two, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Touch.may(two, t), Touches.may(two, rest), wide.touch(two, t, K.and.l(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)), wide(rest, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), h)))
