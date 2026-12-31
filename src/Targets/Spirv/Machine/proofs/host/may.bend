import Base
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../together.bend as T
import ../wait.bend as Wa
import ./model.bend as Md

# The words of control that the turns of a program touch
# ======================================================
#
# One fact for the two modules of a program with forks. The first module (../wait.bend) counts and asks in the words 1, 3 and 46 to 49 of control: a turn reads none of them, and
# writes none of them but the word 3, its request. And the lanes have their words behind the machine of the first one (../../../Build/proofs/lanes_first.bend): a turn writes none
# of the words from the end of the frames on. A turn may touch each word of the other buffers.

# the word after the frames of 16 calls, each with two frames of two / 2 words of 64 bits
def End(two: U32) -> U32:
  U32.add(128, U32.mul(two, 32))

def Touch.may(+two: U32, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, 0, +i}:
      Bool.not(Wa.Words.has(Wa.Asks(), i))
    case T.Touch{True{}, 0, +i}:
      Bool.not(Wa.Words.has(Wa.Asks.own(), i)) && U32.is_lt(i, End(two))
    case _:
      True{}

def Touches.may(+two: U32, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(two, t) && Touches.may(two, rest)

# the turn from the variables vs on, where the variable Two has the size of the frames
def Turn.may(+vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  Touches.may(Maybe.default(&2, U32, Me.At(U32, vs, Ma.Two(), 0), 0), T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m))

# the next step of c, when it is a turn
def Run.may(run: Maybe<&2, U32>, +vs: List<&2, U32>, +m: Mm.Buffers) -> Bool:
  match run:
    case Some{0}:
      True{}
    case Some{_}:
      Turn.may(vs, m)
    case None{}:
      True{}

def Cfg.may(c: Md.Cfg) -> Bool:
  match c:
    case Md.Cfg.on{+vs, +m, _, _}:
      Run.may(Me.At(U32, vs, 0, 0), vs, m)
    case _:
      True{}

# the first k steps from c on
def Steps.may(k: Nat, +c: Md.Cfg, +most: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Cfg.may(c) && Steps.may(p, Md.Step(c, most), most)
