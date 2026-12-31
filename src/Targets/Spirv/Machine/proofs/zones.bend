import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/proofs/alone.bend as Al
import ./together.bend as T
import ./together_order.bend as Or

# Lanes with zones of their own
# =============================
#
# A zone is a run of words of a buffer. When all that each lane touches is in its zones, and no zone in which a lane writes meets a zone of another
# lane, the lanes are apart (Apart of ./together_order.bend).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# n words from the word a of the buffer b on. w: whether its lanes may write them
type Zone is Data:
  Zone{w: Bool, b: U32, a: Nat, n: Nat}

def Zones() -> Data:
  List<&2, Zone>

def Zone.has(z: Zone, t: T.Touch) -> Bool:
  match z t:
    case Zone{w, b, +a, n} T.Touch{v, c, i}:
      +j = U32.to_nat(i)
      U32.is_eq(c, b) && ((Bool.not(v) || w) && (Nat.is_le(a, j) && Nat.is_lt(j, Nat.add(a, n))))

def Zones.have(zs: Zones(), +t: T.Touch) -> Bool:
  match zs:
    case Nil{}:
      False{}
    case Con{z, rest}:
      Zone.has(z, t) || Zones.have(rest, t)

# each touch of ts is in one of the zones
def Inside(ts: T.Touches(), +zs: Zones()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Yes(Zones.have(zs, t)), Inside(rest, zs))

# two zones of two lanes that never race: of two buffers, or both only read, or one ends before the other
def Zone.is_apart(x: Zone, y: Zone) -> Bool:
  match x y:
    case Zone{v, b, +a, n} Zone{w, c, +d, k}:
      Bool.not(U32.is_eq(b, c)) || ((Bool.not(v) && Bool.not(w)) || (Nat.is_le(Nat.add(a, n), d) || Nat.is_le(Nat.add(d, k), a)))

def Zone.are_apart(+x: Zone, ys: Zones()) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{y, rest}:
      Zone.is_apart(x, y) && Zone.are_apart(x, rest)

def Zones.are_apart(xs: Zones(), +ys: Zones()) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Zone.are_apart(x, ys) && Zones.are_apart(rest, ys)

# the zones of each lane, from the first one on
def All.apart.from(+xs: Zones(), yss: List<&2, Zones()>) -> Data:
  match yss:
    case Nil{}:
      Unit
    case Con{ys, rest}:
      K.P2(Yes(Zones.are_apart(xs, ys)), All.apart.from(xs, rest))

def All.apart(xss: List<&2, Zones()>) -> Data:
  match xss:
    case Nil{}:
      Unit
    case Con{+xs, +rest}:
      K.P2(All.apart.from(xs, rest), All.apart(rest))

def All.inside(tss: List<&2, T.Touches()>, xss: List<&2, Zones()>) -> Data:
  match tss xss:
    case Nil{} Nil{}:
      Unit
    case Con{ts, rest} Con{xs, more}:
      K.P2(Inside(ts, xs), All.inside(rest, more))
    case _ _:
      Empty

# TO PROVE: All.inside(tss, xss) and All.apart(xss) give Or.Apart(tss)
