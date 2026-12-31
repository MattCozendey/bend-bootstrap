# roles: the numbers in the functions of a role
# =============================================
#
# Those of its layout z and of its slots s have to fit in a word. Bend does not count up to them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../main.bend as Ma
import ../slots.bend as Ss
import ./valid_need.bend as N

def Fits(+n: Nat) -> Data:
  V.T(Nt.Nat.fits(n))

# where the mark of main can be
def Mark(+z: Rt.Layout) -> Nat:
  Nat.add(Rt.Layout.start(z), Ma.Work.words())

def Lay(+z: Rt.Layout) -> Data:
  K.P2(Fits(Rt.Layout.start(z)), K.P2(Fits(Mark(z)), K.P2(Fits(Rt.Layout.lim(z)), K.P2(Fits(Rt.Layout.spare(z)), K.P2(Fits(Rt.Layout.slack(z)),
    K.P2(Fits(Rt.Layout.old(z)), K.P2(Fits(Nat.add(Rt.Layout.slack(z), Rt.Layout.old(z))), Fits(Rt.Layout.input(z)))))))))

def Slo(+s: Ss.Slots) -> Data:
  K.P2(Fits(Ss.Slots.states(s)), K.P2(Fits(Ss.Slots.values(s)), Fits(Ss.Slots.most(s))))

def Fine(+z: Rt.Layout, +s: Ss.Slots) -> Data:
  K.P2(Lay(z), Slo(s))

def start(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.start(z)):
  match f:
    case Tuple{Tuple{x, _}, _}:
      x

def mark(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Mark(z)):
  match f:
    case Tuple{Tuple{_, Tuple{x, _}}, _}:
      x

def lim(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.lim(z)):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{x, _}}}, _}:
      x

def spare(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.spare(z)):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}, _}:
      x

def slack(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.slack(z)):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}, _}:
      x

def old(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.old(z)):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}, _}:
      x

def small(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Nat.add(Rt.Layout.slack(z), Rt.Layout.old(z))):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}, _}:
      x

def input(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Rt.Layout.input(z)):
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}}}}, _}:
      x

def states(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Ss.Slots.states(s)):
  match f:
    case Tuple{_, Tuple{x, _}}:
      x

def values(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Ss.Slots.values(s)):
  match f:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def most(-z: Rt.Layout, -s: Ss.Slots, f: Fine(z, s)) -> Fits(Ss.Slots.most(s)):
  match f:
    case Tuple{_, Tuple{_, Tuple{_, x}}}:
      x

# One function
# ------------

def bare(f: Nt.Fun, +d: Nat) -> Bool:
  match f:
    case Nt.Fun{_, n, c}:
      N.Ins.bare(c, n, d)

def asks(f: Nt.Fun) -> N.Asks():
  match f:
    case Nt.Fun{_, _, c}:
      N.Ins.asks(c)

def nums(f: Nt.Fun) -> Data:
  match f:
    case Nt.Fun{_, _, c}:
      N.Code.fits(c)

def few(f: Nt.Fun) -> Bool:
  match f:
    case Nt.Fun{_, n, _}:
      Nat.is_lt(n, Nt.Fun.limit())

def one(f: Nt.Fun, +d: Nat, +hs: N.Hints(), +ts: N.Sigs(), +fs: N.Funs(), +ds: N.Nats(), know: N.Know(ts, fs, ds), a: V.T(few(f)), b: V.T(bare(f, d)), c: {N.Picks(hs, ts) == asks(f) : N.Asks()}, e: V.T(N.Deeps(hs, ts, d)),
  g: nums(f)) -> N.Is(f, d, fs, ds):
  match f:
    case Nt.Fun{_, +n, +c0}:
      (a, N.code(c0, n, d, hs, ts, fs, ds, know, b, c, e, g))
