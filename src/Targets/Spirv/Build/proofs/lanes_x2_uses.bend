# X2: what the turns behind a call use
# ====================================
#
# Uses.law of ./lanes_x2_dispatch.bend from Next.law of ./lanes_solo_call.bend. That the program does not go wrong is right.runs of ./lanes_x2_legal.bend, and that it stays in its limit is LAW bound of ./lanes_x2_limit.bend. Next.law is no data, so there is one copy of it for each turn.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_bound.bend as Bo
import ./lanes_live.bend as V
import ./lanes_now.bend as N
import ./lanes_solo_call.bend as Ca
import ./lanes_x2.bend as X
import ./lanes_x2_dispatch.bend as Di
import ./lanes_x2_laws.bend as L
import ./lanes_x2_legal.bend as Le
import ./lanes_x2_limit.bend as Lt

def Copies(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+m:
      Ca.Next.law() & Copies(m)

def never(+z: X.Fixed, +s: Fl.Step, h: V.Right(N.Prog.blocks(X.Fixed.g(z)), s)) -> V.Never(N.Prog.blocks(X.Fixed.g(z)), s):
  match h:
    case Tuple{a, _}:
      a

def uses.of(n: Nat, +z: X.Fixed, +s: Fl.Step, ls: Copies(n), +l: L.Legal(z, s), +bd: Bo.Bound(X.Fixed.g(z), X.Fixed.x(z), s)) -> Ca.Uses(n, X.Fixed.g(z), X.Fixed.x(z), s):
  match n ls:
    case 0n _:
      Unit{}
    case 1n+(+m) Tuple{one, rest}:
      Tuple{(one, (never(z, s, Le.right.runs(z, s, l)), bd)), uses.of(m, z, s, rest, l, bd)}

# LAW: Uses.law of ./lanes_x2_dispatch.bend
def uses(copies: @+n: Nat -> Copies(n)) -> Di.Uses.law():
  +z => +s => +l => +n => uses.of(n, z, s, copies(n), l, Lt.bound()(z)(s)(l))
