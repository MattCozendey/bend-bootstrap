# A lane without work touches only its own words, and those that nobody writes
# ============================================================================
#
# The solver computes the tests of ./idle_known.bend on the text of each part of the shader, for each of the six classes of a lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/impl.bend as Sh
import ../group.bend as G
import ./lane_union.bend as Lu
import ./known.bend as Kn
import ./idle_known.bend as Ik
import ../../../../Shared/proofs/u32_group.bend as Gr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Start() -> Sh.Code:
  G.Group.slice(G.Group.start())

def Pass() -> Sh.Code:
  G.Group.slice(G.Group.pass())

# k: the class
def C(k: Nat) -> U32:
  Gr.U(k)

def Stage(asks: Bool) -> U32:
  Bool.pick(U32, asks, 1, 9)

def Ran.env() -> Kn.Env:
  Ik.End.env()

# THE FIRST PART, up to its last question
def start.fair(k: Nat, asks: Bool, new: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Fair(Start(), Ik.Start.env(C(k), new), Ik.Side(C(k), asks, new), Ik.Zones(C(k)))):
  match k asks new:
    case 0n False{} False{}:
      {==}
    case 0n False{} True{}:
      {==}
    case 0n True{} False{}:
      {==}
    case 0n True{} True{}:
      {==}
    case 1n False{} False{}:
      {==}
    case 1n False{} True{}:
      {==}
    case 1n True{} False{}:
      {==}
    case 1n True{} True{}:
      {==}
    case 2n False{} False{}:
      {==}
    case 2n False{} True{}:
      {==}
    case 2n True{} False{}:
      {==}
    case 2n True{} True{}:
      {==}
    case 3n False{} False{}:
      {==}
    case 3n False{} True{}:
      {==}
    case 3n True{} False{}:
      {==}
    case 3n True{} True{}:
      {==}
    case 4n False{} False{}:
      {==}
    case 4n False{} True{}:
      {==}
    case 4n True{} False{}:
      {==}
    case 4n True{} True{}:
      {==}
    case 5n False{} False{}:
      {==}
    case 5n False{} True{}:
      {==}
    case 5n True{} False{}:
      {==}
    case 5n True{} True{}:
      {==}
    case 6n++p +asks2 +new2:
      K.lt.zero(Yes(Ik.Fair(Start(), Ik.Start.env(C(6n+p), new2), Ik.Side(C(6n+p), asks2, new2), Ik.Zones(C(6n+p)))), p, h)

# and what it leaves
def start.under(k: Nat, asks: Bool, new: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Under(Start(), Ik.Start.env(C(k), new), Ik.Side(C(k), asks, new), Ik.Pass.env(Stage(asks), Ik.Num(0), []))):
  match k asks new:
    case 0n False{} False{}:
      {==}
    case 0n False{} True{}:
      {==}
    case 0n True{} False{}:
      {==}
    case 0n True{} True{}:
      {==}
    case 1n False{} False{}:
      {==}
    case 1n False{} True{}:
      {==}
    case 1n True{} False{}:
      {==}
    case 1n True{} True{}:
      {==}
    case 2n False{} False{}:
      {==}
    case 2n False{} True{}:
      {==}
    case 2n True{} False{}:
      {==}
    case 2n True{} True{}:
      {==}
    case 3n False{} False{}:
      {==}
    case 3n False{} True{}:
      {==}
    case 3n True{} False{}:
      {==}
    case 3n True{} True{}:
      {==}
    case 4n False{} False{}:
      {==}
    case 4n False{} True{}:
      {==}
    case 4n True{} False{}:
      {==}
    case 4n True{} True{}:
      {==}
    case 5n False{} False{}:
      {==}
    case 5n False{} True{}:
      {==}
    case 5n True{} False{}:
      {==}
    case 5n True{} True{}:
      {==}
    case 6n++p +asks2 +new2:
      K.lt.zero(Yes(Ik.Under(Start(), Ik.Start.env(C(6n+p), new2), Ik.Side(C(6n+p), asks2, new2), Ik.Pass.env(Stage(asks2), Ik.Num(0), []))), p, h)

# and how many boards it is about to look at
def reads.a(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(0n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def reads.b(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(1n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def reads.c(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(2n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def reads.d(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(3n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def reads.e(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(4n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def reads.f(new: Bool, few: Bool) -> Yes(Ik.Begin.known(C(5n), new, few)):
  match new few:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def start.reads(k: Nat, +new: Bool, +few: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Begin.known(C(k), new, few)):
  match k:
    case 0n:
      reads.a(new, few)
    case 1n:
      reads.b(new, few)
    case 2n:
      reads.c(new, few)
    case 3n:
      reads.d(new, few)
    case 4n:
      reads.e(new, few)
    case 5n:
      reads.f(new, few)
    case 6n++p:
      K.lt.zero(Yes(Ik.Begin.known(C(6n+p), new, few)), p, h)

# THE DECISION
def last.fair(k: Nat, asks: Bool, new: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Fair(Pass(), Ik.Last.env(), Ik.Side(C(k), asks, new), Ik.Zones(C(k)))):
  match k asks new:
    case 0n False{} False{}:
      {==}
    case 0n False{} True{}:
      {==}
    case 0n True{} False{}:
      {==}
    case 0n True{} True{}:
      {==}
    case 1n False{} False{}:
      {==}
    case 1n False{} True{}:
      {==}
    case 1n True{} False{}:
      {==}
    case 1n True{} True{}:
      {==}
    case 2n False{} False{}:
      {==}
    case 2n False{} True{}:
      {==}
    case 2n True{} False{}:
      {==}
    case 2n True{} True{}:
      {==}
    case 3n False{} False{}:
      {==}
    case 3n False{} True{}:
      {==}
    case 3n True{} False{}:
      {==}
    case 3n True{} True{}:
      {==}
    case 4n False{} False{}:
      {==}
    case 4n False{} True{}:
      {==}
    case 4n True{} False{}:
      {==}
    case 4n True{} True{}:
      {==}
    case 5n False{} False{}:
      {==}
    case 5n False{} True{}:
      {==}
    case 5n True{} False{}:
      {==}
    case 5n True{} True{}:
      {==}
    case 6n++p +asks2 +new2:
      K.lt.zero(Yes(Ik.Fair(Pass(), Ik.Last.env(), Ik.Side(C(6n+p), asks2, new2), Ik.Zones(C(6n+p)))), p, h)

# then it runs no more
def last.under(k: Nat, asks: Bool, new: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Under(Pass(), Ik.Last.env(), Ik.Side(C(k), asks, new), Ik.Done.env())):
  match k asks new:
    case 0n False{} False{}:
      {==}
    case 0n False{} True{}:
      {==}
    case 0n True{} False{}:
      {==}
    case 0n True{} True{}:
      {==}
    case 1n False{} False{}:
      {==}
    case 1n False{} True{}:
      {==}
    case 1n True{} False{}:
      {==}
    case 1n True{} True{}:
      {==}
    case 2n False{} False{}:
      {==}
    case 2n False{} True{}:
      {==}
    case 2n True{} False{}:
      {==}
    case 2n True{} True{}:
      {==}
    case 3n False{} False{}:
      {==}
    case 3n False{} True{}:
      {==}
    case 3n True{} False{}:
      {==}
    case 3n True{} True{}:
      {==}
    case 4n False{} False{}:
      {==}
    case 4n False{} True{}:
      {==}
    case 4n True{} False{}:
      {==}
    case 4n True{} True{}:
      {==}
    case 5n False{} False{}:
      {==}
    case 5n False{} True{}:
      {==}
    case 5n True{} False{}:
      {==}
    case 5n True{} True{}:
      {==}
    case 6n++p +asks2 +new2:
      K.lt.zero(Yes(Ik.Under(Pass(), Ik.Last.env(), Ik.Side(C(6n+p), asks2, new2), Ik.Done.env())), p, h)

# THE END
def end.fair(k: Nat, asks: Bool, new: Bool, +h: Yes(Nat.is_lt(k, 6n))) -> Yes(Ik.Fair(Lu.End(), Ik.End.env(), Ik.Side(C(k), asks, new), Ik.Zones(C(k)))):
  match k asks new:
    case 0n False{} False{}:
      {==}
    case 0n False{} True{}:
      {==}
    case 0n True{} False{}:
      {==}
    case 0n True{} True{}:
      {==}
    case 1n False{} False{}:
      {==}
    case 1n False{} True{}:
      {==}
    case 1n True{} False{}:
      {==}
    case 1n True{} True{}:
      {==}
    case 2n False{} False{}:
      {==}
    case 2n False{} True{}:
      {==}
    case 2n True{} False{}:
      {==}
    case 2n True{} True{}:
      {==}
    case 3n False{} False{}:
      {==}
    case 3n False{} True{}:
      {==}
    case 3n True{} False{}:
      {==}
    case 3n True{} True{}:
      {==}
    case 4n False{} False{}:
      {==}
    case 4n False{} True{}:
      {==}
    case 4n True{} False{}:
      {==}
    case 4n True{} True{}:
      {==}
    case 5n False{} False{}:
      {==}
    case 5n False{} True{}:
      {==}
    case 5n True{} False{}:
      {==}
    case 5n True{} True{}:
      {==}
    case 6n++p +asks2 +new2:
      K.lt.zero(Yes(Ik.Fair(Lu.End(), Ik.End.env(), Ik.Side(C(6n+p), asks2, new2), Ik.Zones(C(6n+p)))), p, h)

# A PASS over the boards of 8 lanes
def look.fair(s: Nat, +h: Yes(Nat.is_lt(s, 8n))) -> Yes(Ik.Fair(Pass(), Ik.Look.env(C(s)), Ik.Look.side(C(s)), Ik.Look.zones())):
  match s:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n++p:
      K.lt.zero(Yes(Ik.Fair(Pass(), Ik.Look.env(C(8n+p)), Ik.Look.side(C(8n+p)), Ik.Look.zones())), p, h)
