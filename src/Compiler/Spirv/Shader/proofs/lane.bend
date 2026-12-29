import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./meaning.bend as Me
import ./tree.bend as Tt

# The steps of a lane
# ===================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Le(a: Nat, b: Nat) -> Data:
  Yes(Nat.is_le(a, b))

# To the end
# ----------

# the buffers t are what is there, but for the marks
def End(bs: Mm.Buffers, t: Mm.Buffers) -> Data:
  {Mm.Buffers.settle(bs) == t : Mm.Buffers}

def After(s: Maybe<&2, Ln.Stepped>, go: Ln.Lane -> Mm.Buffers -> Data, t: Mm.Buffers) -> Data:
  match s:
    case None{}:
      Empty
    case Some{Ln.Stepped{None{}, bs}}:
      End(bs, t)
    case Some{Ln.Stepped{Some{l}, bs}}:
      go(l)(bs)

# the lane ends within k steps, and leaves the buffers t
def Goes(k: Nat, +c: Ln.Code, +t: Mm.Buffers, l: Ln.Lane, bs: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Empty
    case 1n+p:
      After(Ln.Lane.step(l, c, bs), m => ds => Goes(p, c, t, m, ds), t)

def goes.step(-k: Nat, -c: Ln.Code, -t: Mm.Buffers, -l: Ln.Lane, -bs: Mm.Buffers, -m: Ln.Lane, -ds: Mm.Buffers,
  h: {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, ds}} : Maybe<&2, Ln.Stepped>}, g: Goes(k, c, t, m, ds)) -> Goes(1n+k, c, t, l, bs):
  %Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, ds}}, h) : After(_, m => ds => Goes(k, c, t, m, ds), t)
  g
