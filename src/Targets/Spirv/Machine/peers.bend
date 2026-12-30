import Base
import ../Shader/impl.bend as Sh
import ./impl.bend as Ma

# Peers of a dispatch
# ===================
#
# A link joins lanes whose numbers differ in one bit. Prefer children
# in the tree that clears the highest bit, then any other idle neighbor.
# Both ends change the same bit of their clocks on each common turn.
# A busy neighbor does not prevent either lane doing its own work.

def Peer.parent_bit() -> U32:
  Ma.Vars.count()

def Peer.children() -> U32:
  U32.inc(Peer.parent_bit())

def Peer.clock() -> U32:
  U32.inc(Peer.children())

def Peer.links() -> U32:
  U32.inc(Peer.clock())

def Peer.vars() -> U32:
  U32.inc(Peer.links())

# Fill every bit below the highest one. Bind each intermediate once,
# since a shader expression for it would occur in both operands.
def Bits.spread(+i: U32, n: U32, d: Sh.Code) -> Sh.Code:
  Ma.Let(i, Ma.Join(Ma.V(i), Ma.Shr(Ma.V(i), n)), d)

def Bits.fill(+i: U32, x: Sh.Exp, d: Sh.Code) -> Sh.Code:
  Ma.Let(i, x, Bits.spread(i, 1, Bits.spread(i, 2, Bits.spread(i, 4, Bits.spread(i, 8, Bits.spread(i, 16, d))))))

def Peer.parent() -> Sh.Exp:
  Ma.Sub(Sh.Exp.lane{}, Ma.V(Peer.parent_bit()))

def Peer.first(+bits: Sh.Exp) -> Sh.Exp:
  Ma.And(bits, Ma.Sub(Ma.K(0), bits))

def Peer.free(busy: Sh.Exp) -> Sh.Exp:
  +available = Ma.And(Ma.V(Peer.links()), Ma.Xor(busy, Ma.K(U32.not(0))))
  +preferred = Ma.And(available, Ma.V(Peer.children()))
  Peer.first(Ma.Pick(preferred, preferred, available))

# The sender writes one bank and the receiver reads the other. The
# clock belongs to the link, so shrinking a dispatch does not leave a
# missing worker one turn behind when the dispatch grows again.
def Peer.read(bit: Sh.Exp) -> Sh.Exp:
  Ma.Ne(Ma.And(Ma.V(Peer.clock()), bit), Ma.K(0))

def Peer.write(bit: Sh.Exp) -> Sh.Exp:
  Ma.Xor(Peer.read(bit), Ma.K(1))

# Every active lane, even an idle one, does this once. width counts
# the participating lanes, a prefix of NumWorkgroups.x. slot is the
# address of this lane's private clock in the control buffer.
def Peer.begin(width: Sh.Exp, +slot: Sh.Exp, d: Sh.Code) -> Sh.Code:
  +p = Peer.parent_bit()
  +c = Peer.children()
  +v = Peer.clock()
  +last = Ma.Sub(Ma.Sub(width, Ma.K(1)), Sh.Exp.lane{})
  # Clearing a bit always fits. A zero bit may be set only up to last.
  +links = Peer.links()
  +advance = Ma.Xor(Ma.V(v), Ma.V(links))
  Bits.fill(p, Sh.Exp.lane{}, Bits.fill(c, last,
    Ma.Let(links, Ma.Join(Sh.Exp.lane{}, Ma.V(c)),
      Ma.Let(c, Ma.And(Ma.V(c), Ma.Xor(Ma.V(p), Ma.K(U32.not(0)))),
        Ma.Let(p, Ma.Xor(Ma.V(p), Ma.Shr(Ma.V(p), 1)),
          Ma.Let(v, Sh.Exp.at{0, slot}, Ma.Put(0, slot, advance, d)))))))

# Unlike independent sessions only control is sliced. Each lane gets
# the 28 leading qwords of Frames.qwords as well as Lane.stride. Its
# stack does not overlap the next lane's registers or clock.
def Peer.pitch() -> Sh.Exp:
  Ma.Add(Ma.K(128), Ma.Shl(Sh.Exp.at{3, Ma.K(4)}, 5))

def Peer.base() -> Sh.Exp:
  Ma.Mul(Sh.Exp.lane{}, Peer.pitch())

# Read the size of the actual buffer after a growth request. Even if
# it was refused the first lane can continue with boot or run alone.
def Peer.start(+vars: U32, d: Sh.Code) -> Sh.Code:
  +width = Ma.V(vars)
  +room = Ma.V(U32.inc(vars))
  +use = Ma.Pick(Ma.Lt(width, room), width, room)
  Ma.Let(U32.inc(vars), Ma.Div(room, Peer.pitch()),
    Ma.Let(vars, Ma.Pick(room, use, Ma.K(1)),
      Sh.Code.if{Ma.Lt(Sh.Exp.lane{}, width),
        Peer.begin(width, Ma.Add(Peer.base(), Ma.K(40)), d), Ma.End(), Ma.End()}))
