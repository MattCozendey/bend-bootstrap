import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/group.bend as G
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/fetch.bend as F
import ./frames.bend as Fr
import ./rel.bend as Re

# A lane at the depth 1
# =====================
#
# The control of a lane is one slice, and nothing is known of its caller. FACT floor: the frames below it are [Floor{}]. FACT room, big: its slice has the room of all
# frames, when the code says how long a frame is (the word 4 of the buffer 3), and more than the words of the host. two: the words of a frame (2 * top).

def floor(+n: Re.Nums, +top: Nat, +m: Mm.Buffers) -> Fr.Calls([Fr.Floor{}], n, top, m):
  (Unit{}, Unit{})

def depth() -> {Fr.Depth([Fr.Floor{}]) == 1n : Nat}:
  {==}

# the frames end where the links of the slice start
def ends(+top: Nat) -> Li.Le(Nat.double(Fr.Frame.end(top)), G.Slice.size(Nat.double(top))):
  +x = Nat.double(top)
  %Equal.sym(Nat, Nat.double(Fr.Frame.end(top)), Nat.add(Fr.Frame.end(top), Fr.Frame.end(top)), Q.twice(Fr.Frame.end(top))) : Li.Le(_, G.Slice.size(x))
  %Equal.sym(Nat, Nat.mul(32n, x), Nat.add(Nat.mul(16n, x), Nat.mul(16n, x)), Li.mul.add.l(16n, 16n, x)) : Li.Le(Nat.add(Fr.Frame.end(top), Fr.Frame.end(top)), Nat.add(128n, Nat.add(128n, _)))
  Li.le([Nat.mul(16n, x)], [], Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.k{128n}, Li.E.a{Li.E.v{0n}, Li.E.v{0n}}}}, Unit{}, {==})

def room(+m: Mm.Buffers, +top: Nat, sz: {W.Size(m, 0) == Some{Gr.U(G.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, f: {N.fits(Nms.n30(), G.Slice.size(Nat.double(top))) == True{} : Bool}, r4: F.At(m, 3, 4, U32.from_nat(Nat.double(top)))) -> Fr.Room(m, top):
  ((G.Slice.size(Nat.double(top)), (sz, (f, ends(top)))), r4)

def big(+m: Mm.Buffers, +top: Nat, sz: {W.Size(m, 0) == Some{Gr.U(G.Slice.size(Nat.double(top)))} : Maybe<&2, U32>}, f: {N.fits(Nms.n30(), G.Slice.size(Nat.double(top))) == True{} : Bool}) -> Lo.Big(m):
  +z = G.Slice.size(Nat.double(top))
  (Gr.U(z), (sz, Nu.lt.yes(127n, z, {==}, Nu.small(Nms.n30(), z, {==}, f), K.le.add(128n, G.Slice.links(Nat.double(top))))))
