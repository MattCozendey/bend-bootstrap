import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as S
import ../group.bend as G
import ./slice.bend as Sc
import ./slice_view.bend as Sv
import ./slice_zones.bend as Zn
import ./together.bend as T
import ./together_marks.bend as Ma
import ./lane_zones.bend as Lz
import ./zones.bend as Zo

# The premises of lane hold together
# ==================================
#
# A code that reads the program, and writes a word of its slice and one of the memory, on two lanes with slices of 8 words of control. Each lane has 8 words of the memory.

def Code(+at: U32) -> Sh.Code:
  Sh.Code.set{40, Sh.Exp.at{3, Sh.Exp.k{1}}, Sh.Code.put{0, Sh.Exp.k{2}, Sh.Exp.var{40}, Sh.Code.put{1, Sh.Exp.k{at}, Sh.Exp.k{7}, Sh.Code.end{}}}}

def Buffer(n: U32) -> Mm.Buffer:
  Mm.Buffer{n, Tr.Tree.none{}, Tr.Tree.none{}}

def Start() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Buffer(16)), 1, Buffer(16)), 2, Buffer(1)), 3, Buffer(4))

def Vs(start: U32) -> List<&2, U32>:
  Me.With(U32, S.Zeros(41n), G.Base(), 0, start)

def Heap(a: Nat) -> Zo.Zones():
  [Zo.Zone{True{}, 1, a, 8n}]

def V(+start: U32) -> Mm.Buffers:
  Sv.Of(Start(), start, 8n)

def Touched(+l: U32, +start: U32, +at: U32) -> T.Touches():
  T.Code.touches(G.Group.slice(Code(at)), l, 0, 0, Vs(start), Start())

def there() -> Sv.Words.there(8n, Start(), 0):
  ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), Unit{}))))))))

def there.two() -> Sv.Words.there(8n, Start(), 8):
  ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), ((0, {==}), Unit{}))))))))

def Buffers.of(x: Maybe<&2, Me.St>, m: Mm.Buffers) -> Mm.Buffers:
  match x:
    case None{}:
      m
    case Some{Me.St{_, bs}}:
      bs

# what the code leaves on the view
def Out(+start: U32, +at: U32) -> Mm.Buffers:
  Buffers.of(Me.Code.run(Code(at), 0, 0, 0, Vs(start), V(start)), Start())

def first() -> Zo.Inside(Touched(0, 0, 3), Zn.Zones(0, 8, 4, Heap(0n))):
  Lz.lane(Code(3), 0, 0, 0, 0, Vs(0), V(0), Start(), 0, 8n, 4, Vs(0), Out(0, 3), Heap(0n), {==}, {==}, {==}, {==}, {==}, Sv.view(Start(), 0, 8n, {==}, {==}, there()), {==}, {==}, {==}, ({==}, ({==}, ({==}, Unit{}))))

def second() -> Zo.Inside(Touched(1, 8, 11), Zn.Zones(8, 8, 4, Heap(8n))):
  Lz.lane(Code(11), 1, 0, 0, 0, Vs(8), V(8), Start(), 8, 8n, 4, Vs(8), Out(8, 11), Heap(8n), {==}, {==}, {==}, {==}, {==}, Sv.view(Start(), 8, 8n, {==}, {==}, there.two()), {==}, {==}, {==}, ({==}, ({==}, ({==}, Unit{}))))

# so the two lanes are apart
def holds() -> T.Touches.apart(Touched(0, 0, 3), Touched(1, 8, 11)):
  Zo.two(Touched(0, 0, 3), Touched(1, 8, 11), Zn.Zones(0, 8, 4, Heap(0n)), Zn.Zones(8, 8, 4, Heap(8n)), first(), second(), {==})
