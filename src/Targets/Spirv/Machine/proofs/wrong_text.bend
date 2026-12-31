import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# A lane that comes to a jump with a wrong number of words
# ==========================================================
#
# Wrong, at the end of a dispatch. Such a jump writes 6 into the first word of the slice, which ends the program. A lane that does the work of an offer takes it back: the host does not hear of it, and the lane has failed
# (Fail 1). When the first lane does its own work, the 6 stays.
#
# The area: 0 the machine.

# end: the first word of the slice
def Words(+end: U32) -> V.Cells():
  [V.Cell{0n, 0, A.Num{end}}]

def Areas() -> A.Areas():
  [A.Area{True{}, 0n, 128}]

# aside: where the first lane has parked its place, or 0
def Facts(+s: U32, +me: U32, +aside: U32) -> V.Facts():
  [V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Aside(), A.Num{aside}}]

def Is.wrong(+me: U32, +aside: U32, +end: U32) -> Bool:
  U32.is_ne(U32.or(me, aside), 0) && U32.is_eq(end, 6)

# STATEMENTS. The lane has failed; i and j: any other word
def Wrongs() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 -> @+i: U32 -> @+j: U32 ->
    {Is.wrong(me, aside, end) == True{} : Bool} -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, aside), Areas()), vs) -> V.All(Words(end), Areas(), s, bs) -> R.Miss(Words(end), Areas(), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs), R.State{[V.Fact{G.Fail(), A.Num{1}}], Words(0)}, vs, Facts(s, me, aside), bs, Areas(), s, i, j)

# nothing changes
def Rights() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+aside: U32 -> @+end: U32 ->
    {Is.wrong(me, aside, end) == False{} : Bool} -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, aside), Areas()), vs) -> V.All(Words(end), Areas(), s, bs) ->
      {Me.Code.run(G.Group.slice(G.Wrong()), n, 0, 0, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}
