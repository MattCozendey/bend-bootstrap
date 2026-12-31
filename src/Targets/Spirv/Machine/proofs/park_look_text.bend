import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# The first lane, away from its place, looks whether it goes back
# =================================================================
#
# Park.look. It counts the dispatches that it looked (At.idle). When the record that it waits for has a word for it, or the work of the lanes is to stop, or it looked too often, it begins the way back: Stage 11
# from the word 0 on. At.solo says that it goes back without a result, so it does the work itself.
#
# The areas: 0 the machine; 1 the links; 2 the record that it waits for.

# b: the bank that this dispatch reads; x: what the record says there; parked: where the parked place is
def Words(+b: Bool, +x: U32, +idle: U32, +solo: U32, +parked: U32) -> V.Cells():
  [V.Cell{1n, G.At.wait(), A.Ptr{2n, 0}}, V.Cell{1n, G.At.idle(), A.Num{idle}}, V.Cell{1n, G.At.solo(), A.Num{solo}}, V.Cell{1n, G.At.park(), A.Num{parked}}, V.Cell{2n, U32.add(2, Me.Bit(b)), A.Num{x}}]

def Areas(+links: Nat, +rec: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, rec, 12}]

def Facts(+s: U32, +b: Bool, +wish: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Wish(), A.Num{wish}}]

# whether the lane does not wait any more; idle: how often it looked, with this time
def Tired(+wish: U32, +idle: U32) -> U32:
  U32.or(wish, Me.Bit(U32.is_lt(G.Patience(), idle)))

def Is.back(+x: U32, +t: U32) -> Bool:
  U32.is_ne(U32.or(x, t), 0)

def Alone(+x: U32, +t: U32) -> U32:
  U32.and(Me.Bit(U32.is_eq(x, 0)), Me.Bit(U32.is_ne(t, 0)))

def Sets(back: Bool, +t: U32) -> V.Facts():
  match back:
    case True{}:
      [V.Fact{Ma.Run(), A.Num{1}}, V.Fact{G.CH(), A.Num{0}}, V.Fact{G.Stage(), A.Num{11}}, V.Fact{G.T(), A.Num{t}}]
    case False{}:
      [V.Fact{G.T(), A.Num{t}}]

def After(+b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32) -> R.State:
  +t = Tired(wish, idle)
  +q = Is.back(x, t)
  R.State{Sets(q, t), Words(b, x, idle, Bool.pick(U32, q, Alone(x, t), solo), parked)}

# STATEMENT. i and j: any other word
def Looks() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+rec: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+x: U32 -> @+wish: U32 -> @+idle: U32 -> @+solo: U32 -> @+parked: U32 -> @+i: U32 -> @+j: U32 ->
    A.Areas.fine(Areas(links, rec)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, wish), Areas(links, rec)), vs) -> V.All(Words(b, x, idle, solo, parked), Areas(links, rec), s, bs) -> R.Miss(Words(b, x, idle, solo, parked), Areas(links, rec), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), n, 0, 0, vs, bs), After(b, x, wish, U32.add(idle, 1), solo, parked), vs, Facts(s, b, wish), bs, Areas(links, rec), s, i, j)
