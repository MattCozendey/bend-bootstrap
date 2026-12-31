import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

# A lane says a word a second time
# ================================
#
# Echo, at the start of a dispatch. A lane writes what it says of its work into the bank of the next dispatch, and keeps in At.echo that it has to say it in the other bank too. It can do so only when nobody reads
# this bank: a lane that was away for one dispatch waits one more. The areas: 0 the machine; 1 the links; 2 the record. b: the bank of this dispatch; c: the bank of the word that is still to be said.

# ec: what At.echo has; x: what the lane says; u0, u1: the word of the record in the two banks
def Words(+ec: A.Val, +x: U32, +u0: U32, +u1: U32) -> V.Cells():
  [V.Cell{1n, G.At.echo(), ec}, V.Cell{1n, U32.inc(G.At.echo()), A.Num{x}}, V.Cell{2n, 2, A.Num{u0}}, V.Cell{2n, 3, A.Num{u1}}]

def Areas(+links: Nat, +o: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}]

def Facts(+s: U32, +b: Bool) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}]

# At.echo, when the word of the bank c is still to be said, or none is
def Owes(m: Maybe<&2, Bool>) -> A.Val:
  match m:
    case Some{+c}:
      A.Ptr{2n, U32.add(2, Me.Bit(c))}
    case None{}:
      A.Num{0}

# whether the lane says it now
def Now(m: Maybe<&2, Bool>, +b: Bool) -> Bool:
  match m:
    case Some{c}:
      Bool.xor(c, b)
    case None{}:
      False{}

# x where the word of the bank c is said now
def Said(m: Maybe<&2, Bool>, c: Bool, +x: U32, +u: U32) -> U32:
  match m c:
    case Some{True{}} True{}:
      x
    case Some{False{}} False{}:
      x
    case _ _:
      u

def After(+m: Maybe<&2, Bool>, +b: Bool, +x: U32, +u0: U32, +u1: U32) -> R.State:
  R.State{Nil{}, Bool.pick(V.Cells(), Now(m, b), Words(A.Num{0}, x, Said(m, False{}, x, u0), Said(m, True{}, x, u1)), Words(Owes(m), x, u0, u1))}

# STATEMENT. i and j: any other word
def Echoes() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+m: Maybe<&2, Bool> -> @+x: U32 -> @+u0: U32 -> @+u1: U32 -> @+i: U32 -> @+j: U32 ->
    A.Areas.fine(Areas(links, o)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b), Areas(links, o)), vs) -> V.All(Words(Owes(m), x, u0, u1), Areas(links, o), s, bs) -> R.Miss(Words(Owes(m), x, u0, u1), Areas(links, o), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Echo()), l, 0, 0, vs, bs), After(m, b, x, u0, u1), vs, Facts(s, b), bs, Areas(links, o), s, i, j)

# nothing is still to be said. Then no record has a part in it. y: the word after At.echo
def Silent.words(+y: U32) -> V.Cells():
  [V.Cell{1n, G.At.echo(), A.Num{0}}, V.Cell{1n, U32.inc(G.At.echo()), A.Num{y}}]

def Silent.areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# STATEMENT. i and j: any other word
def Silent() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+y: U32 -> @+i: U32 -> @+j: U32 ->
    A.Areas.fine(Silent.areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b), Silent.areas(links)), vs) -> V.All(Silent.words(y), Silent.areas(links), s, bs) -> R.Miss(Silent.words(y), Silent.areas(links), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Echo()), l, 0, 0, vs, bs), R.State{Nil{}, Silent.words(y)}, vs, Facts(s, b), bs, Silent.areas(links), s, i, j)
