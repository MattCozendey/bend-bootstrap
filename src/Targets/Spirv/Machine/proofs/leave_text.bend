import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
import ./adopt_text.bend as X
# A lane leaves its work
# ======================
#
# It waits for the result of its last entry, and nobody has it yet. It writes to the start of its free memory what another lane needs to go on in its place (./adopt_text.bend), and says so in the
# record of that entry. The areas: 0 the machine; 1 the links; 2 the record of the last entry; 3 the free memory, 192 bytes of it; 4 the frames that the collector watches, before the cells of this lane.
# b: the bank of this dispatch.

def At(+i: U32, +k: U32) -> U32:
  U32.add(k, U32.shln(i, 1n))

# es: the entries before the last one; l, h, ph: the frame of the last one, and its phase. x: where the nursery ends. rec8, t0, t1: what the record said of a lane that left. os, p0, p2, p3: what is in the free
# memory now. m: the free memory starts at the word m of the area 3
def Words(+m: U32, +x: U32, +rec8: A.Val, +t0: U32, +t1: U32, +l: A.Val, +h: A.Val, +ph: A.Val, +es: X.Ents(), +os: X.Ents(), +p0: A.Val, +p2: A.Val, +p3: A.Val) -> V.Cells():
  +n = U32.from_nat(List.length(&2, X.Ent, es))
  Con{V.Cell{0n, 16, A.Ptr{3n, m}}, Con{V.Cell{0n, 18, A.Num{x}}, Con{V.Cell{0n, G.Reg.base(), A.Ptr{4n, 1920}}, Con{V.Cell{2n, 8, rec8}, Con{V.Cell{2n, 6, A.Num{t0}}, Con{V.Cell{2n, 7, A.Num{t1}}, Con{V.Cell{1n, At(n, 64), A.Ptr{2n, 0}}, Con{V.Cell{1n, At(n, 65), ph},
    Con{V.Cell{4n, At(n, 2), l}, Con{V.Cell{4n, At(n, 3), h}, Con{V.Cell{3n, 0, p0}, Con{V.Cell{3n, 2, p2}, Con{V.Cell{3n, 3, p3}, X.Join(X.Links(es, 0), X.Join(X.Frames(es, 0), X.Lefts(os, 0)))}}}}}}}}}}}}}

def Areas(+links: Nat, +o: Nat, +a: Nat, +ba: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}, A.Area{False{}, a, 48}, A.Area{False{}, ba, 1920}]

# gl, gh: the frame G below the call of the last entry
def Facts(+s: U32, +b: Bool, +gl: A.Val, +gh: A.Val, +es: X.Ents()) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.GL(), gl}, V.Fact{G.GH(), gh}, V.Fact{G.Ent(), A.Num{U32.inc(U32.from_nat(List.length(&2, X.Ent, es)))}}]

# where the lane read the frame of an entry: one set for each
def Reads(es: X.Ents(), +i: U32, us: V.Facts()) -> V.Facts():
  match es:
    case Nil{}:
      us
    case Con{_, rest}:
      Reads(rest, U32.inc(i), Con{V.Fact{G.T(), A.Wrd{4n, At(i, 2)}}, us})

# the place has the number of the entries before the last one, the frame G, and these entries. The record of the last one names the place, and in the bank of the next dispatch it says that the lane left.
# The last entry waits for G, and its phase is 5. The free memory starts behind the place
def Left(+b: Bool, +gl: A.Val, +gh: A.Val, +x: U32, +rec8: A.Val, +t0: U32, +t1: U32, +l: A.Val, +h: A.Val, +ph: A.Val, +es: X.Ents(), +os: X.Ents(), +p0: A.Val, +p2: A.Val, +p3: A.Val) -> R.State:
  R.State{Reads(es, 0, [V.Fact{G.U0(), A.Ptr{3n, 0}}, V.Fact{G.U0(), A.Wrd{4n, At(U32.from_nat(List.length(&2, X.Ent, es)), 2)}}]),
    Words(48, x, A.Ptr{3n, 0}, Bool.pick(U32, b, 1, t0), Bool.pick(U32, b, t1, 1), gl, gh, A.Num{5}, es, es, X.Count(es), gl, gh)}

# what comes after that: the lane shows its cells, says that it leaves (17), and is done with this dispatch
def Ends() -> Sh.Code:
  G.Hold(G.K(17), G.K(4), G.Hold(G.K(G.At.short()), G.K(0), Ma.Let(G.Join(), G.K(1), Ma.Let(Ma.Next(), G.V(Ma.Pc()), Ma.Let(Ma.Many.var(), G.K(0), Ma.Let(G.Taken(), G.K(1), Ma.Let(Ma.Run(), G.K(0), Ma.End())))))))

def Rest() -> Sh.Code:
  G.Seq(G.Show(), Ends())

# whether the nursery and its spare words have no room for the place
def Is.full(+x: U32, +a: Nat) -> Bool:
  U32.is_lt(U32.add(x, 320), Gr.U(Nat.mul(8n, a)))

def After(q: Bool, +b: Bool, +gl: A.Val, +gh: A.Val, +x: U32, +rec8: A.Val, +t0: U32, +t1: U32, +l: A.Val, +h: A.Val, +ph: A.Val, +es: X.Ents(), +os: X.Ents(), +p0: A.Val, +p2: A.Val, +p3: A.Val) -> R.State:
  match q:
    case True{}:
      R.State{Nil{}, Words(0, x, rec8, t0, t1, l, h, ph, es, os, p0, p2, p3)}
    case False{}:
      Left(b, gl, gh, x, rec8, t0, t1, l, h, ph, es, os, p0, p2, p3)

# STATEMENT. Without room the lane gives up, and has written nothing. i and j: any other word
def Leaves() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+a: Nat -> @+ba: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+gl: A.Val -> @+gh: A.Val -> @+x: U32 -> @+rec8: A.Val -> @+t0: U32 -> @+t1: U32 -> @+l: A.Val -> @+h: A.Val -> @+ph: A.Val -> @+es: X.Ents() -> @+os: X.Ents() -> @+p0: A.Val -> @+p2: A.Val -> @+p3: A.Val -> @+i: U32 -> @+j: U32 ->
    L.Yes(Nat.is_le(List.length(&2, X.Ent, es), 7n)) -> L.Yes(Nat.is_eq(List.length(&2, X.Ent, es), List.length(&2, X.Ent, os))) -> A.Areas.fine(Areas(links, o, a, ba)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, gl, gh, es), Areas(links, o, a, ba)), vs) ->
      V.All(Words(0, x, rec8, t0, t1, l, h, ph, es, os, p0, p2, p3), Areas(links, o, a, ba), s, bs) -> R.Miss(Words(0, x, rec8, t0, t1, l, h, ph, es, os, p0, p2, p3), Areas(links, o, a, ba), s, i, j) ->
        T.Until(Me.Code.run(G.Group.slice(G.Leave()), n, 0, 0, vs, bs), Bool.pick(Sh.Code, Is.full(x, a), G.GiveUp(), Rest()), After(Is.full(x, a), b, gl, gh, x, rec8, t0, t1, l, h, ph, es, os, p0, p2, p3), n, vs, Facts(s, b, gl, gh, es), bs, Areas(links, o, a, ba), s, i, j)
