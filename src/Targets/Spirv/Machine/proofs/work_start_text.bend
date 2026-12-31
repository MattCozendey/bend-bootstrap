import Base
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
import ./board_text.bend as Bt
import ./takes_text.bend as X
import ./leave_end_text.bend as Y

# The start of the work
# =====================
#
# Work.start of ../group.bend is two parts: a lane that read the board gives its offers away, or takes one (X.First), and then a lane that does the work of offers sees whether it left, and whether its work counts (Second).
# This says how the parts go on, up to the last one (Part).

# whether its work counts, and whether the first lane goes back to its place
def Part() -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End())))),
    Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Ma.And(Ma.And(Ma.Ne(G.V(G.Aside()), G.K(0)), Ma.Eq(G.V(G.Fail()), G.K(0))), Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish()))), G.Park.look())))

def Lends() -> Sh.Code:
  G.Seq(G.When(Ma.Eq(G.M(G.K(17)), G.K(4)), G.Leave.end()), Part())

def Second() -> Sh.Code:
  G.When(G.Lent(), Lends())

# s: where the slice starts. me: the lane. sd: where the first lane has its parked place, or 0
def Facts(+s: U32, +me: U32, +sd: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Aside(), A.Num{sd}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# it does the work of offers: a helper, or the first lane away from its place
def Is.lent(+me: U32, +sd: U32) -> Bool:
  U32.is_ne(U32.or(me, sd), 0)

# STATEMENTS. A lane that did not read the board (Group.start) gives and takes nothing. w: its own board
def Skips() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+n: U32 -> @+w: U32 -> {V.Num(G.Board(G.V(G.Me()), G.K(0)), n, vs, bs) == Some{w} : Maybe<&2, U32>} -> {U32.and(w, 29) == 0 : U32} -> {T.Code(G.Work.start(), n, vs, bs) == T.Code(Second(), n, vs, bs) : Maybe<&2, Me.St>}

# the first part ends (X.Stays), and the second one goes on from there
def Goes() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> @+n: U32 -> {T.Code(X.First(), n, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> {T.Code(G.Work.start(), n, vs, bs) == T.Code(Second(), n, ws, cs) : Maybe<&2, Me.St>}

# or the lane took an offer (X.Enters): then it goes on after Enter
def Enters() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+us: List<&2, U32> -> @+ds: Mm.Buffers -> @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> @+n: U32 -> {T.Code(X.First(), n, vs, bs) == T.Code(G.Enter(), n, us, ds) : Maybe<&2, Me.St>} -> {T.Code(G.Enter(), n, us, ds) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} ->
    {T.Code(G.Work.start(), n, vs, bs) == T.Code(Second(), n, ws, cs) : Maybe<&2, Me.St>}

# the first lane at its own work is done
def Owner() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+sd: U32 -> @+d: U32 -> {Is.lent(me, sd) == False{} : Bool} -> A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, sd), Areas(links)), vs) -> V.All([V.Cell{1n, 17, A.Num{d}}], Areas(links), s, bs) -> {T.Code(Second(), n, vs, bs) == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}

# d: what the lane does. It did not leave: up to the last part nothing changes
def Stays() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+sd: U32 -> @+d: U32 -> {Is.lent(me, sd) == True{} : Bool} -> {U32.is_eq(d, 4) == False{} : Bool} -> A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, sd), Areas(links)), vs) -> V.All([V.Cell{1n, 17, A.Num{d}}], Areas(links), s, bs) -> {T.Code(Second(), n, vs, bs) == T.Code(Part(), n, vs, bs) : Maybe<&2, Me.St>}

# it left: first Leave.end (./leave_end_text.bend), with its premises. v and j: any other word
def Lefts() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+s: U32 -> @+l: U32 -> @+n: Nat -> @+b: Bool -> @+h: Y.Heard -> @+me: U32 -> @+sd: U32 -> @+w: U32 -> @+lf: Bool -> @+y: U32 -> @+t: U32 -> @+v: U32 -> @+j: U32 -> {Is.lent(me, sd) == True{} : Bool} -> Bt.Vars.has(vs, G.Aside(), sd) ->
    L.Yes(Nat.is_le(1n, n)) -> L.Yes(Nat.is_le(n, 8n)) -> {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(Y.Areas(links, o)) -> L.Room(vs) -> L.Has.all(V.Un(Y.Facts(s, b, n, me), Y.Areas(links, o)), vs) -> V.All(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, bs) ->
      R.Miss(Y.Words(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t), Y.Areas(links, o), s, v, j) ->
        T.Until(T.Code(Second(), l, vs, bs), Part(), Y.After(n, b, h, me, w, lf, 4, y, t), l, vs, Y.Facts(s, b, n, me), bs, Y.Areas(links, o), s, v, j)
