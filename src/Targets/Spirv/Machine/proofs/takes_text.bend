import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./assign.bend as A
import ./board_text.bend as Bt

# From the board to the work
# ==========================
#
# The first part of Work.start: a lane that has read the board marks the offers that it gives, and when it is free and there is an offer for it,
# it goes into Enter with the record of that offer in T. What Enter does is not said here.

def First() -> Sh.Code:
  G.When(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), G.Seq(G.Given(), G.When(Ma.And(Ma.Ne(G.Lent(), G.K(0)), G.Bits.mine(G.V(G.FL()), G.V(G.FH()))),
    Ma.Let(G.T2(), G.Bits.before(G.V(G.FL()), G.V(G.FH())), G.When(Ma.Lt(G.V(G.T2()), G.Offers.all()), G.Seq(G.Bits.find(), Ma.Let(G.T(), G.Board(G.V(G.J()), Ma.Add(G.V(G.T2()), G.K(1))), G.Enter())))))))

def Head(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

def first.is() -> {Head(G.Work.start()) == First() : Sh.Code}:
  {==}

def First.vars() -> List<&2, U32>:
  [G.T2(), G.KL(), G.KH(), G.Fc(), G.J(), G.GL(), G.GH(), G.CL()]

# whether the lane l takes an offer. p: where the first lane has parked its place
def Goes(+xs: List<&2, U32>, +l: Nat, +p: U32) -> Bool:
  U32.is_ne(U32.or(Gr.U(l), p), 0) && (A.Free(Gr.Nth(l, xs)) && Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)))

# it takes none: it marked what it gives, and all else is as it was
def Stays(+vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +f: Nat, +xs: List<&2, U32>) -> Type:
  Sigma<List<&2, U32>, ws => {Me.Code.run(G.Group.slice(First()), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} & Bt.Vars.has(ws, G.Fc(), Gr.U(Nat.add(f, A.Gives(xs, l)))) & Bt.Vars.but(First.vars(), vs, ws)>

# it takes the offer k of the lane j, whose record is the word a, and has written nothing
def Enters(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +xs: List<&2, U32>) -> Type:
  Sigma<List<&2, U32>, ws => Sigma<Nat, j => Sigma<Nat, k => A.Takes(xs, l, j, k) & Bt.Vars.but(First.vars(), vs, ws) &
    (@+a: U32 -> Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+k), a) -> {Me.Code.run(G.Group.slice(First()), Gr.U(l), 0, 0, vs, bs) == Me.Code.run(G.Group.slice(G.Enter()), Gr.U(l), 0, 0, Me.With(U32, ws, G.T(), 0, a), bs) : Maybe<&2, Me.St>})>>>

def Outcome(q: Bool, +vs: List<&2, U32>, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +f: Nat, +xs: List<&2, U32>) -> Type:
  match q:
    case True{}:
      Enters(vs, bs, two, l, b, xs)
    case False{}:
      Stays(vs, bs, cs, l, f, xs)

# w: the word that the lane shows itself, also when it does not count. A free lane has no offer (Board.ids.fine of S)
def Works() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+two: Nat -> @+l: Nat -> @+b: Bool -> @+e: U32 -> @+xs: List<&2, U32> -> @+f: Nat -> @+p: U32 -> @+w: U32 ->
    A.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)) -> A.Yes(Nat.is_lt(l, 64n)) -> A.Yes(Nat.is_le(A.Open(Gr.Nth(l, xs)), 4n)) -> A.Yes(Nat.is_le(f, 8n)) -> {A.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(A.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool} ->
      Bt.Knows(vs, bs, two, l, b, e) -> Bt.Board.read(vs, xs) -> Bt.Vars.has(vs, G.Fc(), Gr.U(f)) -> Bt.Vars.has(vs, G.Aside(), p) -> Bt.Shown(xs, 0n, bs, two, b, e) -> Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w) ->
        {Bt.Marked(A.Gives(xs, l), f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>} -> Outcome(Goes(xs, l, p), vs, bs, cs, two, l, b, f, xs)
