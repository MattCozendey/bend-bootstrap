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

# Whether the lane works in this dispatch
# =========================================
#
# The last part of Work.start, for a lane that does the work of offers. The word 17 says what it does: 1 it works. When nobody needs its work any more (the word 9 + bank of the record of its own work is set), it is 5, and
# Fail is 1. Run is 1 only for a lane that works. The first lane, away from its place, then looks whether it goes back (./park_look_text.bend): when it has no work, or the work of the lanes is to stop.
#
# The areas: 0 the machine; 1 the links; 2 the record of the own work.

def Over() -> Sh.Code:
  G.When(Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(9), G.V(G.Bank()))), G.Hold(G.K(17), G.K(5), Ma.Let(G.Fail(), G.K(1), Ma.End()))))

def Runs() -> Sh.Code:
  Sh.Code.if{G.K(1), Over(), Ma.End(), Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), Ma.End())}

def Test() -> Sh.Exp:
  Ma.And(Ma.And(Ma.Ne(G.V(G.Aside()), G.K(0)), Ma.Eq(G.V(G.Fail()), G.K(0))), Ma.Join(Ma.Eq(G.V(Ma.Run()), G.K(0)), G.V(G.Wish())))

def Part() -> Sh.Code:
  G.Seq(Over(), Ma.Let(Ma.Run(), Ma.Eq(G.M(G.K(17)), G.K(1)), G.When(Test(), G.Park.look())))

# it is the last part of Work.start
def Tail(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, _, _, d}:
      d
    case d:
      d

def Yes(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case d:
      d

def part.is() -> {Tail(Yes(Tail(G.Work.start()))) == Part() : Sh.Code}:
  {==}

def Facts(+s: U32, +b: Bool, +aside: U32, +fail: U32, +wish: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Bank(), A.Num{Me.Bit(b)}}, V.Fact{G.Aside(), A.Num{aside}}, V.Fact{G.Fail(), A.Num{fail}}, V.Fact{G.Wish(), A.Num{wish}}]

# whether the lane looks at its place, as the machine makes it
def Look(+aside: U32, +fail: U32, +run: U32, +wish: U32) -> U32:
  U32.and(U32.and(Me.Bit(U32.is_ne(aside, 0)), Me.Bit(U32.is_eq(fail, 0))), U32.or(Me.Bit(U32.is_eq(run, 0)), wish))

def Next(+look: U32) -> Sh.Code:
  Bool.pick(Sh.Code, U32.is_ne(look, 0), G.Park.look(), Ma.End())

# A lane that works
# -----------------

# x: what the record says, 0 when somebody needs the work
def Words(+b: Bool, +x: U32, +does: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{does}}, V.Cell{1n, G.At.own(), A.Ptr{2n, 0}}, V.Cell{2n, U32.add(9, Me.Bit(b)), A.Num{x}}]

def Areas(+links: Nat, +rec: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, rec, 12}]

def Sets(over: Bool) -> V.Facts():
  match over:
    case True{}:
      [V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}]
    case False{}:
      [V.Fact{Ma.Run(), A.Num{1}}]

def After(+b: Bool, +x: U32, +over: Bool) -> R.State:
  R.State{Sets(over), Words(b, x, Bool.pick(U32, over, 5, 1))}

def Look.after(over: Bool, +aside: U32, +fail: U32, +wish: U32) -> U32:
  match over:
    case True{}:
      Look(aside, 1, 0, wish)
    case False{}:
      Look(aside, fail, 1, wish)

# STATEMENT. The run goes on with Park.look, or ends. i and j: any other word
def Works() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+rec: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+x: U32 -> @+aside: U32 -> @+fail: U32 -> @+wish: U32 -> @+i: U32 -> @+j: U32 ->
    A.Areas.fine(Areas(links, rec)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, aside, fail, wish), Areas(links, rec)), vs) -> V.All(Words(b, x, 1), Areas(links, rec), s, bs) -> R.Miss(Words(b, x, 1), Areas(links, rec), s, i, j) ->
      T.Until(Me.Code.run(G.Group.slice(Part()), n, 0, 0, vs, bs), Next(Look.after(U32.is_ne(x, 0), aside, fail, wish)), After(b, x, U32.is_ne(x, 0)), n, vs, Facts(s, b, aside, fail, wish), bs, Areas(links, rec), s, i, j)

# A lane without work: it reads no record
# ---------------------------------------

def Few(+does: U32) -> V.Cells():
  [V.Cell{1n, 17, A.Num{does}}]

def Areas.few(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

def Idles() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+b: Bool -> @+does: U32 -> @+aside: U32 -> @+fail: U32 -> @+wish: U32 ->
    {U32.is_eq(does, 1) == False{} : Bool} -> A.Areas.fine(Areas.few(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, b, aside, fail, wish), Areas.few(links)), vs) -> V.All(Few(does), Areas.few(links), s, bs) ->
      {Me.Code.run(G.Group.slice(Part()), n, 0, 0, vs, bs) == T.Code(Next(Look(aside, fail, 0, wish)), n, Me.With(U32, vs, Ma.Run(), 0, 0), bs) : Maybe<&2, Me.St>}
