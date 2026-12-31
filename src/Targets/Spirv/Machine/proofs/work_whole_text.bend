import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./work_over_text.bend as P
import ./work_start_text.bend as W

# Work.start as a whole
# =====================
#
# A lane that does the work of offers: from the start of Work.start of ../group.bend to its end, or to Park.look (./park_look_text.bend) for the first lane away from its place. It has no work, or it works, or it left before this
# dispatch: then it may work again. The first lane at its own work does nothing here (./work_start_text.bend, Owner).
#
# The areas: 0 the machine; 1 the links; for a lane that left, 2 the record of its last entry; then the record of the own work.

# rests: 17 is d, and neither 1 nor 4. works: x is not 0 when nobody needs the work any more. left: as in ./leave_end_text.bend; x: the same word of the own work
type Does is Data:
  Does.rests{d: U32}
  Does.works{x: U32}
  Does.left{n: Nat, h: Y.Heard, lf: Bool, y: U32, t: U32, x: U32}

def Areas(k: Does, +links: Nat, +o: Nat, +own: Nat) -> A.Areas():
  match k:
    case Does.rests{_}:
      P.Areas.few(links)
    case Does.works{_}:
      P.Areas(links, own)
    case Does.left{_, _, _, _, _, _}:
      [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}, A.Area{False{}, o, 12}, A.Area{False{}, own, 12}]

# the record of the own work
def Mine(+b: Bool, +x: U32) -> V.Cells():
  [V.Cell{1n, G.At.own(), A.Ptr{3n, 0}}, V.Cell{3n, U32.add(9, Me.Bit(b)), A.Num{x}}]

def Both(+n: Nat, +b: Bool, +d: U32, +z: U32, +y: U32, +l: U32, +t: U32, +x: U32) -> V.Cells():
  List.append(&2, V.Cell, Y.Words(n, b, d, z, y, l, t), Mine(b, x))

def Words(k: Does, +b: Bool) -> V.Cells():
  match k:
    case Does.rests{+d}:
      P.Few(d)
    case Does.works{+x}:
      P.Words(b, x, 1)
    case Does.left{+n, +h, +lf, +y, +t, +x}:
      Both(n, b, 4, Y.Heard.word(h), y, Me.Bit(lf), t, x)

def Facts(k: Does, +s: U32, +b: Bool, +me: U32, +sd: U32, +fail: U32, +wish: U32) -> V.Facts():
  match k:
    case Does.rests{_}:
      Con{V.Fact{G.Me(), A.Num{me}}, P.Facts(s, b, sd, fail, wish)}
    case Does.works{_}:
      Con{V.Fact{G.Me(), A.Num{me}}, P.Facts(s, b, sd, fail, wish)}
    case Does.left{+n, _, _, _, _, _}:
      Con{V.Fact{G.Ent(), A.Num{U32.from_nat(n)}}, Con{V.Fact{G.Me(), A.Num{me}}, P.Facts(s, b, sd, fail, wish)}}

# q: the lane is free now, and has no entries. Else it waits on
def Rested(q: Bool, +n: Nat, +b: Bool, +lf: Bool, +y: U32, +t: U32, +x: U32) -> R.State:
  match q:
    case True{}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Ent(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Both(n, b, 0, 0, y, Me.Bit(lf), 1, x)}
    case False{}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Both(n, b, 4, 0, y, Me.Bit(lf), t, x)}

# over: nobody needs the own work. z: what the last entry has got
def Worked(over: Bool, +n: Nat, +b: Bool, +z: U32, +lf: Bool, +y: U32, +t: U32, +x: U32) -> R.State:
  match over:
    case True{}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Fail(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Both(n, b, 5, z, y, Me.Bit(lf), t, x)}
    case False{}:
      R.State{[V.Fact{Ma.Run(), A.Num{1}}, V.Fact{G.T(), A.Ptr{2n, 0}}], Both(n, b, 1, z, y, Me.Bit(lf), t, x)}

# w: how many lanes the last dispatch had
def Left(+n: Nat, +b: Bool, h: Y.Heard, +me: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +x: U32) -> R.State:
  match h:
    case Y.Heard.none{}:
      Rested(Y.Here(me, w) && lf, n, b, lf, y, t, x)
    case Y.Heard.value{}:
      Worked(U32.is_ne(x, 0), n, b, 2, lf, y, t, x)
    case Y.Heard.never{}:
      Worked(U32.is_ne(x, 0), n, b, 3, lf, y, t, x)

def After(k: Does, +b: Bool, +me: U32, +w: U32) -> R.State:
  match k:
    case Does.rests{+d}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}], P.Few(d)}
    case Does.works{+x}:
      P.After(b, x, U32.is_ne(x, 0))
    case Does.left{+n, h, +lf, +y, +t, +x}:
      Left(n, b, h, me, w, lf, y, t, x)

# whether the first lane, away from its place, looks at it now. A helper never does (sd = 0)
def Look.left(h: Y.Heard, +x: U32, +sd: U32, +fail: U32, +wish: U32) -> U32:
  match h:
    case Y.Heard.none{}:
      P.Look(sd, fail, 0, wish)
    case Y.Heard.value{}:
      P.Look.after(U32.is_ne(x, 0), sd, fail, wish)
    case Y.Heard.never{}:
      P.Look.after(U32.is_ne(x, 0), sd, fail, wish)

def Look(k: Does, +sd: U32, +fail: U32, +wish: U32) -> U32:
  match k:
    case Does.rests{_}:
      P.Look(sd, fail, 0, wish)
    case Does.works{+x}:
      P.Look.after(U32.is_ne(x, 0), sd, fail, wish)
    case Does.left{_, h, _, _, _, +x}:
      Look.left(h, x, sd, fail, wish)

def Fits(k: Does) -> Data:
  match k:
    case Does.rests{+d}:
      K.P2({U32.is_eq(d, 1) == False{} : Bool}, {U32.is_eq(d, 4) == False{} : Bool})
    case Does.works{_}:
      Unit
    case Does.left{+n, _, _, _, _, _}:
      K.P2(L.Yes(Nat.is_le(1n, n)), L.Yes(Nat.is_le(n, 8n)))

# STATEMENT. e: how the lane came to the second part: ./work_start_text.bend, Skips, Goes or Enters. i and j: any other word
def Law() -> Type:
  @+v0: List<&2, U32> -> @+b0: Mm.Buffers -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+o: Nat -> @+own: Nat -> @+s: U32 -> @+l: U32 -> @+b: Bool -> @+me: U32 -> @+sd: U32 -> @+fail: U32 -> @+wish: U32 -> @+w: U32 -> @+k: Does -> @+i: U32 -> @+j: U32 ->
    {T.Code(G.Work.start(), l, v0, b0) == T.Code(W.Second(), l, vs, bs) : Maybe<&2, Me.St>} -> {W.Is.lent(me, sd) == True{} : Bool} -> Fits(k) -> {V.Num(Y.Lanes(), l, vs, bs) == Some{w} : Maybe<&2, U32>} -> A.Areas.fine(Areas(k, links, o, own)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(k, s, b, me, sd, fail, wish), Areas(k, links, o, own)), vs) ->
      V.All(Words(k, b), Areas(k, links, o, own), s, bs) -> R.Miss(Words(k, b), Areas(k, links, o, own), s, i, j) ->
        T.Until(T.Code(G.Work.start(), l, v0, b0), P.Next(Look(k, sd, fail, wish)), After(k, b, me, w), l, vs, Facts(k, s, b, me, sd, fail, wish), bs, Areas(k, links, o, own), s, i, j)

# A HELPER is done then
def Helper.look() -> Type:
  @+k: Does -> @+fail: U32 -> @+wish: U32 -> {P.Next(Look(k, 0, fail, wish)) == Ma.End() : Sh.Code}
