import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./operand.bend as O
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ./areas_then.bend as T
# Whether the first lane wants to stop the others
# ===============================================
#
# Wishes of ../group.bend, up to Early. When a stop pays is a matter of speed only: whatever the lane wants, the program means the same. So this says only which variables change, and that the memory stays. The areas:
# 0 the machine; 1 the links.

# r24: where the free part of the old space starts. bp, many: the first page of the pieces, and how many they are. us, fu: the pages that the others used, and those of full pieces. fl: whether this lane needs more. lv:
# what the last stop kept. cl, ls: the class of the pieces, and by how much the host allows fewer lanes. ep: the epoch, near whose end there are no more pieces
def Words(+r24: U32, +bp: U32, +many: U32, +us: U32, +fu: U32, +fl: U32, +lv: U32, +cl: U32, +ls: U32, +ep: U32) -> V.Cells():
  [V.Cell{0n, 24, A.Num{r24}}, V.Cell{1n, G.At.base(), A.Num{bp}}, V.Cell{1n, G.At.many(), A.Num{many}}, V.Cell{1n, G.At.used(), A.Num{us}}, V.Cell{1n, U32.inc(G.At.used()), A.Num{fu}}, V.Cell{1n, G.At.full(), A.Num{fl}}, V.Cell{1n, G.At.live(), A.Num{lv}}, V.Cell{1n, G.At.class(), A.Num{cl}}, V.Cell{1n, G.At.less(), A.Num{ls}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# me: the lane. pc: the pages of a piece. w: the lanes of the dispatch
def Facts(+s: U32, +me: U32, +pc: U32, +w: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Vars(), A.Num{w}}]

# STATEMENT. The lane goes on in Early, with the same memory. x: the pages that are there since then; q: whether it wants a stop
def Wants() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+me: U32 -> @+pc: U32 -> @+w: U32 -> @+r24: U32 -> @+bp: U32 -> @+many: U32 -> @+us: U32 -> @+fu: U32 -> @+fl: U32 -> @+lv: U32 -> @+cl: U32 -> @+ls: U32 -> @+ep: U32 -> A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, pc, w), Areas(links)), vs) -> V.All(Words(r24, bp, many, us, fu, fl, lv, cl, ls, ep), Areas(links), s, bs) ->
    Sigma<&2, &2, U32, x => Sigma<&2, &2, Bool, q => {Me.Code.run(G.Group.slice(G.Wishes()), n, 0, 0, vs, bs) == T.Code(G.Early(), n, L.Puts([L.Known{G.Wish(), Me.Bit(q)}, L.Known{G.T2(), lv}, L.Known{G.T(), x}], vs), bs) : Maybe<&2, Me.St>}>>
