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
# The first lane stops the others
# ===============================
#
# Halt of ../group.bend, up to the collection. The areas: 0 the machine; 1 the links.

# la: how the last stop of a turn collects: 1 all at once, 2 twice. gd: where the checkpoint ends, or 0. ho: the bytes before that which are no cells. many, us, fu, aw: the pieces, and what the others used. ep: the epoch.
# md: the mode. ec: what is to say in the other bank. cl: the class of the pieces. r24: where the free part of the old space starts. pg: the pages of the memory. r16 to r27: the registers of the machine. sa, li: the
# nursery. ol, sl: where the old space starts, and where the cells go. ga: how many words of it are no cells. st: the stops that the host counts
def Words(+la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32) -> V.Cells():
  [V.Cell{1n, G.At.last(), A.Num{la}}, V.Cell{1n, G.At.ground(), A.Num{gd}}, V.Cell{1n, G.At.hole(), A.Num{ho}}, V.Cell{1n, G.At.many(), A.Num{many}}, V.Cell{1n, G.At.used(), A.Num{us}}, V.Cell{1n, U32.inc(G.At.used()), A.Num{fu}}, V.Cell{1n, G.At.away.now(), A.Num{aw}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}, V.Cell{1n, G.At.mode(), A.Num{md}}, V.Cell{1n, G.At.echo(), A.Num{ec}}, V.Cell{1n, G.At.class(), A.Num{cl}},
    V.Cell{0n, 24, A.Num{r24}}, V.Cell{0n, G.Pages.all(), A.Num{pg}}, V.Cell{0n, 16, A.Num{r16}}, V.Cell{0n, 18, A.Num{r18}}, V.Cell{0n, 20, A.Num{r20}}, V.Cell{0n, 22, A.Num{r22}}, V.Cell{0n, 26, A.Num{r26}}, V.Cell{0n, 23, A.Num{r23}}, V.Cell{0n, 27, A.Num{r27}}, V.Cell{0n, G.Reg.start(), A.Num{sa}}, V.Cell{0n, G.Reg.lim(), A.Num{li}}, V.Cell{0n, G.Reg.old(), A.Num{ol}}, V.Cell{0n, G.Reg.gaps(), A.Num{ga}}, V.Cell{0n, G.Reg.slide(), A.Num{sl}}, V.Cell{0n, G.Host.stops(), A.Num{st}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# me: the lane. m: the mode. pc: the pages of a piece. wi: 2 at the end of a turn
def Facts(+s: U32, +me: U32, +m: U32, +pc: U32, +wi: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{me}}, V.Fact{G.Mode(), A.Num{m}}, V.Fact{G.Piece(), A.Num{pc}}, V.Fact{G.Wish(), A.Num{wi}}]

def Rest(+a: U32, +li: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(a, li)), U32.sub(li, a), 0)

# the bytes up to r24 that are no cells: what the others did not use of their pieces, the hole, and the rest of the nursery
def Gaps(+ho: U32, +many: U32, +us: U32, +aw: U32, +r16: U32, +r18: U32, +sa: U32, +li: U32, +m: U32, +pc: U32) -> U32:
  U32.add(U32.add(Me.Pick(Me.Bit(U32.is_eq(m, G.Mode.many())), O.Left(U32.sub(U32.mul(many, pc), Me.Pick(aw, U32.mul(many, pc), us)), 16n), 0), ho), Rest(Me.Pick(Me.Bit(U32.is_eq(r18, li)), r16, sa), li))

def Nursery(+me: U32, +cl: U32) -> U32:
  Me.Pick(me, U32.shln(G.Helper.nursery(), 3n), O.Right(U32.shln(G.Nursery(), 3n), U32.to_nat(U32.and(cl, 31))))

# whether the checkpoint stays where it is
def Grounded(+gd: U32, +la: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(gd, 0)), Me.Bit(U32.is_ne(la, 1)))

# where the cells of the stop start
def Base(+gd: U32, +la: U32) -> U32:
  Me.Pick(Grounded(gd, la), gd, G.Start.bytes())

# whether all has room at once
def Fits(+la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32, +me: U32, +m: U32, +pc: U32, +wi: U32) -> Bool:
  U32.is_lt(U32.add(O.Right(r24, 16n), O.Right(U32.sub(r24, U32.add(Gaps(ho, many, us, aw, r16, r18, sa, li, m, pc), G.Old.bytes())), 16n)), U32.sub(pg, 2))

# the last stop of a turn decides how it collects. q: it is one, and there is a checkpoint. k: all at once
def Last(q: Bool, +k: Bool, +la: U32) -> U32:
  match q:
    case True{}:
      Bool.pick(U32, k, 1, 2)
    case False{}:
      la

def Hole(q: Bool, k: Bool, +ho: U32) -> U32:
  match q:
    case True{}:
      Bool.pick(U32, k, U32.add(ho, U32.sub(G.Old.bytes(), G.Start.bytes())), ho)
    case False{}:
      ho

def Is.last(+wi: U32, +gd: U32) -> Bool:
  U32.is_eq(wi, 2) && U32.is_ne(gd, 0)

def At.once(+la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32, +me: U32, +m: U32, +pc: U32, +wi: U32) -> Bool:
  U32.is_ne(U32.or(la, Me.Bit(Fits(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi))), 0)

# the others stop from the next dispatch on: the epoch is another one, and the mode is that of a stop. This lane has no entries and no offers, and is done with this dispatch. The registers are those of a collection of all
# that is not before the checkpoint
def Stopped(+ln: U32, +hn: U32, +la: U32, +gd: U32, +ho: U32, +many: U32, +us: U32, +fu: U32, +aw: U32, +ep: U32, +md: U32, +ec: U32, +cl: U32, +r24: U32, +pg: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r26: U32, +r23: U32, +r27: U32, +sa: U32, +li: U32, +ol: U32, +ga: U32, +sl: U32, +st: U32, +me: U32, +m: U32, +pc: U32, +wi: U32) -> R.State:
  R.State{[V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Ready(), A.Num{0}}, V.Fact{G.Join(), A.Num{0}}, V.Fact{G.Late.var(), A.Num{0}}, V.Fact{G.Spec(), A.Num{0}}, V.Fact{G.Aged(), A.Num{0}}, V.Fact{G.Ripe(), A.Num{0}}, V.Fact{G.Fc(), A.Num{0}}, V.Fact{G.Wish(), A.Num{0}}, V.Fact{G.Allowed(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.stop()}}, V.Fact{Ma.Run(), A.Num{0}}], Words(ln, gd, hn, many, 0, 0, 0, U32.add(ep, 1), G.Mode.stop(), 0, cl, r24, pg, r16, r18, Base(gd, ln), 0, 0, 0, 0, sa, li, Base(gd, ln), O.Right(Gaps(hn, many, us, aw, r16, r18, sa, li, m, pc), 3n), Me.Pick(Grounded(gd, ln), U32.add(gd, Nursery(me, cl)), G.Old.bytes()), U32.add(st, 1))}

# STATEMENT. f: the function that the program goes on in. i and j: any other word
def Halts() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+s: U32 -> @+n: U32 -> @+f: Sh.Exp -> @+me: U32 -> @+m: U32 -> @+pc: U32 -> @+wi: U32 -> @+la: U32 -> @+gd: U32 -> @+ho: U32 -> @+many: U32 -> @+us: U32 -> @+fu: U32 -> @+aw: U32 -> @+ep: U32 -> @+md: U32 -> @+ec: U32 -> @+cl: U32 -> @+r24: U32 -> @+pg: U32 -> @+r16: U32 -> @+r18: U32 -> @+r20: U32 -> @+r22: U32 -> @+r26: U32 -> @+r23: U32 -> @+r27: U32 -> @+sa: U32 -> @+li: U32 -> @+ol: U32 -> @+ga: U32 -> @+sl: U32 -> @+st: U32 -> @+i: U32 -> @+j: U32 -> A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, me, m, pc, wi), Areas(links)), vs) -> V.All(Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Areas(links), s, bs) -> R.Miss(Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), Areas(links), s, i, j) ->
    T.Until(Me.Code.run(G.Group.slice(G.Halt(f)), n, 0, 0, vs, bs), G.Collect(f, Sh.Exp.at{3, f}), Stopped(Last(Is.last(wi, gd), At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Hole(Is.last(wi, gd), At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), n, vs, Facts(s, me, m, pc, wi), bs, Areas(links), s, i, j)
