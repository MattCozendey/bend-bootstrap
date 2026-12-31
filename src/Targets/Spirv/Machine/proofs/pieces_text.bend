import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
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
import ./cells.bend as C

# The pieces of the memory for the other lanes
# ============================================
#
# Pieces.want, .ask, .answer and .make of ../group.bend. The areas: 0 the machine; 1 the links. The lane is the first one.

# many: how many pieces; ba: the first page of them; live: the bytes in the old space then; gd: where the checkpoint ends, or 0; ho: the bytes before the pieces that are no cells since the checkpoint; b0 to b5: the checkpoint; fu, sh: whether
# memory is short; nd: the pages for a stop; md: the mode; cl: the class of the pieces, a shift; le: how many bits fewer pieces than lanes; ep: the epoch; c0, c3, c4: what the lane says to the host; r16 to r28: the registers of the machine, with r23 and r27 the high halves of r22 and r26; up, pg: the pages
# that the program uses and has; sa, li: the nursery; ol, sl: the old space
def Words(+many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> V.Cells():
  [V.Cell{1n, G.At.many(), A.Num{many}}, V.Cell{1n, G.At.base(), A.Num{ba}}, V.Cell{1n, G.At.live(), A.Num{live}}, V.Cell{1n, G.At.ground(), A.Num{gd}}, V.Cell{1n, G.At.hole(), A.Num{ho}}, V.Cell{1n, G.At.back(), A.Num{b0}}, V.Cell{1n, U32.add(G.At.back(), 1), A.Num{b1}}, V.Cell{1n, U32.add(G.At.back(), 2), A.Num{b2}}, V.Cell{1n, U32.add(G.At.back(), 3), A.Num{b3}}, V.Cell{1n, U32.add(G.At.back(), 4), A.Num{b4}}, V.Cell{1n, U32.add(G.At.back(), 5), A.Num{b5}}, V.Cell{1n, G.At.full(), A.Num{fu}}, V.Cell{1n, G.At.short(), A.Num{sh}}, V.Cell{1n, G.At.need(), A.Num{nd}}, V.Cell{1n, G.At.mode(), A.Num{md}}, V.Cell{1n, G.At.class(), A.Num{cl}}, V.Cell{1n, G.At.less(), A.Num{le}}, V.Cell{1n, G.At.epoch(), A.Num{ep}}, V.Cell{0n, 0, A.Num{c0}}, V.Cell{0n, 3, A.Num{c3}}, V.Cell{0n, 4, A.Num{c4}}, V.Cell{0n, 16, A.Num{r16}}, V.Cell{0n, 18, A.Num{r18}}, V.Cell{0n, 20, A.Num{r20}}, V.Cell{0n, 22, A.Num{r22}}, V.Cell{0n, 23, A.Num{r23}}, V.Cell{0n, 24, A.Num{r24}}, V.Cell{0n, 26, A.Num{r26}}, V.Cell{0n, 27, A.Num{r27}}, V.Cell{0n, 28, A.Num{r28}}, V.Cell{0n, G.Pages.used(), A.Num{up}}, V.Cell{0n, G.Pages.all(), A.Num{pg}}, V.Cell{0n, G.Reg.start(), A.Num{sa}}, V.Cell{0n, G.Reg.old(), A.Num{ol}}, V.Cell{0n, G.Reg.lim(), A.Num{li}}, V.Cell{0n, G.Reg.slide(), A.Num{sl}}]

def Areas(+links: Nat) -> A.Areas():
  [A.Area{True{}, 0n, 128}, A.Area{True{}, links, 128}]

# fp, pd: the frame of the machine, and a local of it. fx: the function that the instruction goes to. w: how many lanes there are. pc: the pages of a piece
def Facts(+s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32) -> V.Facts():
  [V.Fact{G.Rel(), A.Wrd{1n, 0}}, V.Fact{G.Base(), A.Num{s}}, V.Fact{G.Me(), A.Num{0}}, V.Fact{Ma.Fp(), A.Num{fp}}, V.Fact{Ma.PD(), A.Num{pd}}, V.Fact{Ma.XL(), A.Num{fx}}, V.Fact{G.Vars(), A.Num{w}}, V.Fact{G.Piece(), A.Num{pc}}]

# as many pieces as other lanes, but not more than the host allows. ep: the epoch, near whose end there are none
def Most(+w: U32, +le: U32, +ep: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(ep, 4294967288)), U32.and(U32.sub(w, 1), O.Right(U32.sub(G.Lanes(), 1), U32.to_nat(U32.and(le, 31)))), 0)

# the pages up to the address a
def Up(+a: U32) -> U32:
  O.Right(U32.add(a, 65535), 16n)

# the pages that a collection now may fill: the old space, and what is in the nursery, and one more. In words, so no sum is past 2^32
def Up.new(+r24: U32, +r16: U32, +sa: U32) -> U32:
  O.Right(U32.add(Me.Pick(Me.Bit(U32.is_lt(r24, r16)), O.Right(r16, 3n), U32.add(O.Right(r24, 3n), O.Right(U32.sub(r16, sa), 3n))), 16383), 13n)

def Piece.of(+cl: U32) -> U32:
  O.Right(G.Helper.pages(), U32.to_nat(U32.and(cl, 31)))

# all pages that there have to be: twice those before the pieces, the pieces, and room for the first lane
def Need(+ba: U32, +cl: U32, +many: U32, +pc: U32) -> U32:
  U32.add(U32.add(U32.sub(O.Left(ba, 1n), U32.shrn(G.Old.bytes(), 16n)), O.Right(U32.add(G.Spare.pages(), U32.shrn(G.Nursery(), 13n)), U32.to_nat(U32.and(cl, 31)))), U32.mul(many, pc))

# the bytes of a nursery of the first lane
def Nb(+cl: U32) -> U32:
  O.Right(U32.shln(G.Nursery(), 3n), U32.to_nat(U32.and(cl, 31)))

# its next nursery is behind the pieces: where it starts, and where the old space starts then
def St(+ba: U32, +many: U32, +pc: U32) -> U32:
  O.Left(U32.add(ba, U32.mul(many, pc)), 16n)

def End(+ba: U32, +many: U32, +pc: U32, +cl: U32) -> U32:
  U32.add(St(ba, many, pc), Nb(cl))

# Make the pieces
# ---------------

# whether they are made
def Can(+s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> Bool:
  U32.is_ne(Most(w, le, ep), 0) && U32.is_ge(pg, Need(Up(r24), cl, Most(w, le, ep), pc))

# q: they are made. p: there is a checkpoint already. g: the program uses more pages than before. x0: the frame of the call. Without a checkpoint, the call now is it, and all before the pieces stays. With one, the first nursery of the
# lane, which is empty, is before the pieces: a hole
def Made(q: Bool, p: Bool, g: Bool, +x0: U32, +s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> R.State:
  match q p g:
    case False{} _ _:
      R.State{Nil{}, Words(Most(w, le, ep), Up(r24), live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl)}
    case True{} True{} True{}:
      R.State{[V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Allowed(), A.Num{1}}, V.Fact{G.Mode(), A.Num{G.Mode.many()}}, V.Fact{G.T(), A.Num{U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n))}}, V.Fact{G.T(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{St(Up(r24), Most(w, le, ep), pc)}}], Words(Most(w, le, ep), Up(r24), U32.sub(r24, ol), gd, Nb(cl), b0, b1, b2, b3, b4, b5, 0, 0, Need(Up(r24), cl, Most(w, le, ep), pc), G.Mode.many(), cl, le, ep, c0, c3, c4, St(Up(r24), Most(w, le, ep), pc), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), O.Left(Up(End(Up(r24), Most(w, le, ep), pc, cl)), 16n), Up(End(Up(r24), Most(w, le, ep), pc, cl)), pg, St(Up(r24), Most(w, le, ep), pc), End(Up(r24), Most(w, le, ep), pc, cl), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl))}
    case True{} True{} False{}:
      R.State{[V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Allowed(), A.Num{1}}, V.Fact{G.Mode(), A.Num{G.Mode.many()}}, V.Fact{G.T(), A.Num{U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n))}}, V.Fact{G.T(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{St(Up(r24), Most(w, le, ep), pc)}}], Words(Most(w, le, ep), Up(r24), U32.sub(r24, ol), gd, Nb(cl), b0, b1, b2, b3, b4, b5, 0, 0, Need(Up(r24), cl, Most(w, le, ep), pc), G.Mode.many(), cl, le, ep, c0, c3, c4, St(Up(r24), Most(w, le, ep), pc), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), r28, up, pg, St(Up(r24), Most(w, le, ep), pc), End(Up(r24), Most(w, le, ep), pc, cl), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl))}
    case True{} False{} True{}:
      R.State{[V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Allowed(), A.Num{1}}, V.Fact{G.Mode(), A.Num{G.Mode.many()}}, V.Fact{G.T(), A.Num{U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n))}}, V.Fact{G.T(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{St(Up(r24), Most(w, le, ep), pc)}}, V.Fact{G.Early.var(), A.Num{1}}], Words(Most(w, le, ep), Up(r24), U32.sub(r24, ol), O.Left(Up(r24), 16n), 0, x0, fx, r20, r22, r24, r26, 0, 0, Need(Up(r24), cl, Most(w, le, ep), pc), G.Mode.many(), cl, le, ep, c0, c3, c4, St(Up(r24), Most(w, le, ep), pc), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), O.Left(Up(End(Up(r24), Most(w, le, ep), pc, cl)), 16n), Up(End(Up(r24), Most(w, le, ep), pc, cl)), pg, St(Up(r24), Most(w, le, ep), pc), End(Up(r24), Most(w, le, ep), pc, cl), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl))}
    case True{} False{} False{}:
      R.State{[V.Fact{G.Again(), A.Num{1}}, V.Fact{G.Allowed(), A.Num{1}}, V.Fact{G.Mode(), A.Num{G.Mode.many()}}, V.Fact{G.T(), A.Num{U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n))}}, V.Fact{G.T(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{End(Up(r24), Most(w, le, ep), pc, cl)}}, V.Fact{G.U0(), A.Num{St(Up(r24), Most(w, le, ep), pc)}}, V.Fact{G.Early.var(), A.Num{1}}], Words(Most(w, le, ep), Up(r24), U32.sub(r24, ol), O.Left(Up(r24), 16n), 0, x0, fx, r20, r22, r24, r26, 0, 0, Need(Up(r24), cl, Most(w, le, ep), pc), G.Mode.many(), cl, le, ep, c0, c3, c4, St(Up(r24), Most(w, le, ep), pc), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), End(Up(r24), Most(w, le, ep), pc, cl), U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), Me.Bit(U32.is_lt(U32.add(End(Up(r24), Most(w, le, ep), pc, cl), U32.shln(G.Slack(), 3n)), U32.shln(G.Slack(), 3n))), r28, up, pg, St(Up(r24), Most(w, le, ep), pc), End(Up(r24), Most(w, le, ep), pc, cl), U32.sub(End(Up(r24), Most(w, le, ep), pc, cl), 512), End(Up(r24), Most(w, le, ep), pc, cl))}

# STATEMENT. The frame of the call is in the local pd + 6. i and j: any other word
def Makes() -> Type:
  @+q: Bool -> @+p: Bool -> @+g: Bool -> @+x0: U32 -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+s: U32 -> @+fp: U32 -> @+pd: U32 -> @+fx: U32 -> @+w: U32 -> @+pc: U32 -> @+many: U32 -> @+ba: U32 -> @+live: U32 -> @+gd: U32 -> @+ho: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+fu: U32 -> @+sh: U32 -> @+nd: U32 -> @+md: U32 -> @+cl: U32 -> @+le: U32 -> @+ep: U32 -> @+c0: U32 -> @+c3: U32 -> @+c4: U32 -> @+r16: U32 -> @+r18: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+r28: U32 -> @+up: U32 -> @+pg: U32 -> @+sa: U32 -> @+ol: U32 -> @+li: U32 -> @+sl: U32 -> @+i: U32 -> @+j: U32 -> 
    {Can(s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl) == q : Bool} -> {U32.is_ne(gd, 0) == p : Bool} -> {U32.is_lt(r28, End(Up(r24), Most(w, le, ep), pc, cl)) == g : Bool} -> {Me.Read(bs, 0, U32.add(s, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))) == Some{x0} : Maybe<&2, U32>} -> R.Miss(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, 0, U32.add(s, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))) ->
      A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, fp, pd, fx, w, pc), Areas(links)), vs) -> V.All(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, bs) -> R.Miss(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, i, j) ->
        R.Ends(Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs), Made(q, p, g, x0, s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)

# Ask the host for the pages
# --------------------------

def Asked(+s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> R.State:
  R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.asked()}}], Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.asked(), cl, le, ep, 4, 1, U32.sub(Need(ba, cl, many, pc), pg), r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl)}

# STATEMENT. The lane is done with this dispatch, and says 4: go on with any answer
def Asks() -> Type:
  @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+s: U32 -> @+fp: U32 -> @+pd: U32 -> @+fx: U32 -> @+w: U32 -> @+pc: U32 -> @+many: U32 -> @+ba: U32 -> @+live: U32 -> @+gd: U32 -> @+ho: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+fu: U32 -> @+sh: U32 -> @+nd: U32 -> @+md: U32 -> @+cl: U32 -> @+le: U32 -> @+ep: U32 -> @+c0: U32 -> @+c3: U32 -> @+c4: U32 -> @+r16: U32 -> @+r18: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+r28: U32 -> @+up: U32 -> @+pg: U32 -> @+sa: U32 -> @+ol: U32 -> @+li: U32 -> @+sl: U32 -> @+i: U32 -> @+j: U32 -> 
    A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, fp, pd, fx, w, pc), Areas(links)), vs) -> V.All(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, bs) -> R.Miss(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, i, j) ->
      R.Ends(Me.Code.run(G.Group.slice(G.Pieces.ask()), n, 0, 0, vs, bs), Asked(s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)

# What the host said
# ------------------

# k: there is memory for the pieces. t: they may still be smaller. e: some are left. h: there is memory for these
def Answered(k: Bool, t: Bool, e: Bool, h: Bool, +s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> R.State:
  match k t e h:
    case True{} _ _ _:
      R.State{[V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.none(), cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} True{} True{} True{}:
      R.State{[V.Fact{G.Piece(), A.Num{Piece.of(U32.add(cl, 1))}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.none(), U32.add(cl, 1), le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} True{} True{} False{}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.asked()}}, V.Fact{G.Piece(), A.Num{Piece.of(U32.add(cl, 1))}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.asked(), U32.add(cl, 1), le, ep, 4, 1, U32.sub(Need(ba, U32.add(cl, 1), many, Piece.of(U32.add(cl, 1))), c4), r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} True{} False{} _:
      R.State{[V.Fact{G.Mode(), A.Num{G.Mode.off()}}, V.Fact{G.Piece(), A.Num{Piece.of(U32.add(cl, 1))}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.off(), U32.add(cl, 1), le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} False{} True{} True{}:
      R.State{[V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(O.Right(many, 1n), ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.none(), cl, U32.sub(6, Me.Ones(O.Right(many, 1n))), ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} False{} True{} False{}:
      R.State{[V.Fact{Ma.Run(), A.Num{0}}, V.Fact{G.Mode(), A.Num{G.Mode.asked()}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(O.Right(many, 1n), ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.asked(), cl, U32.sub(6, Me.Ones(O.Right(many, 1n))), ep, 4, 1, U32.sub(Need(ba, cl, O.Right(many, 1n), pc), c4), r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}
    case False{} False{} False{} _:
      R.State{[V.Fact{G.Mode(), A.Num{G.Mode.off()}}, V.Fact{G.Mode(), A.Num{G.Mode.none()}}], Words(O.Right(many, 1n), ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, G.Mode.off(), cl, U32.sub(6, Me.Ones(O.Right(many, 1n))), ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, c4, sa, ol, li, sl)}

# STATEMENT. c4 is the pages that the program has now
def Answers() -> Type:
  @+k: Bool -> @+t: Bool -> @+e: Bool -> @+h: Bool -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+s: U32 -> @+fp: U32 -> @+pd: U32 -> @+fx: U32 -> @+w: U32 -> @+pc: U32 -> @+many: U32 -> @+ba: U32 -> @+live: U32 -> @+gd: U32 -> @+ho: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+fu: U32 -> @+sh: U32 -> @+nd: U32 -> @+md: U32 -> @+cl: U32 -> @+le: U32 -> @+ep: U32 -> @+c0: U32 -> @+c3: U32 -> @+c4: U32 -> @+r16: U32 -> @+r18: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+r28: U32 -> @+up: U32 -> @+pg: U32 -> @+sa: U32 -> @+ol: U32 -> @+li: U32 -> @+sl: U32 -> @+i: U32 -> @+j: U32 -> 
    {U32.is_ge(c4, Need(ba, cl, many, pc)) == k : Bool} -> {U32.is_lt(cl, 3) == t : Bool} -> {U32.is_ne(Bool.pick(U32, t, many, O.Right(many, 1n)), 0) == e : Bool} -> {U32.is_ge(c4, Need(ba, Bool.pick(U32, t, U32.add(cl, 1), cl), Bool.pick(U32, t, many, O.Right(many, 1n)), Bool.pick(U32, t, Piece.of(U32.add(cl, 1)), pc))) == h : Bool} ->
      A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, fp, pd, fx, w, pc), Areas(links)), vs) -> V.All(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, bs) -> R.Miss(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, i, j) ->
        R.Ends(Me.Code.run(G.Group.slice(G.Pieces.answer()), n, 0, 0, vs, bs), Answered(k, t, e, h, s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)

# Whether there may be pieces
# ---------------------------

# the lane counts them, and their first page after a collection
def Counted(+s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32) -> V.Cells():
  Words(Most(w, le, ep), Up.new(r24, r16, sa), live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl)

# f: the function that the program goes on in. e: some lane may help. k: there is memory for all. Then the lane collects, else it asks the host
def Wanted(e: Bool, k: Bool, +f: Sh.Exp, +m: Maybe<&2, Me.St>, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +links: Nat, +s: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +pc: U32, +many: U32, +ba: U32, +live: U32, +gd: U32, +ho: U32, +b0: U32, +b1: U32, +b2: U32, +b3: U32, +b4: U32, +b5: U32, +fu: U32, +sh: U32, +nd: U32, +md: U32, +cl: U32, +le: U32, +ep: U32, +c0: U32, +c3: U32, +c4: U32, +r16: U32, +r18: U32, +r20: U32, +r22: U32, +r23: U32, +r24: U32, +r26: U32, +r27: U32, +r28: U32, +up: U32, +pg: U32, +sa: U32, +ol: U32, +li: U32, +sl: U32, +i: U32, +j: U32) -> Data:
  match e k:
    case False{} _:
      R.Ends(m, R.State{Nil{}, Words(Most(w, le, ep), ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl)}, vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)
    case True{} True{}:
      T.Until(m, G.Collect(f, Sh.Exp.at{3, f}), R.State{Nil{}, Counted(s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl)}, n, vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)
    case True{} False{}:
      R.Ends(m, Asked(s, fp, pd, fx, w, pc, Most(w, le, ep), Up.new(r24, r16, sa), live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), vs, Facts(s, fp, pd, fx, w, pc), bs, Areas(links), s, i, j)

# STATEMENT
def Wants() -> Type:
  @+e: Bool -> @+k: Bool -> @+f: Sh.Exp -> @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+links: Nat -> @+n: U32 -> @+s: U32 -> @+fp: U32 -> @+pd: U32 -> @+fx: U32 -> @+w: U32 -> @+pc: U32 -> @+many: U32 -> @+ba: U32 -> @+live: U32 -> @+gd: U32 -> @+ho: U32 -> @+b0: U32 -> @+b1: U32 -> @+b2: U32 -> @+b3: U32 -> @+b4: U32 -> @+b5: U32 -> @+fu: U32 -> @+sh: U32 -> @+nd: U32 -> @+md: U32 -> @+cl: U32 -> @+le: U32 -> @+ep: U32 -> @+c0: U32 -> @+c3: U32 -> @+c4: U32 -> @+r16: U32 -> @+r18: U32 -> @+r20: U32 -> @+r22: U32 -> @+r23: U32 -> @+r24: U32 -> @+r26: U32 -> @+r27: U32 -> @+r28: U32 -> @+up: U32 -> @+pg: U32 -> @+sa: U32 -> @+ol: U32 -> @+li: U32 -> @+sl: U32 -> @+i: U32 -> @+j: U32 -> 
    {U32.is_ne(Most(w, le, ep), 0) == e : Bool} -> {U32.is_ge(pg, Need(Up.new(r24, r16, sa), cl, Most(w, le, ep), pc)) == k : Bool} ->
      A.Areas.fine(Areas(links)) -> L.Room(vs) -> L.Has.all(V.Un(Facts(s, fp, pd, fx, w, pc), Areas(links)), vs) -> V.All(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, bs) -> R.Miss(Words(many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl), Areas(links), s, i, j) ->
        Wanted(e, k, f, Me.Code.run(G.Group.slice(G.Pieces.want(f)), n, 0, 0, vs, bs), n, vs, bs, links, s, fp, pd, fx, w, pc, many, ba, live, gd, ho, b0, b1, b2, b3, b4, b5, fu, sh, nd, md, cl, le, ep, c0, c3, c4, r16, r18, r20, r22, r23, r24, r26, r27, r28, up, pg, sa, ol, li, sl, i, j)
