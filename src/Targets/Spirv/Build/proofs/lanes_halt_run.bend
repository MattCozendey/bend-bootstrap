# The way into a stop: the run of Halt
# ====================================
#
# The run of Halt of ../../Machine/group.bend, up to the collection (../../Machine/proofs/halt.bend), said once for all words of the first lane: what it writes, and that each other word stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/halt.bend as H
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/slot_view.bend as Sw
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw

# the words that Halt reads or writes, as Words of ../../Machine/proofs/halt_text.bend has them
type Vals is Data:
  Vals{la: U32, gd: U32, ho: U32, many: U32, us: U32, fu: U32, aw: U32, ep: U32, md: U32, ec: U32, cl: U32, r24: U32, pg: U32, r16: U32, r18: U32, r20: U32, r22: U32, r26: U32, r23: U32, r27: U32, sa: U32, li: U32, ol: U32, ga: U32, sl: U32, st: U32}

def Before(q: Vals) -> V.Cells():
  match q:
    case Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st)

def After(q: Vals, +me: U32, +m: U32, +pc: U32, +wi: U32) -> R.State:
  match q:
    case Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)

# the code of Halt before the collection
def Part() -> Sh.Code:
  G.Seq(H.Asks(), H.Stops())

# what has to be known: the words are there, for the first lane
def Ready(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32) -> Data:
  Gc.And(Sw.Small(two), Gc.And(Le.Room(vs), Gc.And(Le.Has.all(V.Un(Ht.Facts(0, me, m, pc, wi), Ln.Areas(Ln.Halves(two))), vs), V.All(Before(q), Ln.Areas(Ln.Halves(two)), 0, bs))))

def Done(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers) -> Data:
  {T.Code(Part(), n, vs, bs) == Some{Me.St{Le.Puts(V.Un(R.State.us(After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}

def ends(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +i: U32, +j: U32, h: Ready(q, vs, bs, two, n, me, m, pc, wi), +mi: R.Miss(Before(q), Ln.Areas(Ln.Halves(two)), 0, i, j)) -> R.Ends(T.Code(Part(), n, vs, bs), After(q, me, m, pc, wi), vs, Ht.Facts(0, me, m, pc, wi), bs, Ln.Areas(Ln.Halves(two)), 0, i, j):
  match q h mi:
    case Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{+sm, Tuple{+r, Tuple{+ha, +al}}} +mi0:
      R.go(Part(), n, Nil{}, vs, Ht.Facts(0, me, m, pc, wi), Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), bs, Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), Ln.Areas(Ln.Halves(two)), 0, i, j, r, Ln.fine(two, sm),
        (ha, ({==}, (V.known(Ht.Facts(0, me, m, pc, wi), vs, G.Base(), Ar.Num{0}, Ln.Areas(Ln.Halves(two)), ha, {==}), al))), mi0, H.goes(Ln.Halves(two), 0, me, m, pc, wi, la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st))

# LEMMA: the run, and the words that it leaves
def got(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +i: U32, +j: U32, h: Ready(q, vs, bs, two, n, me, m, pc, wi), +mi: R.Miss(Before(q), Ln.Areas(Ln.Halves(two)), 0, i, j)) -> Sigma<&2, &2, Mm.Buffers, cs => K.P2(Done(q, vs, bs, two, n, me, m, pc, wi, cs), V.All(R.State.ps(After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs))>:
  Mw.got.of(T.Code(Part(), n, vs, bs), After(q, me, m, pc, wi), vs, Ht.Facts(0, me, m, pc, wi), bs, Ln.Areas(Ln.Halves(two)), i, j, ends(q, vs, bs, two, n, me, m, pc, wi, i, j, h, mi))

# LEMMA: a word that Halt does not write stays
def kept(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +i: U32, +j: U32, h: Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Done(q, vs, bs, two, n, me, m, pc, wi, cs), +mi: R.Miss(Before(q), Ln.Areas(Ln.Halves(two)), 0, i, j)) -> C.Kept(bs, cs, i, j):
  Mw.kept.of(T.Code(Part(), n, vs, bs), After(q, me, m, pc, wi), vs, Ht.Facts(0, me, m, pc, wi), bs, cs, Le.Puts(V.Un(R.State.us(After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs), Ln.Areas(Ln.Halves(two)), i, j, d, ends(q, vs, bs, two, n, me, m, pc, wi, i, j, h, mi))

# LEMMA: then the collection runs
def then(+q: Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +f: Sh.Exp, +d: Done(q, vs, bs, two, n, me, m, pc, wi, cs)) ->
  {Me.Code.run(G.Group.slice(G.Halt(f)), n, 0, 0, vs, bs) == T.Code(G.Collect(f, Sh.Exp.at{3, f}), n, Le.Puts(V.Un(R.State.us(After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs), cs) : Maybe<&2, Me.St>}:
  +c = G.Collect(f, Sh.Exp.at{3, f})
  +ws = Le.Puts(V.Un(R.State.us(After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs)
  Equal.trans(Maybe<&2, Me.St>, T.Code(T.Then(Part(), c), n, vs, bs), T.Goes(T.Code(Part(), n, vs, bs), c, n), T.Code(c, n, ws, cs), T.then(Part(), c, n, vs, bs, {==}),
    Equal.cong(Maybe<&2, Me.St>, Maybe<&2, Me.St>, x => T.Goes(x, c, n), T.Code(Part(), n, vs, bs), Some{Me.St{ws, cs}}, d))
