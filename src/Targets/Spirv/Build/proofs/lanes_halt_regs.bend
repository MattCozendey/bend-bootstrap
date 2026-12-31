# The way into a stop: the registers
# ==================================
#
# The registers of the first lane after Halt of ../../Machine/group.bend are those of a stop (Halted.regs of lanes_now.bend). Halt writes the low halves only, so the high halves have to be 0 before.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../Link/proofs/grow.bend as Gw
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_make_places.bend as Mp
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_start.bend as Hs

def Read(+bs: Mm.Buffers, +j: U32, +x: U32) -> Data:
  {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}

# What Halt decides
# -----------------

# how the last stop of a turn collects: 1 at once, 2 twice; and the bytes before the old space that hold no cell
def Way(q: Hr.Vals, +me: U32, +m: U32, +pc: U32, +wi: U32) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la)

def Hole(q: Hr.Vals, +me: U32, +m: U32, +pc: U32, +wi: U32) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho)

# where the old space of the stop starts, and where the new one does. x: how it collects
def From(q: Hr.Vals, +x: U32) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Ht.Base(gd, x)

def To(q: Hr.Vals, +x: U32, +me: U32) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Me.Pick(Ht.Grounded(gd, x), U32.add(gd, Ht.Nursery(me, cl)), G.Old.bytes())

# the gaps, in words. h: the bytes of the hole
def Gone(q: Hr.Vals, +h: U32, +m: U32, +pc: U32) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      O.Right(Ht.Gaps(h, many, us, aw, r16, r18, sa, li, m, pc), 3n)

# those are the numbers of o, z and gaps
def Means(+q: Hr.Vals, +me: U32, +m: U32, +pc: U32, +wi: U32, +o: Nat, +z: Nat, +gaps: Nat) -> Data:
  Gc.And({From(q, Way(q, me, m, pc, wi)) == S.Bytes(o) : U32}, Gc.And({To(q, Way(q, me, m, pc, wi), me) == S.Bytes(z) : U32}, {Gone(q, Hole(q, me, m, pc, wi), m, pc) == Gr.U(gaps) : U32}))

# The words before it
# -------------------

# the registers of the first lane, whose high halves are 0
def Regs.before(+nn: Lr.Nums, +bs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>) -> Data:
  Gc.And(S.Space.at(nn, bs, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Gc.And(Read(bs, 21, 0), Read(bs, 57, 0)))

# all addresses are in a memory of at most 65535 pages
def Nears(+hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +o: Nat, +z: Nat) -> Data:
  Gc.And(Mn.Near(hp), Gc.And(Mn.Near(l), Gc.And(Mn.Near(top), Gc.And(Mn.Near(start), Gc.And(Mn.Near(lim), Gc.And(Mn.Near(o), Mn.Near(z)))))))

# what Halt reads there
def Vals.are(q: Hr.Vals, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat) -> Data:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Gc.And({r16 == S.Bytes(hp) : U32}, Gc.And({r18 == S.Bytes(l) : U32}, Gc.And({r24 == S.Bytes(top) : U32}, Gc.And({sa == S.Bytes(start) : U32}, {li == S.Bytes(lim) : U32}))))

def one.word(+bs: Mm.Buffers, +j: U32, +x: U32, +y: U32, +a: Read(bs, j, x), +b: Read(bs, j, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 0, j), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, j), Some{x}, a), b))

# LEMMA: they are the addresses of the places
def vals(q: Hr.Vals, +nn: Lr.Nums, +bs: Mm.Buffers, +two: Nat, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, +al: V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bs), sp: S.Space.at(nn, bs, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Vals.are(q, hp, l, top, start, lim):
  match q al sp:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +al0 Tuple{Tuple{+a8, Tuple{+a9, Tuple{_, Tuple{_, Tuple{+a12, _}}}}}, Tuple{+a20, Tuple{_, Tuple{_, Tuple{+a25, _}}}}}:
      (one.word(bs, 16, r16, S.Bytes(hp), K.p2.fst(Read(bs, 16, r16), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 16) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 16, Ar.Num{r16}, Ln.Areas(Ln.Halves(two)), 0, bs, al0, {==})), Mp.low(nn, hp, bs, 8n, a8)),
        (one.word(bs, 18, r18, S.Bytes(l), K.p2.fst(Read(bs, 18, r18), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 18) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 18, Ar.Num{r18}, Ln.Areas(Ln.Halves(two)), 0, bs, al0, {==})), Mp.low(nn, l, bs, 9n, a9)),
          (one.word(bs, 24, r24, S.Bytes(top), K.p2.fst(Read(bs, 24, r24), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 24) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 24, Ar.Num{r24}, Ln.Areas(Ln.Halves(two)), 0, bs, al0, {==})), Mp.low(nn, top, bs, 12n, a12)),
            (one.word(bs, 40, sa, S.Bytes(start), K.p2.fst(Read(bs, 40, sa), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 40) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 40, Ar.Num{sa}, Ln.Areas(Ln.Halves(two)), 0, bs, al0, {==})), Mp.low(nn, start, bs, 20n, a20)),
              one.word(bs, 50, li, S.Bytes(lim), K.p2.fst(Read(bs, 50, li), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 50) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 50, Ar.Num{li}, Ln.Areas(Ln.Halves(two)), 0, bs, al0, {==})), Mp.low(nn, lim, bs, 25n, a25))))))

# The words after it
# ------------------

# a word that Halt does not write
def stay(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +j: U32, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +g1: {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, j) == True{} : Bool}, +fr: {Mw.Free(Hr.Before(q), 0n, j, Ln.Areas(Ln.Halves(two))) == True{} : Bool}) ->
  {Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    Hr.kept(q, vs, bs, two, n, me, m, pc, wi, cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j), h, d, Mw.misses(Hr.Before(q), 0n, j, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), g1, {==}, fr)))

# the words that it does not write
def Same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, 0, 17) == Me.Read(bs, 0, 17) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 19) == Me.Read(bs, 0, 19) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 21) == Me.Read(bs, 0, 21) : Maybe<&2, U32>}, Gc.And(Read(cs, 23, 0), Gc.And({Me.Read(cs, 0, 25) == Me.Read(bs, 0, 25) : Maybe<&2, U32>}, Gc.And(Read(cs, 27, 0), Gc.And({Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 30) == Me.Read(bs, 0, 30) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 31) == Me.Read(bs, 0, 31) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 41) == Me.Read(bs, 0, 41) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 43) == Me.Read(bs, 0, 43) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 45) == Me.Read(bs, 0, 45) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 51) == Me.Read(bs, 0, 51) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 54) == Me.Read(bs, 0, 54) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 55) == Me.Read(bs, 0, 55) : Maybe<&2, U32>}, {Me.Read(cs, 0, 57) == Me.Read(bs, 0, 57) : Maybe<&2, U32>}))))))))))))))))

def same(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +al: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> Same(bs, cs):
  match q h d al:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h0 +d0 +al0:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 17, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 19, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 21, h0, d0, sm, {==}, {==}), (K.p2.fst(Read(cs, 23, 0), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 23) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 23, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==})), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 25, h0, d0, sm, {==}, {==}), (K.p2.fst(Read(cs, 27, 0), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 27) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 27, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==})), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 28, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 29, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 30, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 31, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 41, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 43, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 45, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 51, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 54, h0, d0, sm, {==}, {==}), (stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 55, h0, d0, sm, {==}, {==}), stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 57, h0, d0, sm, {==}, {==})))))))))))))))))

# and those that it writes, or only reads
def Lows(+cs: Mm.Buffers, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gaps: Nat) -> Data:
  Gc.And(Read(cs, 16, S.Bytes(hp)), Gc.And(Read(cs, 18, S.Bytes(l)), Gc.And(Read(cs, 20, S.Bytes(o)), Gc.And(Read(cs, 22, 0), Gc.And(Read(cs, 24, S.Bytes(top)), Gc.And(Read(cs, 26, 0), Gc.And(Read(cs, 40, S.Bytes(start)), Gc.And(Read(cs, 42, S.Bytes(o)), Gc.And(Read(cs, 44, Gr.U(gaps)), Gc.And(Read(cs, 50, S.Bytes(lim)), Read(cs, 56, S.Bytes(z))))))))))))

def lows(q: Hr.Vals, +cs: Mm.Buffers, +two: Nat, +me: U32, +m: U32, +pc: U32, +wi: U32, +hp: Nat, +l: Nat, +top: Nat, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gaps: Nat, +al: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs), a: Vals.are(q, hp, l, top, start, lim), w: Means(q, me, m, pc, wi, o, z, gaps)) -> Lows(cs, hp, l, top, start, lim, o, z, gaps):
  match q al a w:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +al0 Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+e4, +e5}}}} Tuple{+eo, Tuple{+ez, +eg}}:
      ((%e1 : Read(cs, 16, _); K.p2.fst(Read(cs, 16, r16), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 16) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 16, Ar.Num{r16}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), ((%e2 : Read(cs, 18, _); K.p2.fst(Read(cs, 18, r18), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 18) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 18, Ar.Num{r18}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), ((%eo : Read(cs, 20, _); K.p2.fst(Read(cs, 20, Ht.Base(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la))), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 20) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 20, Ar.Num{Ht.Base(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la))}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), (K.p2.fst(Read(cs, 22, 0), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 22) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 22, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==})), ((%e3 : Read(cs, 24, _); K.p2.fst(Read(cs, 24, r24), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 24) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 24, Ar.Num{r24}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), (K.p2.fst(Read(cs, 26, 0), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 26) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 26, Ar.Num{0}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==})), ((%e4 : Read(cs, 40, _); K.p2.fst(Read(cs, 40, sa), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 40) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 40, Ar.Num{sa}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), ((%eo : Read(cs, 42, _); K.p2.fst(Read(cs, 42, Ht.Base(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la))), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 42) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 42, Ar.Num{Ht.Base(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la))}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), ((%eg : Read(cs, 44, _); K.p2.fst(Read(cs, 44, O.Right(Ht.Gaps(Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, aw, r16, r18, sa, li, m, pc), 3n)), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 44) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 44, Ar.Num{O.Right(Ht.Gaps(Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), many, us, aw, r16, r18, sa, li, m, pc), 3n)}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), ((%e5 : Read(cs, 50, _); K.p2.fst(Read(cs, 50, li), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 50) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 50, Ar.Num{li}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==}))), (%ez : Read(cs, 56, _); K.p2.fst(Read(cs, 56, Me.Pick(Ht.Grounded(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la)), U32.add(gd, Ht.Nursery(me, cl)), G.Old.bytes())), {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 56) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 56, Ar.Num{Me.Pick(Ht.Grounded(gd, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la)), U32.add(gd, Ht.Nursery(me, cl)), G.Old.bytes())}, Ln.Areas(Ln.Halves(two)), 0, cs, al0, {==})))))))))))))

def zero(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, s: {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, x: Read(bs, j, 0)) -> Read(cs, j, 0):
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Some{0}, s, x)

def num.has(+nn: Lr.Nums, +k: Nat, +cs: Mm.Buffers, +i: Nat, +f: Mn.Fits(k), x: {Me.Read(cs, 0, Ls.At(i)) == Some{Gr.U(k)} : Maybe<&2, U32>}, y: {Me.Read(cs, 0, U32.add(Ls.At(i), 1)) == Some{0} : Maybe<&2, U32>}) -> Ls.Has(nn, Nt.Wd.num{k}, cs, 0, i):
  (U32.from_nat(k), (0, (Gw.num.is(nn, k, f), ((%Equal.sym(U32, U32.from_nat(k), Gr.U(k), Nu.u32.from(k)) : {Me.Read(cs, 0, Ls.At(i)) == Some{_} : Maybe<&2, U32>}; x), y))))

def num.high(+nn: Lr.Nums, +bs: Mm.Buffers, h: Ls.Has(nn, Nt.Wd.num{0n}, bs, 0, 22n)) -> Read(bs, 45, 0):
  match h:
    case (+lo, (+hi, (+r0, (_, +y)))):
      %Tn.num.re.hi(nn, 0n, lo, hi, r0) : Read(bs, 45, _)
      y

# LEMMA: from the words
def regs.of(+nn: Lr.Nums, +bs: Mm.Buffers, +cs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, +o: Nat, +z: Nat, +gaps: Nat, be: Regs.before(nn, bs, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), sa: Same(bs, cs), lo: Lows(cs, hp, l, top, start, lim, o, z, gaps), ne: Nears(hp, l, top, start, lim, o, z), +nd: Mn.Near(od), +fg: Mn.Fits(gaps)) ->
  N.Halted.regs(nn, cs, start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  match be sa lo ne:
    case Tuple{Tuple{Tuple{+a8, Tuple{+a9, Tuple{_, Tuple{_, Tuple{+a12, Tuple{_, Tuple{+a14, Tuple{+a15, _}}}}}}}}, Tuple{+a20, Tuple{+a21, Tuple{+a22, Tuple{+a25, +a27}}}}}, Tuple{+z21, +z57}}
      Tuple{+s17, Tuple{+s19, Tuple{+s21, Tuple{+s23, Tuple{+s25, Tuple{+s27, Tuple{+s28, Tuple{+s29, Tuple{+s30, Tuple{+s31, Tuple{+s41, Tuple{+s43, Tuple{+s45, Tuple{+s51, Tuple{+s54, Tuple{+s55, +s57}}}}}}}}}}}}}}}}
      Tuple{+w16, Tuple{+w18, Tuple{+w20, Tuple{+w22, Tuple{+w24, Tuple{+w26, Tuple{+w40, Tuple{+w42, Tuple{+w44, Tuple{+w50, +w56}}}}}}}}}}
      Tuple{+n1, Tuple{+n2, Tuple{+n3, Tuple{+n4, Tuple{+n5, Tuple{+n6, +n7}}}}}}:
      ((Mp.has(nn, hp, cs, 8n, n1, w16, zero(bs, cs, 17, s17, Mp.high(nn, hp, bs, 8n, n1, a8))), (Mp.has(nn, l, cs, 9n, n2, w18, zero(bs, cs, 19, s19, Mp.high(nn, l, bs, 9n, n2, a9))),
          (Mp.has(nn, o, cs, 10n, n6, w20, zero(bs, cs, 21, s21, z21)), (Mp.has(nn, 0n, cs, 11n, {==}, w22, s23),
            (Mp.has(nn, top, cs, 12n, n3, w24, zero(bs, cs, 25, s25, Mp.high(nn, top, bs, 12n, n3, a12))), (Mp.has(nn, 0n, cs, 13n, {==}, w26, s27),
              (Mp.stays(nn, Nt.Wd.adr{end}, bs, cs, 14n, s28, s29, a14), (Mp.stays(nn, next, bs, cs, 15n, s30, s31, a15), Unit{})))))))),
        (Mp.has(nn, start, cs, 20n, n4, w40, zero(bs, cs, 41, s41, Mp.high(nn, start, bs, 20n, n4, a20))), (Mp.has(nn, o, cs, 21n, n6, w42, zero(bs, cs, 43, s43, Mp.high(nn, od, bs, 21n, nd, a21))),
          (num.has(nn, gaps, cs, 22n, fg, w44, zero(bs, cs, 45, s45, num.high(nn, bs, a22))), (Mp.has(nn, lim, cs, 25n, n5, w50, zero(bs, cs, 51, s51, Mp.high(nn, lim, bs, 25n, n5, a25))),
            (Mp.stays(nn, Nt.Wd.adr{base}, bs, cs, 27n, s54, s55, a27), Mp.has(nn, z, cs, 28n, n7, w56, zero(bs, cs, 57, s57, z57))))))))

def ready.small(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi)) -> Sw.Small(two):
  (sm, _) = h
  sm

def ready.all(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi)) -> V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bs):
  (_, (_, (_, al))) = h
  al

def before.space(+nn: Lr.Nums, +bs: Mm.Buffers, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, h: Regs.before(nn, bs, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)) -> S.Space.at(nn, bs, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)):
  (s, _) = h
  s

# LEMMA: the registers of the first lane after Halt are those of a stop
def regs(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +nn: Lr.Nums, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: List<&2, Gc.Spot>, +olds: List<&2, Gc.Spot>, +o: Nat, +z: Nat, +gaps: Nat, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +al: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs),
  +be: Regs.before(nn, bs, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), +w: Means(q, me, m, pc, wi, o, z, gaps), +ne: Nears(hp, l, top, start, lim, o, z), +nd: Mn.Near(od), +fg: Mn.Fits(gaps)) -> N.Halted.regs(nn, cs, start, lim, base, o, z, gaps, Gc.Regs{hp, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top, 0n, end, next}):
  regs.of(nn, bs, cs, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, o, z, gaps, be, same(q, vs, bs, two, n, me, m, pc, wi, cs, h, d, ready.small(q, vs, bs, two, n, me, m, pc, wi, h), al), lows(q, cs, two, me, m, pc, wi, hp, l, top, start, lim, o, z, gaps, al, vals(q, nn, bs, two, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, ready.all(q, vs, bs, two, n, me, m, pc, wi, h), before.space(nn, bs, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, be)), w), ne, nd, fg)
