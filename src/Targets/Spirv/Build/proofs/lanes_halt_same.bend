# The way into a stop: the words that stay
# ========================================
#
# Halt of ../../Machine/group.bend leaves the pages, the arrays and the words of the checkpoint as they are. So the machine has all that the state of a stop says (Machine of lanes_halt_memory.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/halt_text.bend as Ht
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/spares.bend as Sp
import ../../Machine/proofs/writes.bend as Wr
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/turn.bend as Tn
import ../../Code/impl.bend as Cd
import ./lanes_state.bend as S
import ./lanes_ground.bend as E
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_links.bend as Ln
import ./lanes_make_words.bend as Mw
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_regs.bend as Hg
import ../../Link/proofs/cells.bend as Ce
import ../../../../Compiler/Native/proofs/view.bend as Vi

# Whole buffers
# -------------

# LEMMA: Halt writes only control
def others(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +k: U32, e: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), w: {Sp.Spares(Hr.Part(), k) == True{} : Bool}) -> {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}:
  Sp.spares(Hr.Part(), k, w)(n)(vs)(bs)(Le.Puts(V.Un(R.State.us(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs))(cs)(e)

def size.same(+bs: Mm.Buffers, +cs: Mm.Buffers, +k: U32, e: {Mm.Buffers.at(cs, k) == Mm.Buffers.at(bs, k) : Maybe<&2, Mm.Buffer>}) -> {Wr.Size(cs, k) == Wr.Size(bs, k) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => Wr.Size.of(m), Mm.Buffers.at(cs, k), Mm.Buffers.at(bs, k), e)

# The pages and the arrays
# ------------------------

# the registers that count the pages
def Counted(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, 0, 32) == Me.Read(bs, 0, 32) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 33) == Me.Read(bs, 0, 33) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 34) == Me.Read(bs, 0, 34) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 35) == Me.Read(bs, 0, 35) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 36) == Me.Read(bs, 0, 36) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 37) == Me.Read(bs, 0, 37) : Maybe<&2, U32>}, Gc.And({Me.Read(cs, 0, 38) == Me.Read(bs, 0, 38) : Maybe<&2, U32>}, {Me.Read(cs, 0, 39) == Me.Read(bs, 0, 39) : Maybe<&2, U32>})))))))

def pages(q: Hr.Vals, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +me: U32, +m: U32, +pc: U32, +wi: U32, +a: V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bs), +z: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> {Me.Read(cs, 0, 34) == Me.Read(bs, 0, 34) : Maybe<&2, U32>}:
  match q a z:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +a0 +z0:
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 34), Some{pg}, Me.Read(bs, 0, 34), K.p2.fst({Me.Read(cs, 0, 34) == Some{pg} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 34) == True{} : Bool}, V.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), 0n, 34, Ar.Num{pg}, Ln.Areas(Ln.Halves(two)), 0, cs, z0, {==})),
        Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 34), Some{pg}, K.p2.fst({Me.Read(bs, 0, 34) == Some{pg} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, 34) == True{} : Bool}, V.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), 0n, 34, Ar.Num{pg}, Ln.Areas(Ln.Halves(two)), 0, bs, a0, {==}))))

def counted(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +g: {Me.Read(cs, 0, 34) == Me.Read(bs, 0, 34) : Maybe<&2, U32>}) -> Counted(bs, cs):
  match q h d:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h0 +d0:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 32, h0, d0, sm, {==}, {==}), (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 33, h0, d0, sm, {==}, {==}), (g, (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 35, h0, d0, sm, {==}, {==}), (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 36, h0, d0, sm, {==}, {==}), (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 37, h0, d0, sm, {==}, {==}), (Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 38, h0, d0, sm, {==}, {==}), Hg.stay(q0, vs, bs, two, n, me, m, pc, wi, cs, 39, h0, d0, sm, {==}, {==}))))))))

def moved(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +x: U32, s: {Me.Read(cs, 0, j) == Me.Read(bs, 0, j) : Maybe<&2, U32>}, h: {Me.Read(bs, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, j) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Some{x}, s, h)

def counts(+bs: Mm.Buffers, +cs: Mm.Buffers, +p: Nat, +co: Counted(bs, cs), e: {Wr.Size(cs, 1) == Wr.Size(bs, 1) : Maybe<&2, U32>}, h: Ls.Counts(True{}, bs, 1, 16n, p)) -> Ls.Counts(True{}, cs, 1, 16n, p):
  match co h:
    case Tuple{s0, Tuple{s1, Tuple{s2, Tuple{s3, _}}}} Tuple{+k, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{Tuple{+d1, +d2}, Tuple{+d3, +d4}}}}}}:
      (k, (a, (b, (Equal.trans(Maybe<&2, U32>, Wr.Size(cs, 1), Wr.Size(bs, 1), Some{U32.mul(U32.from_nat(k), 16384)}, e, c), ((moved(bs, cs, 32, U32.from_nat(p), s0, d1), moved(bs, cs, 33, 0, s1, d2)), (moved(bs, cs, 34, U32.from_nat(k), s2, d3), moved(bs, cs, 35, 0, s3, d4)))))))

def arrays(+bs: Mm.Buffers, +cs: Mm.Buffers, +nn: Lr.Nums, +fw: Nt.Wd, +co: Counted(bs, cs), +e: {Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, h: Ls.Arrays(fw, nn, bs)) -> Ls.Arrays(fw, nn, cs):
  match co h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{s4, Tuple{s5, Tuple{s6, s7}}}}}}} Tuple{+ws, Tuple{+k, Tuple{+a, Tuple{+b, Tuple{+c, Tuple{Tuple{+d1, +d2}, Tuple{+d3, +d4}}}}}}}:
      (Tn.words.same.buf(Nt.Flat.ws(fw), nn, bs, cs, 2, 0n, e, ws), (k, (a, (b, (Equal.trans(Maybe<&2, U32>, Wr.Size(cs, 2), Wr.Size(bs, 2), Some{U32.mul(U32.from_nat(k), 16384)}, size.same(bs, cs, 2, e), c),
        ((moved(bs, cs, 36, Ls.Shown(Lr.Nums.has_host(nn), Nt.Flat.pages(fw)), s4, d1), moved(bs, cs, 37, 0, s5, d2)), (moved(bs, cs, 38, Ls.Shown(Lr.Nums.has_host(nn), k), s6, d3), moved(bs, cs, 39, 0, s7, d4))))))))

def arrays.go(+bs: Mm.Buffers, +cs: Mm.Buffers, +nn: Lr.Nums, +m0: List<&2, Nt.Wd>, +end: Nat, +co: Counted(bs, cs), +e1: {Mm.Buffers.at(cs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, +e2: {Mm.Buffers.at(cs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>},
  h: Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m0, Nt.Flat.at()), nn, bs), S.Arrays.zero(bs, Nt.Mem.get(m0, Nt.Flat.at()))), Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, Nt.Page.words()) : Nat}, Ls.Counts(True{}, bs, 1, 16n, p))))) ->
  Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m0, Nt.Flat.at()), nn, cs), S.Arrays.zero(cs, Nt.Mem.get(m0, Nt.Flat.at()))), Hp.Ex(Nat, p => Gc.And({end == Nat.mul(p, Nt.Page.words()) : Nat}, Ls.Counts(True{}, cs, 1, 16n, p)))):
  ((a, az), (+p, (x, c))) = h
  ((arrays(bs, cs, nn, Nt.Mem.get(m0, Nt.Flat.at()), co, e2, a), Ce.flat.zero.move(bs, cs, Vi.Wds.length(Nt.Flat.ws(Nt.Mem.get(m0, Nt.Flat.at()))), e2, az)), (p, (x, counts(bs, cs, p, co, size.same(bs, cs, 1, e1), c))))

# The links
# ---------

def addr(+two: Nat, +i: Nat) -> {Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i)) == U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)) : U32}:
  Equal.trans(U32, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Ln.place(two, 0n, Ln.Halves(two), i, Ln.halves(two)), Gr.nat(Sl.Slice.links(two), i))

def link.free(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +i: Nat, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +g1: {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(i)) == True{} : Bool}, +fr: {Mw.Free(Hr.Before(q), 1n, Gr.U(i), Ln.Areas(Ln.Halves(two))) == True{} : Bool}) -> {S.Link(cs, two, Gr.U(i)) == S.Link(bs, two, Gr.U(i)) : Maybe<&2, U32>}:
  %addr(two, i) : {Me.Read(cs, 0, _) == Me.Read(bs, 0, _) : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i))) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i))) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    Hr.kept(q, vs, bs, two, n, me, m, pc, wi, cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i)), h, d, Mw.misses(Hr.Before(q), 1n, Gr.U(i), Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), g1, {==}, fr)))

def link.find(+ps: V.Cells(), +cs: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +al: V.All(ps, Ln.Areas(Ln.Halves(two)), 0, cs), f: {V.Find(ps, 1n, Gr.U(i)) == Some{Ar.Num{x}} : Maybe<&2, Ar.Val>}) -> S.Link.is(cs, two, Gr.U(i), x):
  %addr(two, i) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 1n, Gr.U(i))) == Some{x} : Maybe<&2, U32>}, {Ar.Has(Ln.Areas(Ln.Halves(two)), 1n, Gr.U(i)) == True{} : Bool}, V.find(ps, 1n, Gr.U(i), Ar.Num{x}, Ln.Areas(Ln.Halves(two)), 0, cs, al, f))

# where the checkpoint ends, in the words that Halt reads
def Ends(q: Hr.Vals) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      gd

def ground(q: Hr.Vals, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +me: U32, +m: U32, +pc: U32, +wi: U32, +a: V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bs), +z: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> {S.Link(cs, two, Gr.U(124n)) == S.Link(bs, two, Gr.U(124n)) : Maybe<&2, U32>}:
  match q a z:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +a0 +z0:
      Equal.trans(Maybe<&2, U32>, S.Link(cs, two, Gr.U(124n)), Some{gd}, S.Link(bs, two, Gr.U(124n)), link.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), cs, two, 124n, gd, z0, {==}), Equal.sym(Maybe<&2, U32>, S.Link(bs, two, Gr.U(124n)), Some{gd}, link.find(Ht.Words(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), bs, two, 124n, gd, a0, {==})))

# the word 14 of the lane, the end of its memory, is as it was
def End.same(+bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And({Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}, {Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>})

# LEMMA: the words of the checkpoint are as they were
def Marks.same(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat) -> Data:
  Gc.And({S.Link(cs, two, Gr.U(124n)) == S.Link(bs, two, Gr.U(124n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(58n)) == S.Link(bs, two, Gr.U(58n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(59n)) == S.Link(bs, two, Gr.U(59n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(60n)) == S.Link(bs, two, Gr.U(60n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(61n)) == S.Link(bs, two, Gr.U(61n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(62n)) == S.Link(bs, two, Gr.U(62n)) : Maybe<&2, U32>}, Gc.And({S.Link(cs, two, Gr.U(63n)) == S.Link(bs, two, Gr.U(63n)) : Maybe<&2, U32>}, End.same(bs, cs))))))))

def end.up(+bs: Mm.Buffers, +cs: Mm.Buffers, +h: End.same(bs, cs)) -> E.Ends.up(bs, cs):
  +a = {L.fst({Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}, {Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>}, h) : {Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}}
  +b = {L.snd({Me.Read(cs, 0, 28) == Me.Read(bs, 0, 28) : Maybe<&2, U32>}, {Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>}, h) : {Me.Read(cs, 0, 29) == Me.Read(bs, 0, 29) : Maybe<&2, U32>}}
  +e => +r => l => (e, ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 28), Me.Read(bs, 0, 28), Some{Cd.Low8(e)}, a, K.p2.fst({Me.Read(bs, 0, 28) == Some{Cd.Low8(e)} : Maybe<&2, U32>}, {Me.Read(bs, 0, 29) == Some{0} : Maybe<&2, U32>}, r)), Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 29), Me.Read(bs, 0, 29), Some{0}, b, K.p2.snd({Me.Read(bs, 0, 28) == Some{Cd.Low8(e)} : Maybe<&2, U32>}, {Me.Read(bs, 0, 29) == Some{0} : Maybe<&2, U32>}, r))), (l, K.le.refl(e))))

def lane.free(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +j: U32, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +g1: {Ar.Has(Ln.Areas(Ln.Halves(two)), 0n, j) == True{} : Bool}, +fr: {Mw.Free(Hr.Before(q), 0n, j, Ln.Areas(Ln.Halves(two))) == True{} : Bool}) -> {Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) : Maybe<&2, U32>}:
  K.p2.fst({Me.Read(cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) == Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j)) : Maybe<&2, U32>}, {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>},
    Hr.kept(q, vs, bs, two, n, me, m, pc, wi, cs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), 0, 0n, j), h, d, Mw.misses(Hr.Before(q), 0n, j, Ln.Areas(Ln.Halves(two)), Ln.fine(two, sm), g1, {==}, fr)))

def marks(+q: Hr.Vals, +vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +n: U32, +me: U32, +m: U32, +pc: U32, +wi: U32, +cs: Mm.Buffers, +h: Hr.Ready(q, vs, bs, two, n, me, m, pc, wi), +d: Hr.Done(q, vs, bs, two, n, me, m, pc, wi, cs), +sm: Sw.Small(two), +g: {S.Link(cs, two, Gr.U(124n)) == S.Link(bs, two, Gr.U(124n)) : Maybe<&2, U32>}) -> Marks.same(bs, cs, two):
  match q h d:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +h0 +d0:
      +q0 = {Hr.Vals{la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st} : Hr.Vals}
      (g, (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 58n, h0, d0, sm, {==}, {==}), (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 59n, h0, d0, sm, {==}, {==}), (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 60n, h0, d0, sm, {==}, {==}), (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 61n, h0, d0, sm, {==}, {==}), (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 62n, h0, d0, sm, {==}, {==}), (link.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 63n, h0, d0, sm, {==}, {==}), (lane.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 28, h0, d0, sm, {==}, {==}), lane.free(q0, vs, bs, two, n, me, m, pc, wi, cs, 29, h0, d0, sm, {==}, {==})))))))))

def link.move(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, +i: U32, +x: U32, e: {S.Link(w, two, i) == S.Link(v, two, i) : Maybe<&2, U32>}, h: S.Link.is(v, two, i, x)) -> S.Link.is(w, two, i, x):
  Equal.trans(Maybe<&2, U32>, S.Link(w, two, i), S.Link(v, two, i), Some{x}, e, h)

def regs.move(+y: Rt.Layout, +two: Nat, h: Ss.Here, +bs: Mm.Buffers, +cs: Mm.Buffers, +m0: List<&2, Nt.Wd>, +b: Nat, s: Marks.same(bs, cs, two), r: N.Check.regs(y, two, h, bs, m0, b)) -> N.Check.regs(y, two, h, cs, m0, b):
  match h s r:
    case Ss.Here{_, Gc.Regs{_, _, +from, +to, +top, +full, +end, _}, _, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{+s2, Tuple{+s3, Tuple{+s4, Tuple{+s5, +en}}}}}}} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{x2, Tuple{x3, Tuple{x4, Tuple{x5, Tuple{w, z}}}}}}}}}:
      (a1, (a2, (a3, (a4, (link.move(bs, cs, two, U32.add(G.At.back(), 2), S.Bytes(Gc.Wd.place(from)), s2, x2), (link.move(bs, cs, two, U32.add(G.At.back(), 3), S.Bytes(Gc.Wd.place(to)), s3, x3),
        (link.move(bs, cs, two, U32.add(G.At.back(), 4), S.Bytes(top), s4, x4), (link.move(bs, cs, two, U32.add(G.At.back(), 5), S.Bytes(full), s5, x5), (w, E.ends.go(bs, cs, end, end.up(bs, cs, en), z))))))))))

def mark.a(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: Marks.same(bs, cs, two)) -> {S.Link(cs, two, Gr.U(124n)) == S.Link(bs, two, Gr.U(124n)) : Maybe<&2, U32>}:
  (x, _) = h
  x

def mark.b(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: Marks.same(bs, cs, two)) -> {S.Link(cs, two, Gr.U(58n)) == S.Link(bs, two, Gr.U(58n)) : Maybe<&2, U32>}:
  (_, (x, _)) = h
  x

def mark.c(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, h: Marks.same(bs, cs, two)) -> {S.Link(cs, two, Gr.U(59n)) == S.Link(bs, two, Gr.U(59n)) : Maybe<&2, U32>}:
  (_, (_, (x, _))) = h
  x

# LEMMA: so the checkpoint is as it was
def check(g: N.Prog, +q: Ss.Fix, cells: S.Cells, +ks: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +cs: Mm.Buffers, +d: Ss.Call, +b: Nat, +s: Marks.same(bs, cs, N.Prog.two(g)), h: N.Check.at(g, q, cells, bs, Some{d}, b)) -> N.Check.at(g, q, S.Cells{S.Cells.mem(cells), ks, notes, ss}, cs, Some{d}, b):
  match g cells s h:
    case N.Prog{_, _, +y, _, +two, _} S.Cells{+m0, _, _, _} +s0 Tuple{+h0, Tuple{+a, Tuple{+fw, Tuple{+ws, Tuple{Tuple{t0, ne}, Tuple{t1, Tuple{t2, Tuple{pl, Tuple{wm, Tuple{ti, Tuple{al, Tuple{go, Tuple{re, su}}}}}}}}}}}}}:
      (h0, (a, (fw, (ws, ((link.move(bs, cs, two, G.At.ground(), S.Bytes(b), mark.a(bs, cs, two, s0), t0), ne), (link.move(bs, cs, two, G.At.back(), S.Bytes(a), mark.b(bs, cs, two, s0), t1), (link.move(bs, cs, two, U32.inc(G.At.back()), fw, mark.c(bs, cs, two, s0), t2),
        (pl, (wm, (ti, (al, (go, (regs.move(y, two, h0, bs, cs, m0, b, s0, re), su)))))))))))))

# LEMMA: how the last stop collects
def last(q: Hr.Vals, +cs: Mm.Buffers, +two: Nat, +me: U32, +m: U32, +pc: U32, +wi: U32, +z: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> S.Link.is(cs, two, G.At.last(), Hg.Way(q, me, m, pc, wi)):
  match q z:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +z0:
      link.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), cs, two, 127n, Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), z0, {==})

# the class of the pieces stays too
def Class(q: Hr.Vals) -> U32:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      cl

def class(q: Hr.Vals, +cs: Mm.Buffers, +two: Nat, +me: U32, +m: U32, +pc: U32, +wi: U32, +z: V.All(R.State.ps(Hr.After(q, me, m, pc, wi)), Ln.Areas(Ln.Halves(two)), 0, cs)) -> S.Link.is(cs, two, G.At.class(), Class(q)):
  match q z:
    case Hr.Vals{+la, +gd, +ho, +many, +us, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +z0:
      link.find(R.State.ps(Ht.Stopped(Ht.Last(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), la), Ht.Hole(Ht.Is.last(wi, gd), Ht.At.once(la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi), ho), la, gd, ho, many, us, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st, me, m, pc, wi)), cs, two, 100n, cl, z0, {==})
