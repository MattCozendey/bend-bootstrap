# The first lane from the start of a dispatch to its first turn
# =============================================================
#
# ./lanes_boots_decide.bend takes the words that each part reads as they are when it begins. Here they are those of the start of the dispatch: the answer of the host changes none of the others.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/first_start.bend as Fs
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/decides.bend as Dc
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/boots_given.bend as Bg
import ../../Machine/proofs/boots_hears.bend as Bh
import ../../Machine/proofs/owner_start_text.bend as Yo
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_boots_words.bend as Bw
import ./lanes_boots_decide.bend as De

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# After the host was heard
# ------------------------

# a word that is none of the five stays. i, j: the word j of the buffer i
def kept.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, h: Bh.Told(two, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs, k, hr, al, tw, sh, i, j)) -> C.Kept(bs, cs, i, j):
  match h:
    case Tuple{+ds, Tuple{_, Tuple{_, Tuple{+e, Tuple{_, Tuple{_, +kk}}}}}}:
      %Ie.same.buffers(L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs, ds, T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs), run, e) : C.Kept(bs, _, i, j)
      kk

def kept(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, +mi: R.Miss(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, i, j)) -> C.Kept(bs, cs, i, j):
  kept.of(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, i, j, run, De.hears(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, k, hr, al, tw, sh, i, j, fi, r, ha, aw, mi))

def same(+bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, h: C.Kept(bs, cs, i, j)) -> {Me.Read(cs, i, j) == Me.Read(bs, i, j) : Maybe<&2, U32>}:
  match h:
    case Tuple{+e, _}:
      e

# the known words that are none of the five
def cells(ps: V.Cells(), +two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, +fs: L.Yes(Ie.Frees(ps, Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two))), h: V.All(ps, Y.Areas(two), 0, bs)) -> V.All(ps, Y.Areas(two), 0, cs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{V.Cell{+u, +c, +v}, +rest} Tuple{Tuple{+e, +g}, more}:
      ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, A.Buf(Y.Areas(two), u), A.Addr(Y.Areas(two), 0, u, c)), Me.Read(bs, A.Buf(Y.Areas(two), u), A.Addr(Y.Areas(two), 0, u, c)), Some{A.Real(v, Y.Areas(two))}, same(bs, cs, A.Buf(Y.Areas(two), u), A.Addr(Y.Areas(two), 0, u, c),
          kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, A.Buf(Y.Areas(two), u), A.Addr(Y.Areas(two), 0, u, c), fi, r, ha, aw, run, Ie.misses(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), u, c, Y.Areas(two), 0, fi, g, K.and.l(Ie.Free(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), u, c, Y.Areas(two)), Ie.Frees(rest, Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two)), fs)))), e), g),
        cells(rest, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, fi, r, ha, aw, run, K.and.r(Ie.Free(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), u, c, Y.Areas(two)), Ie.Frees(rest, Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two)), fs), more))

def frees(k: Yo.Ask, +two: Nat, +b: Bool, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32) -> L.Yes(Ie.Frees(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two))):
  match k:
    case Yo.Ask.none{}:
      {==}
    case Yo.Ask.memory{}:
      {==}
    case Yo.Ask.flat{}:
      {==}

# the words of the memory, and the place of the frames
def memory(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, +sa: U32, +x: U32, +o: U32, +i: U32, +j: U32, +fj: Bw.Fits(Sl.Slice.size(two)), h: De.Memory(two, sa, x, o, bs, i, j)) -> De.Memory(two, sa, x, o, cs, i, j):
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{Tuple{+n, Tuple{+hx, Tuple{+ft, Tuple{Tuple{Tuple{+m0, +g0}, Tuple{Tuple{+m1, +g1}, Tuple{Tuple{+m2, +g2}, _}}}, +mi}}}}}:
      Inr{(n, (Equal.trans(Maybe<&2, U32>, Me.Read(cs, 2, 0), Me.Read(bs, 2, 0), Some{x}, same(bs, cs, 2, 0, kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, 2, 0, fi, r, ha, aw, run, Bw.hears.far(two, 2, 0, hr, al, tw, Yo.Ask.num(k), sh, {==}))), hx), (ft,
        (((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, 54), Me.Read(bs, 0, 54), Some{A.Real(A.Ptr{2n, 1920}, Bw.Tops(two))}, same(bs, cs, 0, 54, kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, 0, 54, fi, r, ha, aw, run, Bw.hears(two, 54n, hr, al, tw, Yo.Ask.num(k), sh, fj, {==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), m0), g0),
          ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 1, 128), Me.Read(bs, 1, 128), Some{0}, same(bs, cs, 1, 128, kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, 1, 128, fi, r, ha, aw, run, Bw.hears.far(two, 1, 128, hr, al, tw, Yo.Ask.num(k), sh, {==}))), m1), g1),
            ((Equal.trans(Maybe<&2, U32>, Me.Read(cs, 1, 2046), Me.Read(bs, 1, 2046), Some{o}, same(bs, cs, 1, 2046, kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, 1, 2046, fi, r, ha, aw, run, Bw.hears.far(two, 1, 2046, hr, al, tw, Yo.Ask.num(k), sh, {==}))), m2), g2), Unit{}))), mi))))}

# The pass in which it decides
# ----------------------------

# its board, in the bank that it reads, and its epoch
def Brd(+b: Bool, +wb: U32, +ep: U32) -> V.Cells():
  [V.Cell{1n, Gr.U(Bt.Place(b, 0n)), A.Num{wb}}, V.Cell{1n, Gr.U(47n), A.Num{ep}}]

def brd.frees(k: Yo.Ask, b: Bool, +two: Nat, +hr: U32, +al: U32, +tw: U32, +sh: U32, +wb: U32, +ep: U32) -> L.Yes(Ie.Frees(Brd(b, wb, ep), Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two))):
  match k b:
    case Yo.Ask.none{} True{}:
      {==}
    case Yo.Ask.none{} False{}:
      {==}
    case Yo.Ask.memory{} True{}:
      {==}
    case Yo.Ask.memory{} False{}:
      {==}
    case Yo.Ask.flat{} True{}:
      {==}
    case Yo.Ask.flat{} False{}:
      {==}

def slot(+two: Nat, +bs: Mm.Buffers, +i: Nat, +x: U32, h: V.Holds(1n, Gr.U(i), x, Y.Areas(two), 0, bs)) -> Bt.Slot.is(bs, two, 0n, i, x):
  match h:
    case Tuple{+e, _}:
      %Ln.place(two, 0n, Ln.Halves(two), i, Ln.halves(two)) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}
      e

def slots(+two: Nat, +b: Bool, +bs: Mm.Buffers, +wb: U32, +ep: U32, h: V.All(Brd(b, wb, ep), Y.Areas(two), 0, bs)) -> Bg.Words(bs, two, b, wb, ep):
  match h:
    case Tuple{+h1, Tuple{+h2, _}}:
      (slot(two, bs, Bt.Place(b, 0n), wb, h1), slot(two, bs, 47n, ep, h2))

# WHAT THE PASS GIVES. cs: after the host was heard; a2, s2: the pages of the memory and At.short then
def Begun(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, U32, a2 => Sigma<&2, &2, U32, s2 => K.P2({T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, K.P2({T.Code(G.Group.pass(), 0, vs, bs) == T.Code(Dt.Rest(), 0, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs) : Mst()}, K.P2(V.All(Bh.Words(hr, a2, Bh.Two(k, hr, tw), 0, s2), Y.Areas(two), 0, cs),
    K.P2(K.P2({U32.is_eq(s2, 2) == False{} : Bool}, Either<&2, &2, {a2 == Bh.All(k, hr, al) : U32}, K.P2({U32.is_eq(sh, 2) == True{} : Bool}, {a2 == hr : U32})>), De.Starts(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs, i, j)))))>>>

# from the words cs after the host was heard
def work(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Y.Areas(two), 0, bs), +cq: V.All(Brd(b, wb, ep), Y.Areas(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two), +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, +me: De.Memory(two, sa, x, o, bs, i, j)) -> De.Starts(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs, i, j):
  +us = {L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs) : Vs()}
  +ru = L.room.puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs, r)
  +hu = De.heard(vs, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, r, ha)
  De.last.all(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, us, cs, i, j, x, o, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, fi, ru, hu, cells(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, fi, r, ha, aw, run, frees(k, two, b, hr, al, tw, sh, sa, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), ce),
    De.worked(us, two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, cs, wb, ep, ru, hu, slots(two, b, cs, wb, ep, cells(Brd(b, wb, ep), two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, fi, r, ha, aw, run, brd.frees(k, b, two, hr, al, tw, sh, wb, ep), cq)), oq), memory(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, fi, r, ha, aw, run, sa, x, o, i, j, fs, me))

def begun.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Y.Areas(two), 0, bs), +cq: V.All(Brd(b, wb, ep), Y.Areas(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two), +me: De.Memory(two, sa, x, o, bs, i, j), h: Bh.Told(two, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs, k, hr, al, tw, sh, 3, 0)) -> Begun(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, k, hr, al, tw, sh, sa, vs, bs, i, j):
  match h:
    case Tuple{+cs, Tuple{+a2, Tuple{+s2, Tuple{+run, Tuple{+aw2, Tuple{+w2, _}}}}}}:
      (cs, (a2, (s2, (run, (De.decided(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, fi, r, ha, hf, K.p2.snd(V.Holds(0n, G.Reg.start(), sa, Y.Areas(two), 0, bs), V.All(D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two), 0, bs), ce), run), (aw2, (w2, work(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, i, j, fi, r, ha, aw, ce, cq, oq, fs, hf, sm, run, me))))))))

# LEMMA. i, j: a word that Top does not write
def begun(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Y.Areas(two), 0, bs), +cq: V.All(Brd(b, wb, ep), Y.Areas(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two), +me: De.Memory(two, sa, x, o, bs, i, j)) -> Begun(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, k, hr, al, tw, sh, sa, vs, bs, i, j):
  begun.of(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, k, hr, al, tw, sh, sa, wb, ep, x, o, i, j, fi, r, ha, aw, ce, cq, oq, fs, hf, sm, me, De.hears(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, k, hr, al, tw, sh, 3, 0, fi, r, ha, aw, Bw.hears.far(two, 3, 0, hr, al, tw, Yo.Ask.num(k), sh, {==})))

# The words that the pass leaves
# ------------------------------

def rest.kept.of(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +sa: U32, +us: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +run: {T.Code(Dt.Rest(), 0, us, cs) == Some{Me.St{ws, ds}} : Mst()}, h: De.Starts(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, us, cs, i, j)) -> C.Kept(cs, ds, i, j):
  match h:
    case Tuple{+w2, Tuple{+d2, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+kk, _}}}}}}}}}}}}:
      %Ie.same.buffers(ws, w2, ds, d2, T.Code(Dt.Rest(), 0, us, cs), run, e) : C.Kept(cs, _, i, j)
      kk

def both(+as: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32, +j: U32, h: C.Kept(as, bs, i, j), g: C.Kept(bs, cs, i, j)) -> C.Kept(as, cs, i, j):
  match h g:
    case Tuple{+e1, +z1} Tuple{+e2, +z2}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(cs, i, j), Me.Read(bs, i, j), Me.Read(as, i, j), e2, e1), Equal.trans(Maybe<&2, U32>, W.Size(cs, i), W.Size(bs, i), W.Size(as, i), z2, z1))

# LEMMA. i, j: a word that is in none of the lists
def pass.kept(+two: Nat, +b: Bool, +q: Bool, +tn: U32, +w: U32, +se: U32, +rd: U32, +cl: U32, +pc: U32, +kp: U32, +ax: U32, +sp: U32, +ac: U32, +f: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +k: Yo.Ask, +hr: U32, +al: U32, +tw: U32, +sh: U32, +sa: U32, +wb: U32, +ep: U32, +x: U32, +o: U32, +ws: Vs(), +ds: Mm.Buffers, +i: U32, +j: U32, +fi: A.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(De.Began(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac), Y.Areas(two)), vs), +aw: V.All(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, bs), +ce: V.All(Con{V.Cell{0n, G.Reg.start(), A.Num{sa}}, D.Words(r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7)}, Y.Areas(two), 0, bs), +cq: V.All(Brd(b, wb, ep), Y.Areas(two), 0, bs), +oq: Either<&2, &2, {Bg.Same(wb, ep) == False{} : Bool}, {U32.and(wb, 29) == 0 : U32}>, +fs: Bw.Fits(Sl.Slice.size(two)), +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>}, +sm: Sw.Small(two), +run: {T.Code(G.Owner.start(), 0, L.Puts(V.Un(De.Met.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), bs) == Some{Me.St{L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs}} : Mst()}, +e: {T.Code(Dt.Rest(), 0, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs) == Some{Me.St{ws, ds}} : Mst()},
  +mi: R.Miss(Bh.Words(hr, al, tw, Yo.Ask.num(k), sh), Y.Areas(two), 0, i, j), +me: De.Memory(two, sa, x, o, bs, i, j)) -> C.Kept(bs, ds, i, j):
  both(bs, cs, ds, i, j, kept(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, i, j, fi, r, ha, aw, run, mi), rest.kept.of(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, sa, L.Puts(V.Un(De.Heard.sets(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7), Y.Areas(two)), vs), cs, ws, ds, i, j, e, work(two, b, q, tn, w, se, rd, cl, pc, kp, ax, sp, ac, f, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, vs, bs, cs, k, hr, al, tw, sh, sa, wb, ep, x, o, i, j, fi, r, ha, aw, ce, cq, oq, fs, hf, sm, run, me)))
