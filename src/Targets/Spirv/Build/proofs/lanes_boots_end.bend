# The end of a dispatch for the first lane, before the call
# =========================================================
#
# It has no entry and no parked place. So it keeps its machine, says an empty board, turns its bank (../../Machine/proofs/first_end.bend), and speaks to the others and to the host (./lanes_end_first.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32.bend as U3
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
import ./lanes_boots_begin.bend as Bg2
import ./lanes_boots_pass.bend as Bp
import ./lanes_boots_start.bend as Bs
import ./lanes_boots_given.bend as Gi
import ./lanes_idle_after.bend as Af
import ./lanes_boots_opens.bend as Op
import ./lanes_boots_near.bend as Ne
import ../../Machine/proofs/cells.bend as C2
import ./lanes_still.bend as Q2
import ./lanes_idle_slice.bend as Ls
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_prelude.bend as Pe
import ./lanes_idle_lane.bend as Ll
import ../../Machine/proofs/width_text.bend as Wt
import ./lanes_idle_words.bend as Wd
import ../../Machine/proofs/first_end.bend as Fe
import ../../Machine/proofs/report_text.bend as Rt
import ./lanes_end_first.bend as Of
import ./lanes_end_words.bend as Ew
import ./lanes_end_there.bend as Et
import ../../Machine/proofs/owner_text.bend as Tx
import ../../Machine/proofs/banks_text.bend as Bn
import ./lanes_epoch.bend as Lep
import ./lanes_boots_at.bend as Vt
import ./lanes_idle_law.bend as Iw
import ./lanes_idle_ready.bend as Rd
import ./lanes_boots_loop.bend as Bl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/rooms.bend as Ro
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/back_flat.bend as Bf
import ./lanes_boots.bend as B
import ./lanes_boards.bend as Bo
import ./lanes_idle_board.bend as Rb
import ./lanes_boots_act.bend as Act
import ../../Model/proofs/up.bend as Up
import ../../Link/proofs/boot.bend as Lb
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/order.bend as Oo
import ../../../../Shared/proofs/order_inc.bend as Oi
import ./lanes_boots_run.bend as Br
import ./lanes_idle_clock.bend as Ck
import ./lanes_first.bend as Fi
import ./lanes_first_turn.bend as Ft
import ./lanes_epoch.bend as Le
import ./lanes_idle_apart.bend as Ap
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/spares.bend as Sp

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def RS(+two: Nat) -> A.Areas():
  Rt.Areas(Y.Halves(two))

# Up to its last words
# --------------------

# what the slice has before. sp, lo, rd: of the variables; v0 to v4: the machine in them. a0 to p: as in ../../Machine/proofs/idle_end.bend
type Old is Data:
  Old{sp: U32, lo: U32, rd: U32, v0: U32, v1: U32, v2: U32, v3: U32, v4: U32, a0: U32, a1: U32, a2: U32, a3: U32, a4: U32, q45: U32, q20: U32, q21: U32, q22: U32, q44: U32, q103: U32, q48: U32, ct: U32, y0: U32, w: Rt.Recs, wk: U32, fl: U32, ep: U32, old: U32, o0: U32, o1: U32, o2: U32, o3: U32, o4: U32, p: U32}

def Old.vars(+two: Nat, +b: Bool, r: Old) -> V.Facts():
  match r:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      Ie.Facts(0, b, 0, sp, lo, 0, 0, rd, Gr.U(two), v0, v1, v2, v3, v4)

def Old.cells(+b: Bool, r: Old) -> V.Cells():
  match r:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, w, wk, fl, ep, old, o0, o1, o2, o3, o4)

# and what it has then
def New.cells(+b: Bool, r: Old) -> V.Cells():
  match r:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      Ie.Words(v0, v1, v2, v3, v4, 0, 0, 0, sp, 0, rd, U32.xor(q48, 1), ct, y0, b, w, wk, fl, ep, old, Rt.Said(Rt.Free(0, 0, wk, fl, p), 0, Rt.Full(0, fl), Rt.Pages(0, Rt.Rec(w, 11n), ep, old, lo), ep), o1, o2, o3, o4)

def Old.pieces(+two: Nat, +b: Bool, r: Old, +bs: Mm.Buffers) -> Data:
  match r:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {Me.Read(bs, 0, Ie.Piece.at(Y.Halves(two), b)) == Some{p} : Maybe<&2, U32>}

def Old.sets(+b: Bool, r: Old) -> V.Facts():
  match r:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p)

def Old.end(+two: Nat, +b: Bool, +r: Old, +vs: Vs()) -> Vs():
  L.Puts(V.Un(Old.sets(b, r), RS(two)), vs)

# before the end
def Stands(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers) -> Data:
  K.P2(Bw.Fits(Sl.Slice.size(two)), K.P2(Sw.Small(two), K.P2({Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, K.P2(L.Room(vs), K.P2(L.Has.all(V.Un(Old.vars(two, b, r), RS(two)), vs), K.P2(V.All(Old.cells(b, r), RS(two), 0, bs), Old.pieces(two, b, r, bs)))))))

# c: when only its last words are left
def Told(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +c: Mm.Buffers, +i: U32, +j: U32) -> Data:
  K.P2({T.Code(G.Group.end(), 0, vs, bs) == T.Code(G.Owner.end(), 0, Old.end(two, b, r, vs), c) : Mst()}, K.P2(R.Sure(Old.sets(b, r), vs, Old.vars(two, b, r), New.cells(b, r), c, RS(two), 0), K.P2(C.Kept(bs, c, i, j), Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c))))

def first.le(+two: Nat) -> Gc.Le(Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two))):
  K.le.add(Sl.Slice.size(two), Nat.mul(63n, Sl.Slice.size(two)))

# a word behind the slice
def nots.past(ps: V.Cells(), +two: Nat, +j: Nat, +le: Gc.Le(Sl.Slice.size(two), j), +h: L.Yes(Bw.In(ps))) -> Bw.Nots(ps, two, j):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{+r, +q, +x}, +rest}:
      +i = K.and.l(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), Bw.In(rest), h)
      +o = Ap.Off(two, r, q)
      (Ap.more.ne(Nat.is_eq(j, o), j, o, {==}, K.le.trans(1n+o, Sl.Slice.size(two), j, Ap.off.in(two, r, q, K.lt.le(U32.to_nat(q), 128n, No.lt.nat(q, 128, K.and.r(Nat.is_lt(r, 2n), U32.is_lt(q, 128), i)))), le)),
        nots.past(rest, two, j, le, K.and.r(Nat.is_lt(r, 2n) && U32.is_lt(q, 128), Bw.In(rest), h)))

# the count of the lanes is behind all slices
def counts(+ps: V.Cells(), +two: Nat, +f: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +fs: Bw.Fits(Sl.Slice.size(two)), +h: L.Yes(Bw.In(ps))) -> R.Miss(ps, RS(two), 0, 0, Ie.Count.at(0, 0, Gr.U(two))):
  +j = Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 0n)
  +z = Sl.Slice.size(two)
  +fj = {(%Equal.sym(Nat, Nat.add(Nat.mul(64n, z), 0n), Nat.mul(64n, z), K.add.zero(Nat.mul(64n, z))) : Bw.Fits(_); Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, z), f)) : Bw.Fits(j)}
  %Equal.sym(U32, Ie.Count.at(0, 0, Gr.U(two)), Gr.U(j), Wd.count.is(two, 0n)) : R.Miss(ps, RS(two), 0, 0, _)
  Bw.misses(ps, two, j, fs, fj, h, nots.past(ps, two, j, K.le.trans(z, Nat.mul(64n, z), j, first.le(two), K.le.add(Nat.mul(64n, z), 0n)), h))

# q: a word behind the machine
def piece.miss(+ps: V.Cells(), +two: Nat, +q: U32, +hq: {A.Has(RS(two), 1n, q) == True{} : Bool}, +sm: Sw.Small(two), +f: L.Yes(Ie.Free(ps, 1n, q, RS(two))), +e: {A.Buf(RS(two), 1n) == 0 : U32}) -> R.Miss(ps, RS(two), 0, 0, U32.add(Gr.U(Nat.double(Y.Halves(two))), q)):
  +a = Ie.misses(ps, 1n, q, RS(two), 0, Ln.fine(two, sm), hq, f)
  %Gr.zero.l(U32.add(Gr.U(Nat.double(Y.Halves(two))), q)) : R.Miss(ps, RS(two), 0, 0, _)
  a

# the word of the pieces is none of those that it writes
def pieces.miss(b: Bool, +r: Old, +two: Nat, +sm: Sw.Small(two)) -> R.Miss(Old.cells(b, r), RS(two), 0, 0, Ie.Piece.at(Y.Halves(two), b)):
  match b r:
    case True{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      piece.miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, True{}, w, wk, fl, ep, old, o0, o1, o2, o3, o4), two, 53, {==}, sm, {==}, {==})
    case False{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      piece.miss(Ie.Words(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, False{}, w, wk, fl, ep, old, o0, o1, o2, o3, o4), two, 52, {==}, sm, {==}, {==})

def ins(b: Bool, +r: Old, +two: Nat) -> L.Yes(Bw.In(Old.cells(b, r))):
  match b r:
    case True{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}
    case False{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}

# as Told, with the last question open: whose words come now
def Told.lane(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +c: Mm.Buffers, +i: U32, +j: U32) -> Data:
  K.P2({T.Code(G.Group.end(), 0, vs, bs) == T.Code(Ie.Last(), 0, Old.end(two, b, r, vs), c) : Mst()}, K.P2(R.Sure(Old.sets(b, r), vs, Old.vars(two, b, r), New.cells(b, r), c, RS(two), 0), K.P2(C.Kept(bs, c, i, j), Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c))))

def told.owner(+two: Nat, +b: Bool, r: Old, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32, +sm: Sw.Small(two), +rm: L.Room(vs), h: Sigma<&2, &2, Mm.Buffers, c => Told.lane(two, b, r, vs, bs, c, i, j)>) -> Sigma<&2, &2, Mm.Buffers, c => Told(two, b, r, vs, bs, c, i, j)>:
  match r h:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Tuple{+c, Tuple{+e, Tuple{+su, +k}}}:
      (c, (Equal.trans(Mst(), T.Code(G.Group.end(), 0, vs, bs), T.Code(Ie.Last(), 0, Fe.Vars.end(vs, Y.Halves(two), b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), c), T.Code(G.Owner.end(), 0, Fe.Vars.end(vs, Y.Halves(two), b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), c), e, Fe.owner(vs, bs, Y.Halves(two), 0, 0, b, 0, sp, lo, 0, 0, rd, Gr.U(two), v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, {==}, Ln.fine(two, sm), rm, c, su)), (su, k)))

def told.lane(+two: Nat, +b: Bool, r: Old, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32, +sm: Sw.Small(two), +rm: L.Room(vs), +ha: L.Has.all(V.Un(Old.vars(two, b, r), RS(two)), vs), +al: V.All(Old.cells(b, r), RS(two), 0, bs), +hp: Old.pieces(two, b, r, bs), +mi: R.Miss(Old.cells(b, r), RS(two), 0, i, j), +mc: R.Miss(Old.cells(b, r), RS(two), 0, 0, Ie.Count.at(0, 0, Gr.U(two))),
  +mp: R.Miss(Old.cells(b, r), RS(two), 0, 0, Ie.Piece.at(Y.Halves(two), b))) -> Sigma<&2, &2, Mm.Buffers, c => Told.lane(two, b, r, vs, bs, c, i, j)>:
  match r ha al hp mi mc mp:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +ha +al +hp +mi +mc +mp:
      Fe.told(vs, bs, Y.Halves(two), 0, 0, b, 0, sp, lo, 0, 0, rd, Gr.U(two), v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p, i, j, Ie.none(U32.is_eq(y0, 6)), hp, Ln.fine(two, sm), rm, ha, al, mc, mi, mp)

# LEMMA. The end of the first lane up to its last words. i, j: any other word
def told(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +i: U32, +j: U32, +mi: R.Miss(Old.cells(b, r), RS(two), 0, i, j), h: Stands(two, b, r, vs, bs)) -> Sigma<&2, &2, Mm.Buffers, c => Told(two, b, r, vs, bs, c, i, j)>:
  match h:
    case Tuple{+fs, Tuple{+sm, Tuple{+f, Tuple{+rm, Tuple{+ha, Tuple{+al, +hp}}}}}}:
      told.owner(two, b, r, vs, bs, i, j, sm, rm, told.lane(two, b, r, vs, bs, i, j, sm, rm, ha, al, hp, mi, counts(Old.cells(b, r), two, f, fs, ins(b, r, two)), pieces.miss(b, r, two, sm)))

# Its last words
# --------------

def facts.move(r: Old, v: Of.Vals, +two: Nat, +b: Bool, +k: Nat, +vs: Vs(), +rm: L.Room(vs), h: L.Has.all(Of.Facts(v, two, b, k), vs)) -> L.Has.all(Of.Facts(v, two, b, k), Old.end(two, b, r, vs)):
  match r v h:
    case Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} Of.Vals{+m, +tn, +lf, +ag, +en} Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, _}}}}}}}}}}:
      (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Rel(), Gr.U(Sl.Slice.links(two)), rm, {==}, h0), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Base(), 0, rm, {==}, h1), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Bank(), Me.Bit(b), rm, {==}, h2), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Mode(), m, rm, {==}, h3), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Vars(), Gr.U(Bn.Pow(k)), rm, {==}, h4), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, Ma.Two(), Gr.U(two), rm, {==}, h5), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Turns(), tn, rm, {==}, h6), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, Ma.Left(), lf, rm, {==}, h7), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Aged(), ag, rm, {==}, h8), (L.knows(V.Un(Ie.Sets(b, 0, sp, lo, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p), RS(two)), vs, G.Ent(), en, rm, {==}, h9), Unit{}))))))))))

# THE END. 2^k lanes take part. v: the mode and the numbers of the turns. c: before its last words. zs: at the end. w: what c has where those words come
def Whole(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers) -> Data:
  K.P2(Stands(two, b, r, vs, bs), K.P2(Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c), K.P2({T.Code(G.Group.end(), 0, vs, bs) == T.Code(G.Owner.end(), 0, Old.end(two, b, r, vs), c) : Mst()}, K.P2(V.All(New.cells(b, r), RS(two), 0, c), K.P2(C2.All(Of.Cells(w), 0, Of.Links(two), c), K.P2(Et.Longs(two, c),
    K.P2(K.P2(L.Room(Old.end(two, b, r, vs)), L.Has.all(Of.Facts(v, two, b, k), Old.end(two, b, r, vs))), K.P2(Gc.Le(k, 6n), Of.Ran(w, v, two, b, k, Old.end(two, b, r, vs), c, zs)))))))))

def Whole.some(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat) -> Data:
  Sigma<&2, &2, Of.Words, w => Sigma<&2, &2, Mm.Buffers, c => Sigma<&2, &2, Mm.Buffers, zs => Whole(two, b, r, vs, bs, v, k, w, c, zs)>>>

def whole.ran(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +st: Stands(two, b, r, vs, bs), +ch: Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c), +e: {T.Code(G.Group.end(), 0, vs, bs) == T.Code(G.Owner.end(), 0, Old.end(two, b, r, vs), c) : Mst()}, +new: V.All(New.cells(b, r), RS(two), 0, c), +al: C2.All(Of.Cells(w), 0, Of.Links(two), c), +g: Et.Longs(two, c), +rm: L.Room(Old.end(two, b, r, vs)), +ha: L.Has.all(Of.Facts(v, two, b, k), Old.end(two, b, r, vs)), +hk: Gc.Le(k, 6n),
  h: Hp.Ex(Mm.Buffers, zs => Of.Ran(w, v, two, b, k, Old.end(two, b, r, vs), c, zs))) -> Whole.some(two, b, r, vs, bs, v, k):
  match h:
    case Tuple{+zs, +ran}:
      (w, (c, (zs, (st, (ch, (e, (new, (al, (g, ((rm, ha), (hk, ran)))))))))))

def whole.words(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +c: Mm.Buffers, +sm: Sw.Small(two), +st: Stands(two, b, r, vs, bs), +ch: Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c), +e: {T.Code(G.Group.end(), 0, vs, bs) == T.Code(G.Owner.end(), 0, Old.end(two, b, r, vs), c) : Mst()}, +new: V.All(New.cells(b, r), RS(two), 0, c), +g: Et.Longs(two, c), +rm: L.Room(Old.end(two, b, r, vs)), +ha: L.Has.all(Of.Facts(v, two, b, k), Old.end(two, b, r, vs)), +hk: Gc.Le(k, 6n), h: Hp.Ex(Of.Words, w => C2.All(Of.Cells(w), 0, Of.Links(two), c))) -> Whole.some(two, b, r, vs, bs, v, k):
  match h:
    case Tuple{+w, +al}:
      whole.ran(two, b, r, vs, bs, v, k, w, c, st, ch, e, new, al, g, rm, ha, hk, Of.ran(w, v, two, b, k, Old.end(two, b, r, vs), c, hk, sm, rm, ha, al))

def whole.told(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +sm: Sw.Small(two), +rm: L.Room(vs), +st: Stands(two, b, r, vs, bs), +g: Et.Longs(two, bs), +ha: L.Has.all(Of.Facts(v, two, b, k), vs), +hk: Gc.Le(k, 6n), h: Sigma<&2, &2, Mm.Buffers, c => Told(two, b, r, vs, bs, c, 0, 1)>) -> Whole.some(two, b, r, vs, bs, v, k):
  match h:
    case Tuple{+c, Tuple{+e, Tuple{Tuple{_, Tuple{_, Tuple{_, +new}}}, Tuple{Tuple{_, +s}, +ch}}}}:
      +g2 = Et.longs.move(two, bs, c, s, g)
      whole.words(two, b, r, vs, bs, v, k, c, sm, st, ch, e, new, g2, L.room.puts(V.Un(Old.sets(b, r), RS(two)), vs, rm), facts.move(r, v, two, b, k, vs, rm, ha), hk, Of.words(two, c, g2))

def one.nots(b: Bool, +r: Old, +two: Nat) -> Bw.Nots(Old.cells(b, r), two, 1n):
  match b r:
    case True{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))
    case False{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))

def whole.of(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +g: Et.Longs(two, bs), +ha: L.Has.all(Of.Facts(v, two, b, k), vs), +hk: Gc.Le(k, 6n), +st: Stands(two, b, r, vs, bs), h: Stands(two, b, r, vs, bs)) -> Whole.some(two, b, r, vs, bs, v, k):
  match h:
    case Tuple{+fs, Tuple{+sm, Tuple{_, Tuple{+rm, _}}}}:
      whole.told(two, b, r, vs, bs, v, k, sm, rm, st, g, ha, hk, told(two, b, r, vs, bs, 0, 1, Bw.misses(Old.cells(b, r), two, 1n, fs, {==}, ins(b, r, two), one.nots(b, r, two)), st))

# LEMMA. The first lane ends
def whole(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +g: Et.Longs(two, bs), +ha: L.Has.all(Of.Facts(v, two, b, k), vs), +hk: Gc.Le(k, 6n), +st: Stands(two, b, r, vs, bs)) -> Whole.some(two, b, r, vs, bs, v, k):
  whole.of(two, b, r, vs, bs, v, k, g, ha, hk, st, st)

# Which words stay
# ----------------

def told.kept(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +c: Mm.Buffers, +i: U32, +j: U32, +ch: Fe.Chain(vs, Old.end(two, b, r, vs), 0, bs, c), h: Sigma<&2, &2, Mm.Buffers, d => Told(two, b, r, vs, bs, d, i, j)>) -> C.Kept(bs, c, i, j):
  match h:
    case Tuple{+d, Tuple{_, Tuple{_, Tuple{+k, +cd}}}}:
      %Fe.chain.same(vs, Old.end(two, b, r, vs), 0, bs, c, d, ch, cd) : C.Kept(bs, _, i, j)
      k

# the word p of the slice i
def last.kept(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +p: Nat, +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +nl: {Of.May(i, two, b, p) == False{} : Bool}, h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> {Me.Read(zs, 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p))) == Me.Read(c, 0, Gr.U(Nat.add(Nat.mul(i, Sl.Slice.size(two)), p))) : Maybe<&2, U32>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, Tuple{+g, Tuple{Tuple{+rm, +ha}, Tuple{+hk, +ran}}}}}}}}:
      +z = Sl.Slice.size(two)
      %Gr.add.nat(Nat.mul(i, z), p) : {Me.Read(zs, 0, _) == Me.Read(c, 0, _) : Maybe<&2, U32>}
      Of.mine.same(p, i, two, b, c, zs, nl, Of.mine.at(z, p, i, two, b, c, zs, K.le.lt(p, z, hp), Of.mine(w, v, i, two, b, k, Old.end(two, b, r, vs), c, zs, hk, rm, g, ha, al, hi, ran)))

def first.kept(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +j: Nat, +mi: R.Miss(Old.cells(b, r), RS(two), 0, 0, Gr.U(j)), h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> {Me.Read(c, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}:
  match h:
    case Tuple{+st, Tuple{+ch, _}}:
      K.p2.fst({Me.Read(c, 0, Gr.U(j)) == Me.Read(bs, 0, Gr.U(j)) : Maybe<&2, U32>}, {W.Size(c, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, told.kept(two, b, r, vs, bs, c, 0, Gr.U(j), ch, told(two, b, r, vs, bs, 0, Gr.U(j), mi, st)))

def whole.fits(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> K.P2(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}):
  match h:
    case Tuple{Tuple{+fs, Tuple{_, Tuple{+f, _}}}, _}:
      (fs, f)

# LEMMA. A word of the first slice that no list has
def quiet(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +no: Bw.Nots(Old.cells(b, r), two, p), +nl: {Of.May(0n, two, b, p) == False{} : Bool}, +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, zs, p):
  +fs = K.p2.fst(Bw.Fits(Sl.Slice.size(two)), {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, whole.fits(two, b, r, vs, bs, v, k, w, c, zs, h))
  +fj = Ne.fits.at(two, p, fs, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.succ(p, p, K.le.refl(p)), hp))
  Equal.sym(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(p)), Me.Read(bs, 0, Gr.U(p)), Equal.trans(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(p)), Me.Read(c, 0, Gr.U(p)), Me.Read(bs, 0, Gr.U(p)), last.kept(two, b, r, vs, bs, v, k, w, c, zs, 0n, p, {==}, hp, nl, h), first.kept(two, b, r, vs, bs, v, k, w, c, zs, p, Bw.misses(Old.cells(b, r), two, p, fs, fj, ins(b, r, two), no), h)))

# and the slices of the others
def slice.words(n: Nat, +two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +q1: Nat, +hq: Gc.Le(2n+q1, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Af.Words.kept(n, Nat.mul(1n+q1, Sl.Slice.size(two)), bs, zs):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +z = Sl.Slice.size(two)
      +j = Nat.add(Nat.mul(1n+q1, z), p)
      +fs = K.p2.fst(Bw.Fits(z), {Nu.fits(Nm.n30(), Nat.mul(64n, z)) == True{} : Bool}, whole.fits(two, b, r, vs, bs, v, k, w, c, zs, h))
      +f30 = K.p2.snd(Bw.Fits(z), {Nu.fits(Nm.n30(), Nat.mul(64n, z)) == True{} : Bool}, whole.fits(two, b, r, vs, bs, v, k, w, c, zs, h))
      +le = Ls.inside(1n+q1, two, p, hq, hn)
      +fj = Nu.fits.more(Nm.n30(), 2n, j, Nu.fits.le(Nm.n30(), j, Nat.mul(64n, z), K.le.trans(j, 1n+j, Nat.mul(64n, z), K.le.succ(j, j, K.le.refl(j)), le), f30))
      +up = K.le.trans(z, Nat.mul(1n+q1, z), j, K.le.add(z, Nat.mul(q1, z)), K.le.add(Nat.mul(1n+q1, z), p))
      (Equal.trans(Maybe<&2, U32>, Me.Read(zs, 0, Gr.U(j)), Me.Read(c, 0, Gr.U(j)), Me.Read(bs, 0, Gr.U(j)), last.kept(two, b, r, vs, bs, v, k, w, c, zs, 1n+q1, p, hq, hn, {==}, h), first.kept(two, b, r, vs, bs, v, k, w, c, zs, j, Bw.misses(Old.cells(b, r), two, j, fs, fj, ins(b, r, two), nots.past(Old.cells(b, r), two, j, up, ins(b, r, two))), h)),
        slice.words(p, two, b, r, vs, bs, v, k, w, c, zs, q1, hq, K.le.trans(p, 1n+p, z, K.le.succ(p, p, K.le.refl(p)), hn), h))

def slices(m: Nat, +two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +hm: Gc.Le(m, 64n), +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Af.Slices.kept(m, 0n, two, bs, zs):
  match m:
    case 0n:
      Unit{}
    case 1n:
      (Inl{{==}}, Unit{})
    case 2n++q1:
      (Inr{slice.words(Sl.Slice.size(two), two, b, r, vs, bs, v, k, w, c, zs, q1, hm, K.le.refl(Sl.Slice.size(two)), h)}, slices(1n+q1, two, b, r, vs, bs, v, k, w, c, zs, K.le.trans(1n+q1, 2n+q1, 64n, K.le.succ(q1, q1, K.le.refl(q1)), hm), h))

# the other buffers are the same ones
def run.of(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Sigma<&2, &2, Vs(), xv => {T.Code(G.Group.end(), 0, vs, bs) == Some{Me.St{xv, zs}} : Mst()}>:
  match h:
    case Tuple{_, Tuple{_, Tuple{+e, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ran, _}}}}}}}}}:
      (L.Puts(Tx.Told(b), Old.end(two, b, r, vs)), Equal.trans(Mst(), T.Code(G.Group.end(), 0, vs, bs), T.Code(G.Owner.end(), 0, Old.end(two, b, r, vs), c), Some{Me.St{L.Puts(Tx.Told(b), Old.end(two, b, r, vs)), zs}}, e, ran))

def buffer.first(+vs: Vs(), +ws: Vs(), +bs: Mm.Buffers, +c: Mm.Buffers, +i: U32, +o1: {Sp.Spares(Ma.Machine.save(), i) == True{} : Bool}, +o2: {Sp.Spares(G.Report(), i) == True{} : Bool}, +o3: {Sp.Spares(Ie.Keeps(), i) == True{} : Bool}, h: Fe.Chain(vs, ws, 0, bs, c)) -> {Mm.Buffers.at(c, i) == Mm.Buffers.at(bs, i) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{+c1, Tuple{+c2, Tuple{+r1, Tuple{+r2, +r3}}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c, i), Mm.Buffers.at(c2, i), Mm.Buffers.at(bs, i), Sp.spares(Ie.Keeps(), i, o3)(0)(ws)(c2)(ws)(c)(r3), Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(c2, i), Mm.Buffers.at(c1, i), Mm.Buffers.at(bs, i), Sp.spares(G.Report(), i, o2)(0)(vs)(c1)(ws)(c2)(r2), Sp.spares(Ma.Machine.save(), i, o1)(0)(vs)(bs)(vs)(c1)(r1)))

def buffer(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: U32, +o1: {Sp.Spares(Ma.Machine.save(), i) == True{} : Bool}, +o2: {Sp.Spares(G.Report(), i) == True{} : Bool}, +o3: {Sp.Spares(Ie.Keeps(), i) == True{} : Bool}, +o4: {Sp.Spares(G.Owner.end(), i) == True{} : Bool}, h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> {Mm.Buffers.at(zs, i) == Mm.Buffers.at(bs, i) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{_, Tuple{+ch, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ran, _}}}}}}}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(zs, i), Mm.Buffers.at(c, i), Mm.Buffers.at(bs, i), Sp.spares(G.Owner.end(), i, o4)(0)(Old.end(two, b, r, vs))(c)(L.Puts(Tx.Told(b), Old.end(two, b, r, vs)))(zs)(ran), buffer.first(vs, Old.end(two, b, r, vs), bs, c, i, o1, o2, o3, ch))

def buffers(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> K.P2({Mm.Buffers.at(zs, 1) == Mm.Buffers.at(bs, 1) : Maybe<&2, Mm.Buffer>}, K.P2({Mm.Buffers.at(zs, 2) == Mm.Buffers.at(bs, 2) : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.at(zs, 3) == Mm.Buffers.at(bs, 3) : Maybe<&2, Mm.Buffer>})):
  (buffer(two, b, r, vs, bs, v, k, w, c, zs, 1, {==}, {==}, {==}, {==}, h), (buffer(two, b, r, vs, bs, v, k, w, c, zs, 2, {==}, {==}, {==}, {==}, h), buffer(two, b, r, vs, bs, v, k, w, c, zs, 3, {==}, {==}, {==}, {==}, h)))

# Words that no list has
# ----------------------

# the lists have words of the machine below 16 only, and the word 42, which stays
def Lows(ps: V.Cells()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{0n, +q, _}, rest}:
      (Nat.is_lt(U32.to_nat(q), 16n) || Nat.is_eq(U32.to_nat(q), 42n)) && Lows(rest)
    case Con{V.Cell{1n, _, _}, rest}:
      Lows(rest)
    case Con{V.Cell{2n+_, _, _}, _}:
      False{}

def lows(b: Bool, +r: Old) -> {Lows(Old.cells(b, r)) == True{} : Bool}:
  match b r:
    case True{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}
    case False{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p}:
      {==}

def low.not(z: Bool, +q: Nat, +p: Nat, +h: Gc.Le(16n, p), +nold: {Nat.is_eq(p, 42n) == False{} : Bool}, +e: {Nat.is_lt(q, 16n) == z : Bool}, o: {(z || Nat.is_eq(q, 42n)) == True{} : Bool}) -> {Nat.is_eq(p, q) == False{} : Bool}:
  match z:
    case True{}:
      Ne.above(q, p, K.le.trans(1n+q, 16n, p, K.lt.le(q, 16n, e), h))
    case False{}:
      %Equal.sym(Nat, q, 42n, K.eq.nat(q, 42n, o)) : {Nat.is_eq(p, _) == False{} : Bool}
      nold

def nots.low(ps: V.Cells(), +two: Nat, +p: Nat, +h: Gc.Le(16n, p), +g: Gc.Le(1n+p, Sl.Slice.links(two)), +nold: {Nat.is_eq(p, 42n) == False{} : Bool}, +ok: {Lows(ps) == True{} : Bool}) -> Bw.Nots(ps, two, p):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{0n, +q, +x}, +rest}:
      +a = Nat.is_lt(U32.to_nat(q), 16n) || Nat.is_eq(U32.to_nat(q), 42n)
      (low.not(Nat.is_lt(U32.to_nat(q), 16n), U32.to_nat(q), p, h, nold, {==}, K.and.l(a, Lows(rest), ok)), nots.low(rest, two, p, h, g, nold, K.and.r(a, Lows(rest), ok)))
    case Con{V.Cell{1n, +q, +x}, +rest}:
      +o = Sl.Slice.links(two)
      (K.lt.ne(p, Nat.add(o, U32.to_nat(q)), K.le.lt(p, Nat.add(o, U32.to_nat(q)), K.le.trans(1n+p, o, Nat.add(o, U32.to_nat(q)), g, K.le.add(o, U32.to_nat(q))))), nots.low(rest, two, p, h, g, nold, ok))
    case Con{V.Cell{2n+(+n), +q, +x}, +rest}:
      K.ff(Bw.Nots(Con{V.Cell{2n+n, q, x}, rest}, two, p), ok)

# the word i behind the machine is in none
def Free.link(ps: V.Cells(), +i: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{V.Cell{0n, +q, _}, rest}:
      Nat.is_lt(U32.to_nat(q), 128n) && Free.link(rest, i)
    case Con{V.Cell{1n, +q, _}, rest}:
      Bool.not(Nat.is_eq(i, U32.to_nat(q))) && Free.link(rest, i)
    case Con{V.Cell{2n+_, _, _}, _}:
      False{}

def nots.link(ps: V.Cells(), +two: Nat, +i: Nat, +ok: {Free.link(ps, i) == True{} : Bool}) -> Bw.Nots(ps, two, Nat.add(Sl.Slice.links(two), i)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{V.Cell{0n, +q, +x}, +rest}:
      (Ne.high.not(two, i, U32.to_nat(q), K.lt.le(U32.to_nat(q), 128n, K.and.l(Nat.is_lt(U32.to_nat(q), 128n), Free.link(rest, i), ok))), nots.link(rest, two, i, K.and.r(Nat.is_lt(U32.to_nat(q), 128n), Free.link(rest, i), ok)))
    case Con{V.Cell{1n, +q, +x}, +rest}:
      (Ne.of.left(two, i, U32.to_nat(q), Ne.not.of(Nat.is_eq(i, U32.to_nat(q)), K.and.l(Bool.not(Nat.is_eq(i, U32.to_nat(q))), Free.link(rest, i), ok))), nots.link(rest, two, i, K.and.r(Bool.not(Nat.is_eq(i, U32.to_nat(q))), Free.link(rest, i), ok)))
    case Con{V.Cell{2n+(+n), +q, +x}, +rest}:
      K.ff(Bw.Nots(Con{V.Cell{2n+n, q, x}, rest}, two, Nat.add(Sl.Slice.links(two), i)), ok)

def sub.low(p: Nat, o: Nat, h: Gc.Le(1n+p, o)) -> {Nat.sub(p, o) == 0n : Nat}:
  match p o h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ _:
      {==}
    case 1n+q 0n h:
      K.ff({Nat.sub(1n+q, 0n) == 0n : Nat}, h)
    case 1n+q 1n+m h:
      sub.low(q, m, h)

def no.zero(b: Bool) -> {Q2.Has(Of.Own.xs(b), 0n) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# what the last words may change
def may.low(b: Bool, +two: Nat, +p: Nat, +h: {Q2.Is.host(p) == False{} : Bool}, +g: Gc.Le(1n+p, Sl.Slice.links(two))) -> {Of.May(0n, two, b, p) == False{} : Bool}:
  %Equal.sym(Bool, Q2.Is.host(p), False{}, h) : {_ || Q2.Has(Of.Own.xs(b), Nat.sub(p, Sl.Slice.links(two))) == False{} : Bool}
  %Equal.sym(Nat, Nat.sub(p, Sl.Slice.links(two)), 0n, sub.low(p, Sl.Slice.links(two), g)) : {Q2.Has(Of.Own.xs(b), _) == False{} : Bool}
  no.zero(b)

def may.link(+b: Bool, +two: Nat, +i: Nat, +h: {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}) -> {Of.May(0n, two, b, Nat.add(Sl.Slice.links(two), i)) == False{} : Bool}:
  %Equal.sym(Nat, Nat.sub(Nat.add(Sl.Slice.links(two), i), Sl.Slice.links(two)), i, K.sub.add(Sl.Slice.links(two), i)) : {Q2.Has(Of.Own.xs(b), _) == False{} : Bool}
  h

def All.low(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, rest}:
      Nat.is_lt(x, 16n) && All.low(rest)

def none.of(xs: List<&2, Nat>, +p: Nat, +h: Gc.Le(16n, p), +ok: {All.low(xs) == True{} : Bool}) -> {Q2.Has(xs, p) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Bool, Nat.is_eq(p, x), False{}, Ne.above(x, p, K.le.trans(1n+x, 16n, p, K.lt.le(x, 16n, K.and.l(Nat.is_lt(x, 16n), All.low(rest), ok)), h))) : {_ || Q2.Has(rest, p) == False{} : Bool}
      none.of(rest, p, h, K.and.r(Nat.is_lt(x, 16n), All.low(rest), ok))

def host.up(+p: Nat, +h: Gc.Le(16n, p)) -> {Q2.Is.host(p) == False{} : Bool}:
  none.of([0n, 3n, 4n, 5n, 13n, 14n, 15n], p, h, {==})

def reads.of(+two: Nat, +bs: Mm.Buffers, +c: Mm.Buffers, +q: U32, +x: U32, h: V.Holds(0n, q, x, RS(two), 0, bs), g: V.Holds(0n, q, x, RS(two), 0, c)) -> {Me.Read(bs, 0, q) == Me.Read(c, 0, q) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, q), Some{x}, Me.Read(c, 0, q), Bs.reg.of(two, q, x, bs, h), Equal.sym(Maybe<&2, U32>, Me.Read(c, 0, q), Some{x}, Bs.reg.of(two, q, x, c, g)))

# where the old space starts
def old.same(b: Bool, r: Old, +two: Nat, +bs: Mm.Buffers, +c: Mm.Buffers, x: V.All(Old.cells(b, r), RS(two), 0, bs), y: V.All(New.cells(b, r), RS(two), 0, c)) -> Ne.Reads(bs, c, 42n):
  match b r x y:
    case True{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +x +y:
      reads.of(two, bs, c, 42, old, V.find(Old.cells(True{}, Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 42, A.Num{old}, RS(two), 0, bs, x, {==}), V.find(New.cells(True{}, Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 42, A.Num{old}, RS(two), 0, c, y, {==}))
    case False{} Old{+sp, +lo, +rd, +v0, +v1, +v2, +v3, +v4, +a0, +a1, +a2, +a3, +a4, +q45, +q20, +q21, +q22, +q44, +q103, +q48, +ct, +y0, +w, +wk, +fl, +ep, +old, +o0, +o1, +o2, +o3, +o4, +p} +x +y:
      reads.of(two, bs, c, 42, old, V.find(Old.cells(False{}, Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 42, A.Num{old}, RS(two), 0, bs, x, {==}), V.find(New.cells(False{}, Old{sp, lo, rd, v0, v1, v2, v3, v4, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, w, wk, fl, ep, old, o0, o1, o2, o3, o4, p}), 0n, 42, A.Num{old}, RS(two), 0, c, y, {==}))

def old.at(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, c, 42n):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+al, _}}}}}}, Tuple{_, Tuple{_, Tuple{+new, _}}}}:
      old.same(b, r, two, bs, c, al, new)

def stays.old(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, zs, 42n):
  Equal.trans(Maybe<&2, U32>, Me.Read(bs, 0, 42), Me.Read(c, 0, 42), Me.Read(zs, 0, 42), old.at(two, b, r, vs, bs, v, k, w, c, zs, h), Equal.sym(Maybe<&2, U32>, Me.Read(zs, 0, 42), Me.Read(c, 0, 42), last.kept(two, b, r, vs, bs, v, k, w, c, zs, 0n, 42n, {==}, {==}, may.low(b, two, 42n, {==}, {==}), h)))

# LEMMA. From the word 16 on the machine stays, but for what the next lemma says
def stays.low.if(z: Bool, +two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +h16: Gc.Le(16n, p), +lt: Gc.Le(1n+p, Sl.Slice.links(two)), +e: {Nat.is_eq(p, 42n) == z : Bool}, +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, zs, p):
  match z:
    case True{}:
      %Equal.sym(Nat, p, 42n, K.eq.nat(p, 42n, e)) : Ne.Reads(bs, zs, _)
      stays.old(two, b, r, vs, bs, v, k, w, c, zs, h)
    case False{}:
      quiet(two, b, r, vs, bs, v, k, w, c, zs, p, K.le.trans(1n+p, Sl.Slice.links(two), Sl.Slice.size(two), lt, Ne.links.start(two)), nots.low(Old.cells(b, r), two, p, h16, lt, e, lows(b, r)), may.low(b, two, p, host.up(p, h16), lt), h)

def stays.low(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +p: Nat, +h16: Gc.Le(16n, p), +lt: Gc.Le(1n+p, Sl.Slice.links(two)), +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, zs, p):
  stays.low.if(Nat.is_eq(p, 42n), two, b, r, vs, bs, v, k, w, c, zs, p, h16, lt, {==}, h)

def stays.link(+two: Nat, +b: Bool, +r: Old, +vs: Vs(), +bs: Mm.Buffers, +v: Of.Vals, +k: Nat, +w: Of.Words, +c: Mm.Buffers, +zs: Mm.Buffers, +i: Nat, +hi: Gc.Le(1n+i, 128n), +f: {Free.link(Old.cells(b, r), i) == True{} : Bool}, +g: {Q2.Has(Of.Own.xs(b), i) == False{} : Bool}, +h: Whole(two, b, r, vs, bs, v, k, w, c, zs)) -> Ne.Reads(bs, zs, Nat.add(Sl.Slice.links(two), i)):
  quiet(two, b, r, vs, bs, v, k, w, c, zs, Nat.add(Sl.Slice.links(two), i), Sl.link.word(two, i, hi), nots.link(Old.cells(b, r), two, i, f), may.link(b, two, i, g), h)
