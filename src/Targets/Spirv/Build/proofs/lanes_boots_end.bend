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

# the count of the lanes is behind all slices
def counts(ps: V.Cells(), +two: Nat, +f: {Nu.fits(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two))) == True{} : Bool}, +fs: Bw.Fits(Sl.Slice.size(two)), +h: L.Yes(Ap.Ins(ps, Ln.Areas(Ln.Halves(two))))) -> R.Miss(ps, RS(two), 0, 0, Ie.Count.at(0, 0, Gr.U(two))):
  +j = Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 0n)
  +z = Sl.Slice.size(two)
  +fj = {(%Equal.sym(Nat, Nat.add(Nat.mul(64n, z), 0n), Nat.mul(64n, z), K.add.zero(Nat.mul(64n, z))) : Bw.Fits(_); Nu.fits.more(Nm.n30(), 2n, Nat.mul(64n, z), f)) : Bw.Fits(j)}
  %Equal.sym(U32, Ie.Count.at(0, 0, Gr.U(two)), Gr.U(j), Wd.count.is(two, 0n)) : R.Miss(ps, RS(two), 0, 0, _)
  Ap.misses(ps, 0n, two, j, fs, fj, Inr{K.le.trans(z, Nat.mul(64n, z), j, first.le(two), K.le.add(Nat.mul(64n, z), 0n))}, h)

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

def ins(b: Bool, +r: Old, +two: Nat) -> L.Yes(Ap.Ins(Old.cells(b, r), Ln.Areas(Ln.Halves(two)))):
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
