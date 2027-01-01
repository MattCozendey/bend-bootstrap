# The first lane away is at Work.start, for any entries
# =====================================================
#
# ./lanes_away_begin.bend and ./lanes_away_front.bend, from what the lane has (Mine, Words).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_away_begin.bend as Ab
import ./lanes_away_deal.bend as Ae
import ./lanes_away_front.bend as Af
import ./lanes_away_known.bend as Ak
import ./lanes_away_middle.bend as Am
import ./lanes_away_opened.bend as Ao
import ../../Machine/proofs/lens.bend as Le
import ./lanes_first_back.bend as Fb
import ./lanes_home_kept.bend as Hk
import ./lanes_left_given.bend as Lg
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_owner_work.bend as Ow
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def vars(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs), e: L.Has.all(Ab.Vars(k, f, rd), vs)) ->
    Gc.And(L.Has.all(Am.Stay(two, b, pk, k, 0, gr), vs), Gc.And(L.Has.all([L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Wish(), 0}, L.Known{G.Piece(), Pt.Piece.of(cl)}], vs), Bt.Vars.has(vs, G.Fc(), Gr.U(f)))):
  match h e:
    case Tuple{Tuple{+r, _}, Tuple{Tuple{_, Tuple{Tuple{+me, Tuple{+ba, Tuple{+tw, Tuple{+rl, _}}}}, Tuple{_, Tuple{Tuple{+bk, Tuple{+mo, Tuple{+as, Tuple{+pc, _}}}}, +ea}}}}, Tuple{Tuple{+st, Tuple{+ru, +wv}}, Tuple{+fa, Tuple{+go, Tuple{+ag, Tuple{_, Tuple{+wi, Tuple{+fl, Tuple{+lt, _}}}}}}}}}} Tuple{+en, Tuple{+fc, Tuple{+re, _}}}:
      ((me, (ba, (rl, (tw, (as, (bk, (en, (lt, (fl, (fa, (go, (ag, (ea, Unit{}))))))))))))), ((ru, (mo, (wi, (pc, Unit{})))), fc))

def Fronts(+two: Nat, +b: Bool, +pk: U32, +cl: U32, +k: Nat, +f: Nat, +ea: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +ep: U32) -> Data:
  Hp.Ex(U32, w => Af.Fronts(two, b, pk, cl, k, f, ea, rv, vs, bs, xs, ep, w))

def go.on(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +sn: List<&2, D.Seen>, +x: U32, +sx: Bt.Slot.is(bs, two, 0n, Bt.Place(Ao.Reads(r), 0n), x), +rm: L.Room(vs), +gv: Lg.Given(two, w, bs), +eh: Le.Enough(vs), +lg: Hk.Long(two, bs), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +ep: S.Link.is(bs, two, G.At.epoch(), e), +sh: N.Shows(xs, bs, two, N.Other(r), e), +ln: Gc.Le(List.length(&2, U32, xs), 64n), +br: Bt.Board.read(vs, xs),
    +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +en: L.Has.all(Ab.Vars(k, f, rd), vs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, Ao.Reads(r), Gr.U(f)), h: Gc.And(L.Has.all(Am.Stay(two, Ao.Reads(r), pk, k, 0, gr), vs), Gc.And(L.Has.all([L.Known{Ma.Run(), 1}, L.Known{G.Mode(), G.Mode.many()}, L.Known{G.Wish(), 0}, L.Known{G.Piece(), Pt.Piece.of(cl)}], vs), Bt.Vars.has(vs, G.Fc(), Gr.U(f))))) ->
      Fronts(two, Ao.Reads(r), pk, cl, k, f, gr, D.Readies(8n, 0n, sn, Gr.U(f), rd), vs, bs, xs, e):
  match h:
    case Tuple{+st, +la}:
      (x, Af.front(two, w, Ao.Reads(r), pk, cl, k, f, rd, gr, vs, bs, sn, xs, e, x, (((eh, rm), (st, la)), ((Ab.small(two, w, bs, gv), Af.fit(two, bs, lg)), ((ln, (br, sh)), (Fb.to.slot(bs, two, 47n, G.At.epoch(), e, {==}, ep), sx)))), Ab.begun(two, w, tn, Ao.Reads(r), pk, cl, gr, k, f, rd, vs, bs, sn, lg, ak, an, se, mi, en)))

def go.of(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +sn: List<&2, D.Seen>, +eh: Le.Enough(vs), +lg: Hk.Long(two, bs), +ak: N.Asks.now(bs, two), +an: M.Answered(two, bs), +ep: S.Link.is(bs, two, G.At.epoch(), e), +sh: N.Shows(xs, bs, two, N.Other(r), e), +ln: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, +br: Bt.Board.read(vs, xs), +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +en: L.Has.all(Ab.Vars(k, f, rd), vs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, Ao.Reads(r), Gr.U(f)), +hw: Gc.Le(w, 64n),
    h: Hp.Ex(U32, x => Bt.Slot.is(bs, two, 0n, Bt.Place(Ao.Reads(r), 0n), x)), m: Gc.And(L.Room(vs), Lg.Given(two, w, bs))) -> Fronts(two, Ao.Reads(r), pk, cl, k, f, gr, D.Readies(8n, 0n, sn, Gr.U(f), rd), vs, bs, xs, e):
  match h m:
    case Tuple{+x, +sx} Tuple{+rm, +gv}:
      go.on(two, w, w0, tn, r, e, pk, cl, gr, k, f, rd, vs, bs, xs, sn, x, sx, rm, gv, eh, lg, ak, an, ep, sh, K.p2.fst(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0), Ae.len(xs, w, w0, ln, hw)), br, mi, en, se, vars(two, w, tn, Ao.Reads(r), pk, cl, gr, k, f, rd, vs, bs, mi, en))

def mine(+two: Nat, +w: Nat, +tn: U32, +b: Bool, +pk: U32, +cl: U32, +gr: U32, +vs: Xs(), +bs: Mm.Buffers, h: Ao.Mine(two, w, tn, b, pk, cl, gr, vs, bs)) -> Gc.And(L.Room(vs), Lg.Given(two, w, bs)):
  match h:
    case Tuple{Tuple{+r, Tuple{+gv, _}}, _}:
      (r, gv)

# the entries of the variables, when the links say that f are offered
def Entries(+k: Nat, +f: Nat, +rd: U32, +vs: Xs()) -> Data:
  L.Has.all(Ab.Vars(k, f, rd), vs)

# LEMMA. se: what the lane reads of its entries
def went(+two: Nat, +w: Nat, +w0: Nat, +tn: U32, +r: U32, +e: U32, +pk: U32, +cl: U32, +gr: U32, +k: Nat, +f: Nat, +rd: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +sn: List<&2, D.Seen>, +hw: Gc.Le(w, 64n), +mi: Ao.Mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs), +en: Entries(k, f, rd, vs), +se: Sn.Seens(8n, 0n, sn, bs, two, 0n, Ao.Reads(r), Gr.U(f)), h: Ak.Before(two, w, w0, r, e, vs, bs, xs)) -> Fronts(two, Ao.Reads(r), pk, cl, k, f, gr, D.Readies(8n, 0n, sn, Gr.U(f), rd), vs, bs, xs, e):
  match h:
    case Tuple{Tuple{Tuple{+lg, +eh}, Tuple{+ak, +an}}, Tuple{+ep, Tuple{+sh, Tuple{+ln, +br}}}}:
      +gv = {K.p2.snd(L.Room(vs), Lg.Given(two, w, bs), mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi)) : Lg.Given(two, w, bs)}
      go.of(two, w, w0, tn, r, e, pk, cl, gr, k, f, rd, vs, bs, xs, sn, eh, lg, ak, an, ep, sh, ln, br, mi, en, se, hw, Ab.slot(two, w, bs, Bt.Place(Ao.Reads(r), 0n), Ow.place.near(Ao.Reads(r)), gv), mine(two, w, tn, Ao.Reads(r), pk, cl, gr, vs, bs, mi))
