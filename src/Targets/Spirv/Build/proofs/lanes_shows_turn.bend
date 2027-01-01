# lanes: the own task of a lane after a turn that shows
# ====================================================
#
# For a turn that shows: the task goes on with the call c, with its new entries, as Task.now of ./lanes_next_call.bend says it. After St.After(cs, bs) the lane sees what it saved, ub are the buffers in which it came to the call, with what Show wrote. c is the call that the lane came to by the jump of this turn, and all premises but those of the new entries are what is so at c before the lane shows.
# The call after Show (Call.at in the premise `call`) and the place of a new nursery (Fits) are of ./lanes_shows_lane.bend and ./lanes_shows_fits.bend, for the first lane and for a helper.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../../../Compiler/Select/proofs/rel.bend as Rf
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_space.bend as Ss
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_shows_holds.bend as Ho
import ./lanes_shows_list.bend as Ll
import ./lanes_shows_watched.bend as Wt
import ./lanes_shows_records.bend as Re
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_pads.bend as Pa
import ./lanes_shows_lists.bend as Ls
import ./lanes_shows_keeps.bend as Kp
import ./lanes_placed.bend as Pla
import ./lanes_shows_places.bend as Pl
import ./lanes_shows_free.bend as Fe
import ./lanes_topped_cap.bend as Tc
import ./lanes_sees.bend as Se
import ./lanes_shows_next.bend as Nx
import ./lanes_mixed.bend as Mx
import ./lanes_lane_call.bend as Lc
import ./lanes_next_call.bend as Nc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_words.bend as Lw
import ./lanes_show_code.bend as Shc
import ./lanes_steps_known.bend as Kn
import ./lanes_save_plain.bend as Sv0
import ./lanes_save_sees.bend as Sv
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_own.bend as Ow
import ./lanes_shows_noted.bend as Nd
import ./lanes_shows_start.bend as Sa
import ./lanes_shows_goes.bend as Go
import ./lanes_shows_memory.bend as My
import ./lanes_links.bend as Ln
import ./lanes_watch.bend as Wa
import ./lanes_note_law.bend as Nl
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_shows_links.bend as Lk
import ./lanes_shows_cells.bend as Ce
import ./lanes_shows_ready.bend as Rd
import ./lanes_shows_save.bend as Sq
import ./lanes_shows_base.bend as Sb
import ./lanes_shows_topped.bend as Tq
import ../../Machine/proofs/writes.bend as W

# The word 21 after the save, from the values that the save writes
def Joins(+join: U32, +ent: U32, +fc: U32, +c: Ssp.Call, +own: Bool, +fs: Ls.Frs()) -> Data:
  Gc.Alt(Gc.And({join == 1 : U32}, Gc.And(Gc.And({ent == fc : U32}, S.Yes(U32.is_lt(0, ent))), S.Call.enters(c, N.Frames.last(fs, None{})))), Gc.And({join == 0 : U32}, Gc.And({own == False{} : Bool}, N.Call.spares(c, N.Frames.last(fs, None{})))))

def joins(+v: Mm.Buffers, +two: Nat, +join: U32, +ent: U32, +fc: U32, +c: Ssp.Call, +own: Bool, +fs: Ls.Frs(), +l20: S.Link.is(v, two, 20, ent), +l44: S.Link.is(v, two, 44, fc), +l21: S.Link.is(v, two, 21, join), h: Joins(join, ent, fc, c, own, fs)) -> N.Join.now(v, two, c, own, fs):
  match h:
    case Inl{Tuple{+e, Tuple{Tuple{+ef, z}, n}}}:
      Inl{((%e : S.Link.is(v, two, 21, _); l21), ((ent, (l20, ((%Equal.sym(U32, ent, fc, ef) : S.Link.is(v, two, 44, _); l44), z))), n))}
    case Inr{Tuple{+e, no}}:
      Inr{((%e : S.Link.is(v, two, 21, _); l21), no)}

def recs(+ps: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +rel: U32, +hp: Nat, +cs: St.Stores(), +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs)) -> {Rs.All(My.Es(ps, xs, qs), rel, 0, hp, cs) == Rs.All(Rl.Ones(xs), rel, Gr.U(Pa.Up(ps, 0n)), hp, cs) : St.Stores()}:
  Pa.recs(ps, Rl.Ones(xs), qs, rel, hp, cs, hq, hr)

# LEMMA: the words of the task. u0: the buffers that the lane would have saved before it showed
def task(+b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +u0: Mm.Buffers, +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), +u20: S.Link.is(u0, two, 20, ent), +u21: S.Link.is(u0, two, 21, join),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  room: N.Room.now(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), N.Task.count(own, os, Ta.All(xs, zs))), watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), Ho.none(), H.Show.of(S.Lay{new, olds}, shown), S.Space.watch(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))), h: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  N.Task.words(own, c, w, Ta.Es(os, xs, hp), zs, Nil{}, St.After(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), two, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)):
  +lk = Sl.Slice.links(two)
  +e = recs(ps, xs, qs, Gr.U(lk), hp, cs, hq, hr)
  +c1 = Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(Pa.Up(ps, 0n)), hp, cs)
  +j = Pa.Up(ps, 0n)
  +a0 = {(%e : St.There(Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, _), bs); t0) : St.There(Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, c1), bs)}
  +a1 = {(%e : St.There(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, _), bs); t1) : St.There(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1), bs)}
  +v = St.After(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1), bs)
  +sx = Sv.six(Gr.U(lk), ent, ent, join, spec, fc, ready, Kn.Over(Sv0.Low(pc, fp, alt, sp, acc), Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, c1)), bs, a1)
  %Equal.sym(St.Stores(), Rs.All(My.Es(ps, xs, qs), Gr.U(lk), 0, hp, cs), c1, e) : N.Task.words(own, c, w, Ta.Es(os, xs, hp), zs, Nil{}, St.After(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, _), bs), two, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))
  Ow.words(own, c, w, os, xs, zs, hp, b, q, g, f1, f2, f3, f4, two, S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, u0, m, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), shown, H.Show.of(S.Lay{new, olds}, shown), notes, Ap.app(My.Notes(ps, xs, qs, hp), notes), ss, P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), j, ej, k, l8, le8, fits, fu, a0, a1, ho, he, u20, u21, mk,
    l21 => joins(v, two, join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), Ow.got20(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), Ow.got44(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), l21, jo), room, watch, h)

# Buffers after some writes
# -------------------------

def scan.on(+cs: St.Stores(), +u: Mm.Buffers, +two: Nat, +t: St.There(cs, u), +n: S.Yes(Wa.None0(cs)), h: N.Calls.in(u, two)) -> N.Calls.in(St.After(cs, u), two):
  (sn, z) = h
  (Sq.scan(u, St.After(cs, u), Wa.same0(cs, u, t, n), two, sn), Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, u), 0), W.Size(u, 0), Some{Gr.U(Sl.Slice.size(two))}, St.after.size(cs, u, 0, t), z))

def inn(cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +t: St.There(ds, bs), h: St.There(cs, bs)) -> St.There(cs, St.After(ds, bs)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, rest} Tuple{p, more}:
      (St.after.in(ds, bs, b, i, t, p), inn(rest, ds, bs, t, more))

def moved(cs: St.Stores(), +ds: St.Stores(), +bs: Mm.Buffers, +t: St.There(ds, bs), h: St.There(Kn.Over(cs, ds), bs)) -> St.There(cs, St.After(ds, bs)):
  match cs h:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, +x}, rest} Tuple{p, more}:
      (St.after.in(ds, bs, b, i, t, p), moved(rest, ds, bs, t, more))

# LEMMA: with the memory that Top left
def turn.end(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +ub: Mm.Buffers, +m0: H.Mem(), +u0: Mm.Buffers, +jt: Nat, +qp: Nat, +xk: Nat,
  +b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +fra: Pla.Frames(top),
  +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  +u20: S.Link.is(u0, two, 20, ent), +u21: S.Link.is(u0, two, 21, join),
  +e: Ap.Of(ss, l, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  +ct: Gc.Le(Rl.Count(My.Es(ps, xs, qs)), 8n), +tc: St.There(cs, bs), +sc: N.Calls.in(ub, two), +nf: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(os, S.Own.depth(own))),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), +pl: N.Own.place(own, St.After(cs, bs), two), +rd: N.Ready.now(ready, S.Own.count(own), os, said), +cm: Tc.Says(l, xk, St.After(cs, bs), two), +view: S.View.of(bs2, l, two, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Nil{}), St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)))),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), +pb: Wa.Pages(ub, qp), +se: Nc.Seen(l, two, ub, St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)),
  +fz: S.Cells.fine(y, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}),
  +sy: Gc.And(N.Stay(Con{Se.Bottom(), shown}, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), m0), N.Stay(notes, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), m0)),
  +tw: N.Task.words(own, c, w, Ta.Es(os, xs, hp), zs, Nil{}, St.After(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), two, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)),
  +tt: St.There(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)), +tb: St.There(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub),
  h: Tq.After(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub), Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), Tq.Space(Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), bb, Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Sh.Regs.slack(t, Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Ss.End(b, q, g, My.End(ps, xs, qs, hp), tp, en, np), next)), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), N.Task.count(own, os, Ta.All(xs, zs)), Ta.Es(os, xs, hp))) ->
  Gc.And(Nc.Task.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, bs2, l, own, c, Ta.Es(os, xs, hp)), Gc.And(S.Cells.fine(y, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0), N.Stay(notes, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0)))):
  ((+cw, +rc), (+rm2, +wt2)) = h
  +lk = Sl.Slice.links(two)
  +u = St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)
  +wn = Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Nil{})
  +s0 = {moved(wn, Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs, t0, t1) : St.There(wn, u)}
  +s1 = {inn(wn, Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), u, tt, s0) : St.There(wn, St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)))}
  +v0 = St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Nil{}), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs))
  +w0 = St.After(cs, bs)
  +e47 = {Go.link(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, 47n, k, ct, {==}, Inl{{==}}, {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(47n)}, t0, t1, tc) : {S.Link(v0, two, G.At.epoch()) == S.Link(w0, two, G.At.epoch()) : Maybe<&2, U32>}}
  +e17 = {Go.link(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, 17n, k, ct, {==}, Inl{{==}}, {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(17n)}, t0, t1, tc) : {S.Link(v0, two, 17) == S.Link(w0, two, 17) : Maybe<&2, U32>}}
  +e49 = {Go.link(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, 49n, k, ct, {==}, Inl{{==}}, {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(49n)}, t0, t1, tc) : {S.Link(v0, two, G.At.mode()) == S.Link(w0, two, G.At.mode()) : Maybe<&2, U32>}}
  +e19 = {Go.link(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, 119n, k, ct, {==}, Inr{({==}, {==})}, {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(119n)}, t0, t1, tc) : {S.Link(v0, two, G.At.park()) == S.Link(w0, two, G.At.park()) : Maybe<&2, U32>}}
  +e14 = {Go.link(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, 104n, k, ct, {==}, Inr{({==}, {==})}, {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(104n)}, t0, t1, tc) : {S.Link(v0, two, G.At.echo()) == S.Link(w0, two, G.At.echo()) : Maybe<&2, U32>}}
  +rdy = {Go.rest(v0, Gr.U(lk), ent, ent, join, spec, fc, ready, Sv.six(Gr.U(lk), ent, ent, join, spec, fc, ready, Kn.Over(Sv0.Low(pc, fp, alt, sp, acc), Nil{}), u, s0)) : S.Link.is(v0, two, G.At.ready(), ready)}
  +wy = Nx.stays(l, y, m0, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), shown, notes, ss, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Wa.Area(S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), Td2.Puts(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), e, fine, Tq.cover(y, start, lim, bb, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}), At.in.area(start, lim, bb, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}, N.Task.count(own, os, Ta.All(xs, zs)), xk), sy)
  +rm3 = {(%Equal.sym(Nat, N.Task.count(own, Ta.Es(os, xs, hp), zs), N.Task.count(own, os, Ta.All(xs, zs)), Ta.count.same(own, os, xs, hp, zs)) : N.Room.now(Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), _); rm2) : N.Room.now(Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), N.Task.count(own, Ta.Es(os, xs, hp), zs))}
  +wt3 = {(%Equal.sym(Ls.Frs(), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(Ta.Es(os, xs, hp), S.Watched.noted(zs))), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), Ta.owned(own, S.Call.is_own(own, c), os, xs, hp, zs)) : N.Watched.at(_, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), S.Space.lay(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), H.Show.of(S.Lay{new, olds}, shown), S.Space.watch(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))); wt2) : N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(Ta.Es(os, xs, hp), S.Watched.noted(zs))), Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), S.Space.lay(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), H.Show.of(S.Lay{new, olds}, shown), S.Space.watch(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c)))}
  (Sq.start(bp, n, y, top, two, ms, ep, said, bs2, l, own, c, w, Ta.Es(os, xs, hp), zs, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, u, Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub), k, tt, {==}, s0, s1,
    scan.on(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub, two, tb, {==}, sc), Sb.sees(l, two, Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub, u, tb, tt, se), cw, Pla.call(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), fra, call), Nd.noted(os, xs, hp, zs, c, S.Own.depth(own), nf), Equal.trans(Maybe<&2, U32>, S.Link(v0, two, G.At.epoch()), S.Link(w0, two, G.At.epoch()), Some{ep}, e47, l47),
    Equal.trans(Maybe<&2, U32>, S.Link(v0, two, 17), S.Link(w0, two, 17), Some{S.Doing(l, own)}, e17, l17), Go.place(own, w0, v0, two, e19, e14, pl), (ready, (rdy, Rd.ready(ready, S.Own.count(own), os, xs, hp, said, rd))), view, rc, Ce.put.of(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), rm3, wt3, tw, xk, Tc.topped(Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), bb, Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Sh.Regs.slack(t, Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Ss.End(b, q, g, My.End(ps, xs, qs, hp), tp, en, np), next), Ho.none(), N.Task.count(own, os, Ta.All(xs, zs)), xk, u, tt), Tc.says.to(l, xk, w0, v0, two, Tc.mode(l, w0, v0, two, e49), cm)), (fz, wy))

# LEMMA: from what the memory law gives
def turn.of(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +ub: Mm.Buffers, +m0: H.Mem(), +u0: Mm.Buffers, +jt: Nat, +qp: Nat, +xk: Nat,
  +b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +fra: Pla.Frames(top),
  +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  +u20: S.Link.is(u0, two, 20, ent), +u21: S.Link.is(u0, two, 21, join),
  +e: Ap.Of(ss, l, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  +ct: Gc.Le(Rl.Count(My.Es(ps, xs, qs)), 8n), +tc: St.There(cs, bs), +sc: N.Calls.in(ub, two), +nf: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(os, S.Own.depth(own))),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), +pl: N.Own.place(own, St.After(cs, bs), two), +rd: N.Ready.now(ready, S.Own.count(own), os, said), +cm: Tc.Says(l, xk, St.After(cs, bs), two), +view: S.View.of(bs2, l, two, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Nil{}), St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)))),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), +pb: Wa.Pages(ub, qp), +se: Nc.Seen(l, two, ub, St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)),
  +et: {two == Nat.double(top) : Nat}, +eh: {Nat.double(Ln.Halves(two)) == Nat.add(64n, jt) : Nat}, +j2: Gc.Le(2n, jt), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +fq: Wa.Fits16(qp), +pg: Wa.Pages(bs, qp), +lng: Nl.Long(bb, qp), +hb: Gc.Le(64n, bb), +cn: Gc.Le(N.Task.count(own, os, Ta.All(xs, zs)), 24n), +hx: Gc.Le(xk, 24n),
  +bef: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}),
  h: My.After(y, l, m0, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), shown, H.Show.of(S.Lay{new, olds}, shown), notes, My.Notes(ps, xs, qs, hp), ss, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), N.Task.count(own, os, Ta.All(xs, zs)), w, c, Ta.Es(os, xs, hp))) ->
  Gc.And(Nc.Task.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, bs2, l, own, c, Ta.Es(os, xs, hp)), Gc.And(S.Cells.fine(y, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0), N.Stay(notes, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0)))):
  (((+fk, +hw2), (+rm, +wt)), (+recs2, (+fz, +sy))) = h
  +u = St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)
  +tw = task(b, q, g, f1, f2, f3, f4, l, t, own, c, w, os, xs, zs, ps, qs, m, shown, notes, ss, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, nb, two, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, u0, hq, hr, ej, k, l8, le8, fits, fu, t0, t1, u20, u21, ho, he, mk, jo, rm, wt, bef)
  +pu = {Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(bs, 1), Some{U32.mul(U32.from_nat(qp), 16384)}, St.after.size(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs, 1, t0), pg) : Wa.Pages(u, qp)}
  +tt = {(Td2.slot(u, Td2.Late(bb), qp, fq, pu, At.long(bb, qp, lng)), (Td2.slot(u, bb, qp, fq, pu, Nl.long.low(bb, qp, lng)), Unit{})) : St.There(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), u)}
  +tb = {(Td2.slot(ub, Td2.Late(bb), qp, fq, pb, At.long(bb, qp, lng)), (Td2.slot(ub, bb, qp, fq, pb, Nl.long.low(bb, qp, lng)), Unit{})) : St.There(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), ub)}
  turn.end(bp, n, y, top, ms, ep, said, bs2, ub, m0, u0, jt, qp, xk, b, q, g, f1, f2, f3, f4, l, t, own, c, w, os, xs, zs, ps, qs, m, shown, notes, ss, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, nb, two, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, fra, hq, hr, ej, k, l8, le8, fits, fu, t0, t1, ho, he, mk, jo, u20, u21, e, fine, ct, tc, sc, nf, l47, l17, pl, rd, cm, view, call, pb, se, fz, sy, tw, tt, tb,
    Tq.topped(n, ms, top, two, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), y, H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), bb, Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Sh.Regs.slack(t, Ss.Start(b, q, My.End(ps, xs, qs, hp), start, tp), Ss.Lim(b, q, My.End(ps, xs, qs, hp), tp, lim, np), Ss.Top(b, q, My.End(ps, xs, qs, hp), tp, np), Ss.End(b, q, g, My.End(ps, xs, qs, hp), tp, en, np), next), jt, qp, xk, S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), N.Task.count(own, os, Ta.All(xs, zs)), Ta.Es(os, xs, hp), et, eh, j2, wide, fz, Ce.put.of(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), fq, pb, lng, hb, cn, hx, My.long(own, S.Call.is_own(own, c), os, Ta.All(xs, zs)), fk, hw2, call, recs2, wt, rm))

# LAW. bb: the word before the list of watched frames; xk: how many words a collection may keep; qp: the pages of the memory
def turn(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +ub: Mm.Buffers, +m0: H.Mem(), +u0: Mm.Buffers, +jt: Nat, +qp: Nat, +xk: Nat,
  +b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +fra: Pla.Frames(top),
  +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  +u20: S.Link.is(u0, two, 20, ent), +u21: S.Link.is(u0, two, 21, join),
  +e: Ap.Of(ss, l, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  +ct: Gc.Le(Rl.Count(My.Es(ps, xs, qs)), 8n), +tc: St.There(cs, bs), +sc: N.Calls.in(ub, two), +nf: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(os, S.Own.depth(own))),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), +pl: N.Own.place(own, St.After(cs, bs), two), +rd: N.Ready.now(ready, S.Own.count(own), os, said), +cm: Tc.Says(l, xk, St.After(cs, bs), two), +view: S.View.of(bs2, l, two, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, Nil{}), St.After(Td2.Cs(bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)))),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, ub, S.Cells{My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next)), +pb: Wa.Pages(ub, qp), +se: Nc.Seen(l, two, ub, St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs)),
  +et: {two == Nat.double(top) : Nat}, +eh: {Nat.double(Ln.Halves(two)) == Nat.add(64n, jt) : Nat}, +j2: Gc.Le(2n, jt), +wide: Gc.Le(Gc.Tree.count(Ssp.Call.trees(c)), top), +fq: Wa.Fits16(qp), +pg: Wa.Pages(bs, qp), +lng: Nl.Long(bb, qp), +hb: Gc.Le(64n, bb), +hx: Gc.Le(xk, 24n),
  +ly: {Rt.Layout.spare(y) == 64n : Nat}, +l9: Gc.Le(964n, Nat.add(960n, bb)), +bh: Gc.Le(Nat.add(960n, bb), start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr), +a4: Gc.Le(4n, hp), +fm: H.Flat.none(m),
  +hl: Mn.Near(lr), +hm: Mn.Near(lim), +eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +le: Gc.Le(My.End(ps, xs, qs, hp), Nat.add(48n, hp)), +far: Gc.Le(64n, Ss.Far(np, Ss.At(b, tp, My.End(ps, xs, qs, hp)))), +ft: Fe.Fits(q, g, l, Ss.At(b, tp, My.End(ps, xs, qs, hp)), en, np),
  +hw: S.Holds(m, S.Lay{new, olds}, shown, Rf.Frames.tree(S.Call.frames(c)), w), +stay: N.Stay(Se.Open(S.Cells{m0, shown, notes, ss}), m, m0), +old0: S.Records.at(os, S.Cells{m, shown, notes, ss}),
  +bef: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  Gc.And(Nc.Task.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}, bs2, l, own, c, Ta.Es(os, xs, hp)), Gc.And(S.Cells.fine(y, S.Cells{Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, Nat.add(960n, bb), np, next))}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0), N.Stay(notes, Td2.Mem(My.Mem(ps, xs, qs, hp, Nat.add(960n, bb), m), bb, N.Task.count(own, os, Ta.All(xs, zs)), xk), m0)))):
  +cn = Ls.few.of(m, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, N.Task.count(own, os, Ta.All(xs, zs)), Ls.room.of(own, c, w, os, Ta.All(xs, zs), u0, two, m, shown, notes, ss, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, bef))
  turn.of(bp, n, y, top, ms, ep, said, bs2, ub, m0, u0, jt, qp, xk, b, q, g, f1, f2, f3, f4, l, t, own, c, w, os, xs, zs, ps, qs, m, shown, notes, ss, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, nb, two, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, fra, hq, hr, ej, k, l8, le8, fits, fu, t0, t1, ho, he, mk, jo, u20, u21, e, fine, ct, tc, sc, nf, l47, l17, pl, rd, cm, view, call, pb, se, et, eh, j2, wide, fq, pg, lng, hb, cn, hx, bef,
    My.shows(b, q, g, l, y, t, own, c, w, os, xs, zs, ps, qs, m0, m, shown, notes, ss, start, lim, Nat.add(960n, bb), old, hp, lr, fr, to, tp, full, en, next, new, olds, np, hq, hr, ej, e, fine, ly, l9, bh, od, ti, a4, fm, hl, hm, eb, le, far, ft, cn, hw, stay, old0,
      Ls.room.of(own, c, w, os, Ta.All(xs, zs), u0, two, m, shown, notes, ss, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, bef), Ls.watched.of(own, c, w, os, Ta.All(xs, zs), u0, two, m, shown, notes, ss, S.Space{start, lim, Nat.add(960n, bb), old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, bef)))
