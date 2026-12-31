# lanes: the own task of a lane after a turn that shows
# ====================================================
#
# The body of Own.next of ./lanes_next_call.bend for a turn that shows: there are cells after the turn that follow those before it, and in them the task goes on with the call c, with its new entries. c is the call that the lane came to by the jump of this turn, and all premises but those of the new entries are what is so at c before the lane shows.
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
import ./lanes_shows_places.bend as Pl
import ./lanes_shows_free.bend as Fe
import ./lanes_shows_next.bend as Nx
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

# The word 21 after the save, from the values that the save writes
def Joins(+join: U32, +ent: U32, +fc: U32, +c: Ssp.Call, +own: Bool, +fs: Ls.Frs()) -> Data:
  Gc.Alt(Gc.And({join == 1 : U32}, Gc.And(Gc.And({ent == fc : U32}, S.Yes(U32.is_lt(0, ent))), S.Call.enters(c, N.Frames.last(fs, None{})))), Gc.And({join == 0 : U32}, {own == False{} : Bool}))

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
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +u0: Mm.Buffers, +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), +u20: S.Link.is(u0, two, 20, ent),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  room: N.Room.now(My.Mem(ps, xs, qs, hp, base, m), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), N.Task.count(own, os, Ta.All(xs, zs))), watch: N.Watched.at(S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), My.Mem(ps, xs, qs, hp, base, m), Ho.none(), H.Show.of(S.Lay{new, olds}, shown), S.Space.watch(Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), 0n), w, List.length(&2, Fl.Frame, S.Call.frames(c))), h: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  N.Task.words(own, c, w, Ta.Es(os, xs, hp), zs, Nil{}, St.After(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), two, S.Cells{My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)):
  +lk = Sl.Slice.links(two)
  +e = recs(ps, xs, qs, Gr.U(lk), hp, cs, hq, hr)
  +c1 = Rs.All(Rl.Ones(xs), Gr.U(Sl.Slice.links(two)), Gr.U(Pa.Up(ps, 0n)), hp, cs)
  +j = Pa.Up(ps, 0n)
  +a0 = {(%e : St.There(Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, _), bs); t0) : St.There(Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, c1), bs)}
  +a1 = {(%e : St.There(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, _), bs); t1) : St.There(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1), bs)}
  +v = St.After(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, c1), bs)
  +sx = Sv.six(Gr.U(lk), ent, ent, join, spec, fc, ready, Kn.Over(Sv0.Low(pc, fp, alt, sp, acc), Shc.Shown(b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, c1)), bs, a1)
  %Equal.sym(St.Stores(), Rs.All(My.Es(ps, xs, qs), Gr.U(lk), 0, hp, cs), c1, e) : N.Task.words(own, c, w, Ta.Es(os, xs, hp), zs, Nil{}, St.After(Ow.Done(b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, _), bs), two, S.Cells{My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))
  Ow.words(own, c, w, os, xs, zs, hp, b, q, g, f1, f2, f3, f4, two, S.Bytes(My.End(ps, xs, qs, hp)), S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, u0, m, My.Mem(ps, xs, qs, hp, base, m), shown, H.Show.of(S.Lay{new, olds}, shown), notes, Ap.app(My.Notes(ps, xs, qs, hp), notes), ss, P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)), S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), j, ej, k, l8, le8, fits, fu, a0, a1, ho, he, u20, mk,
    l21 => joins(v, two, join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), Ow.got20(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), Ow.got44(v, Gr.U(lk), ent, ent, join, spec, fc, ready, sx), l21, jo), room, watch, h)

# what the memory law gives, and then the rest
def turn.of(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +m0: H.Mem(), +u0: Mm.Buffers,
  +b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), +u20: S.Link.is(u0, two, 20, ent),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  +ct: Gc.Le(Rl.Count(My.Es(ps, xs, qs)), 8n), +tc: St.There(cs, bs), +sc: N.Scan.none(St.After(cs, bs), two), +nf: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(os, S.Own.depth(own))),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), +pl: N.Own.place(own, St.After(cs, bs), two), +rd: N.Ready.now(ready, S.Own.count(own), os, said), +view: S.View.of(bs2, l, two, St.After(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs)),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), S.Cells{My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)),
  +bef: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), h: My.After(y, l, m0, My.Mem(ps, xs, qs, hp, base, m), shown, H.Show.of(S.Lay{new, olds}, shown), notes, My.Notes(ps, xs, qs, hp), ss, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs)))), N.Task.count(own, os, Ta.All(xs, zs)), w, List.length(&2, Fl.Frame, S.Call.frames(c)), Ta.Es(os, xs, hp))) ->
  Hp.Ex(S.Cells, ds => Gc.And(Nc.Cells.next(l, y, S.Cells{m0, shown, notes, ss}, ds), Nc.Task.start(N.Prog{bp, n, y, top, two, ms}, ep, said, ds, bs2, l, own, c, Ta.Es(os, xs, hp)))):
  ((room, watch), (+recs2, +nx)) = h
  +tw = task(b, q, g, f1, f2, f3, f4, l, t, own, c, w, os, xs, zs, ps, qs, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, nb, two, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, u0, hq, hr, ej, k, l8, le8, fits, fu, t0, t1, u20, ho, he, mk, jo, room, watch, bef)
  +sa = Sa.start(bp, n, y, top, two, ms, l, own, c, w, Ta.Es(os, xs, hp), zs, My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)), Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, k, ct, tc, t0, t1, sc, call, Nd.noted(os, xs, hp, zs, c, S.Own.depth(own), nf), tw)
  (S.Cells{My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))}, (nx, Go.goes(bp, n, y, top, two, ms, ep, said, bs2, l, own, c, w, os, xs, zs, My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), ss, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next), My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs, bs, k, ct, tc, t0, t1, l47, l17, pl, rd, view, recs2, sa)))

# LAW
def turn(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +m0: H.Mem(), +u0: Mm.Buffers,
  +b: Bool, +q: Bool, +g: Bool, +f1: Bool, +f2: Bool, +f3: Bool, +f4: Bool, +l: Nat, +t: Nat, +own: Maybe<&2, S.Own>, +c: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +ps: Rs.Ones(), +qs: Rs.Ones(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>,
  +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +np: Nat, +nb: U32, +two: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers, +hq: Pa.Quiet(ps), +hr: Pa.Quiet(qs), +ej: {Nat.add(S.Own.count(own), Ls.Len(os)) == Pa.Up(ps, 0n) : Nat}, +k: Rl.Links(Sl.Slice.links(two)),
  +l8: Gc.Le(Nat.add(Pa.Up(ps, 0n), Rl.Count(Rl.Ones(xs))), 8n), +le8: Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), 8n), +fits: Pc.Fits(N.Task.count(own, os, Ta.All(xs, zs))), +fu: Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(os, xs, hp))), zs),
  +t0: St.There(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), +t1: St.There(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs), +u20: S.Link.is(u0, two, 20, ent),
  +ho: Ow.Owns(own, cs, bs, Sl.Slice.links(two)), +he: Rl.Offers(os, cs, bs, Sl.Slice.links(two), Gr.U(Rl.Rec(S.Own.count(own)))), +mk: Ta.Marks(S.Own.count(own), Ta.Es(os, xs, hp), fc), +jo: Joins(join, ent, fc, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(os, S.Watched.noted(Ta.All(xs, zs))))),
  +ct: Gc.Le(Rl.Count(My.Es(ps, xs, qs)), 8n), +tc: St.There(cs, bs), +sc: N.Scan.none(St.After(cs, bs), two), +nf: N.Noted.fine(Ta.All(xs, zs), c, N.Entries.deep(os, S.Own.depth(own))),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), +pl: N.Own.place(own, St.After(cs, bs), two), +rd: N.Ready.now(ready, S.Own.count(own), os, said), +view: S.View.of(bs2, l, two, St.After(Go.Ends(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Sl.Slice.links(two), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, pc, fp, alt, sp, acc, ent, ent, join, spec, fc, ready, cs), bs)),
  +call: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Sr.Words(My.Es(ps, xs, qs), b, q, g, f1, f2, f3, f4, Gr.U(Sl.Slice.links(two)), hp, S.Bytes(tp), S.Bytes(start), S.Bytes(lim), nb, cs), bs), S.Cells{My.Mem(ps, xs, qs, hp, base, m), H.Show.of(S.Lay{new, olds}, shown), Ap.app(My.Notes(ps, xs, qs, hp), notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next))}, Ss.Showed(b, q, g, t, My.End(ps, xs, qs, hp), start, lim, tp, en, base, np, next)),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +ly: {Rt.Layout.spare(y) == 64n : Nat}, +l9: Gc.Le(964n, base), +bh: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr), +a4: Gc.Le(4n, hp), +fm: H.Flat.none(m),
  +hl: Mn.Near(lr), +hm: Mn.Near(lim), +eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +le: Gc.Le(My.End(ps, xs, qs, hp), Nat.add(48n, hp)), +far: Gc.Le(64n, Ss.Far(np, Ss.At(b, tp, My.End(ps, xs, qs, hp)))), +ft: Fe.Fits(q, g, l, Ss.At(b, tp, My.End(ps, xs, qs, hp)), en, np), +cn: Gc.Le(N.Task.count(own, os, Ta.All(xs, zs)), 24n),
  +hw: S.Holds(m, S.Lay{new, olds}, shown, Rf.Frames.tree(S.Call.frames(c)), w), +stay: N.Stay(N.Lane.others(l, y, S.Cells{m0, shown, notes, ss}), m, m0), +old0: S.Records.at(os, S.Cells{m, shown, notes, ss}), +bef: N.Task.words(own, c, w, os, Ta.All(xs, zs), Nil{}, u0, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  Hp.Ex(S.Cells, ds => Gc.And(Nc.Cells.next(l, y, S.Cells{m0, shown, notes, ss}, ds), Nc.Task.start(N.Prog{bp, n, y, top, two, ms}, ep, said, ds, bs2, l, own, c, Ta.Es(os, xs, hp)))):
  turn.of(bp, n, y, top, ms, ep, said, bs2, m0, u0, b, q, g, f1, f2, f3, f4, l, t, own, c, w, os, xs, zs, ps, qs, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, nb, two, pc, fp, alt, sp, acc, ent, join, spec, fc, ready, cs, bs, hq, hr, ej, k, l8, le8, fits, fu, t0, t1, u20, ho, he, mk, jo, ct, tc, sc, nf, l47, l17, pl, rd, view, call, bef,
    My.shows(b, q, g, l, y, t, own, c, w, os, xs, zs, ps, qs, m0, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, new, olds, np, hq, hr, ej, e, fine, ly, l9, bh, od, ti, a4, fm, hl, hm, eb, le, far, ft, cn, hw, stay, old0,
      Ls.room.of(own, c, w, os, Ta.All(xs, zs), u0, two, m, shown, notes, ss, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, bef), Ls.watched.of(own, c, w, os, Ta.All(xs, zs), u0, two, m, shown, notes, ss, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}, bef)))
