# Show writes only words of the lane
# ==================================
#
#   kept    LEMMA: keeps of ./lanes_more_wrote.bend for the numbers of ./lanes_more_task.bend

import Base
import Base
import ./lanes_apart.bend as Ap
import ./lanes_atop.bend as At
import ./lanes_shows_ends.bend as Ed
import ./lanes_flag_quiet.bend as Fq
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Lsx
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_more_begin.bend as Mbg
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_due.bend as Mdu
import ./lanes_more_hyp.bend as Mhy
import ./lanes_more_keeps.bend as Mk
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_parts.bend as Mpt
import ./lanes_more_runs.bend as Mr
import ./lanes_more_ran.bend as Mrn
import ./lanes_more_stand.bend as Msd
import ./lanes_more_shown.bend as Msh
import ./lanes_more_slots.bend as Msl
import ./lanes_more_space.bend as Msp
import ./lanes_more_step.bend as Mst
import ./lanes_more_task.bend as Mtk
import ./lanes_more_writes.bend as Mw
import ./lanes_more_wrote.bend as Mwr
import ./lanes_shows_memory.bend as My
import ./lanes_more_zones.bend as Mz
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ./lanes_note_law.bend as Nl
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_pieces.bend as P
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_rest.bend as Rst
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_saved.bend as Saxx
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Machine/proofs/stores.bend as St
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Facts(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(Gc.And(So.Sized(two, v), Gc.Le(64n, i)), Gc.And(Tax.Within(gg, i, Ed.Lk(two)), Mw.Two(t, bb))), Gc.And(Gc.And(Gc.And(Wa.Pages(v, q), Nl.Long(bb, q)), Gc.And(St.There(Mpa.Hw(My.Es(ps2, xs, qs), two, vs, v, hp), v), Wa.Fits16(q))),
    Gc.And(Gc.And(Ap.Of(ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), Gc.Le(1n+l, 64n)), Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds))))

def facts(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  ((((((_, (+sv, _)), (_, ((+lo, _), _))), (_, ((_, (+wi, _)), _))), ((+of, _), _)), (((((_, +ou), _), ((+tw, (+pv, +lg)), _)), _), ((_, (_, (+th, _))), _))), (_, (_, ((+hl, _), (_, (_, (_, +f16))))))) = h
  (((sv, lo), (wi, tw)), (((pv, lg), (th, f16)), ((of, hl), ou)))

def ends.in(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +c8: Gc.Le(Rl.Count(My.Es(ps2, xs, qs)), 8n), h: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Gc.Le(Rs.All.end(My.Es(ps2, xs, qs), hp), Mn.T(13n, q)):
  K.le.trans(Rs.All.end(My.Es(ps2, xs, qs), hp), Nat.add(48n, hp), Mn.T(13n, q), Msl.eight(My.Es(ps2, xs, qs), hp, c8), Mrn.room(y, l, ss, shown, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, h))

def Kept(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Saxx.Keeps(Rst.Zones(N.Prog{bp, n, y, top, two, ms}, l, S.Cells{m0, shown, notes, ss}, Nil{}, Mz.Links(), Nil{}), us, bs2)

def run.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +ds: Bs(), +ys: Bs(), h: Mhy.Runs(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, ds, ys)) ->
  Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)),
    So.Out(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)), bs2, Ko.Start(l, two), Ko.Size(two)):
  ((_, (_, (+r, _))), _) = h
  r

def turn.as(+xs: Vs(), +bb: Nat, +c: Nat, +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ys: Vs(), +ws2: Vs(), +gg: Tax.Gave, +i: Nat, +hs: St.Stores(), +w: Bs(), h: Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, So.Out(two, ws2, Mr.Last(gg, i, At.Cs(xs, bb, c), hs, v)), w, Ko.Start(l, two), Ko.Size(two))) ->
  Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, So.Out(two, ws2, Mr.Last(gg, i, Td2.Cs(bb, c, At.Keep(xs)), hs, v)), w, Ko.Start(l, two), Ko.Size(two)):
  %At.cs(xs, bb, c) : Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, ys, So.Out(two, ws2, Mr.Last(gg, i, _, hs, v)), w, Ko.Start(l, two), Ko.Size(two))
  h

def short(+es: Rs.Ones(), +c: Gc.Le(Rl.Count(es), 8n)) -> Gc.Le(List.length(&2, Rs.One, es), 8n):
  %Msh.count(es) : Gc.Le(_, 8n)
  c

def cells.in(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +of: Ap.Of(ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)), +f16: Wa.Fits16(q), +lg: Nl.Long(bb, q)) -> Tk.Cells.in([Lsx.At(bb), Lsx.At(Td2.Late(bb))], Rst.Zones(N.Prog{bp, n, y, top, two, ms}, l, S.Cells{m0, shown, notes, ss}, Nil{}, Mz.Links(), Nil{})):
  +g = {N.Prog{bp, n, y, top, two, ms} : N.Prog}
  +cs0 = {S.Cells{m0, shown, notes, ss} : S.Cells}
  +rs = {My.Es(ps2, xs, qs) : Rs.Ones()}
  +sp = {Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds) : S.Space}
  Mw.cells(g, l, cs0, Nil{}, Mz.Links(), Nil{}, sp, bb, K.sub.add(960n, bb), of, Mwr.near(bb, q, f16, lg))

def shows.in(+rs: Rs.Ones(), +l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +g: N.Prog, +cs: S.Cells, +q: Nat, +hp: Nat, +s: S.Space, +et: {N.Prog.two(g) == two : Nat}, +ro: Rst.Room(two), +c8: Gc.Le(Rl.Count(rs), 8n), +cv: P.Cover(Rk.All.notes(rs, hp, Nil{}), Wa.Room(N.Prog.layout(g), s)), +of: Ap.Of(N.Cells.lanes(cs), l, s), +hl: Gc.Le(1n+l, 64n), +f16: Wa.Fits16(q), +h: Gc.Le(Rs.All.end(rs, hp), Mn.T(13n, q))) ->
  Mk.Ins(Mdu.Hs(rs, two, vs, v, hp), Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, two)):
  %et : Mk.Ins(Mdu.Hs(rs, _, vs, v, hp), Rst.Zones(g, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, _))
  Mwr.hs(rs, vs, v, hp, g, l, cs, hl, (%Equal.sym(Nat, N.Prog.two(g), two, et) : Rst.Room(_); ro), short(rs, c8), Mwr.cells(rs, hp, q, g, l, cs, s, f16, h, of, cv))

def kept.gen(+rs: Rs.Ones(), +c: Nat, +two: Nat, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +cs: S.Cells, +l: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +us: Bs(), +t: U32, +i: Nat, +gg: Tax.Gave, +sets: Lt.Sets(), +hp: Nat, +bb: Nat, +q: Nat, +bs2: Bs(), +p1: La.Two, +g1: Tax.Gave, +ro: Rst.Room(two), +hl: Gc.Le(1n+l, 64n), +sv: So.Sized(two, v), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)), +tw: Mw.Two(t, bb), +pv: Wa.Pages(v, q), +lg: Nl.Long(bb, q), +th: St.There(Mdu.Hs(rs, two, vs, v, hp), v), +f16: Wa.Fits16(q),
  +ce: Tk.Cells.in([Lsx.At(bb), Lsx.At(Td2.Late(bb))], Rst.Zones(N.Prog{bp, n, y, top, two, ms}, l, cs, Nil{}, Mz.Links(), Nil{})), +ih: Mk.Ins(Mdu.Hs(rs, two, vs, v, hp), Rst.Zones(N.Prog{bp, n, y, top, two, ms}, l, cs, Nil{}, Mz.Links(), Nil{}), Ko.Start(l, two)),
  o: Mwr.Old(l, two, vs, v, bs, ws, us, t, i, p1, g1), t2: Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, Mpa.Ws(rs, two, vs, v, hp, bb, c, ws, sets), Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i)), So.Out(two, Mpa.Ws(rs, two, vs, v, hp, bb, c, ws, sets), Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i)), bs2, Ko.Start(l, two), Ko.Size(two))) -> Saxx.Keeps(Rst.Zones(N.Prog{bp, n, y, top, two, ms}, l, cs, Nil{}, Mz.Links(), Nil{}), us, bs2):
  +xs = {Mbh.Xs(rs, two, vs, v, hp, Ne.Ba(bb), Gr.U(c)) : Vs()}
  +ys = {So.Out.vars(two, Mpa.Ws(rs, two, vs, v, hp, bb, c, ws, sets), Mpa.Mem(rs, two, vs, v, hp, bb, c, gg, i)) : Vs()}
  Mwr.keeps(N.Prog{bp, n, y, top, two, ms}, l, cs, t, i, p1, g1, gg, bb, c, At.Keep(xs), Mdu.Hs(rs, two, vs, v, hp), vs, v, bs, ws, ys, Mpa.Ws(rs, two, vs, v, hp, bb, c, ws, sets), us, bs2, hl, ro, sv, o,
    turn.as(xs, bb, c, l, two, vs, v, bs, ys, Mpa.Ws(rs, two, vs, v, hp, bb, c, ws, sets), gg, i, Mdu.Hs(rs, two, vs, v, hp), bs2, t2), lo, wi, tw, Td2.there(bb, c, At.Keep(xs), v, q, f16, pv, At.long(bb, q, lg)), th, ce, ih)

def kept.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +p1: La.Two, +g1: Tax.Gave, +ro: Rst.Room(two), +c8: Gc.Le(Rl.Count(My.Es(ps2, xs, qs)), 8n), +cv: P.Cover(My.Notes(ps2, xs, qs, hp), Wa.Room(y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))), o: Mwr.Old(l, two, vs, v, bs, ws, us, t, i, p1, g1),
  t2: Tk.Turn(Mst.Code(), Gr.U(l), vs, v, bs, So.Out.vars(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)),
    So.Out(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)), bs2, Ko.Start(l, two), Ko.Size(two)), h: Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Kept(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  (((+sv, +lo), (+wi, +tw)), (((+pv, +lg), (+th, +f16)), ((+of, +hl), +ou))) = h
  kept.gen(My.Es(ps2, xs, qs), N.Task.count(own, es, Ta.All(xs, zs)), two, bp, y, n, ms, top, S.Cells{m0, shown, notes, ss}, l, vs, v, bs, ws, us, t, i, gg, sets, hp, bb, q, bs2, p1, g1, ro, hl, sv, lo, wi, tw, pv, lg, th, f16, cells.in(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, of, f16, lg),
    shows.in(My.Es(ps2, xs, qs), l, two, vs, v, N.Prog{bp, n, y, top, two, ms}, S.Cells{m0, shown, notes, ss}, q, hp, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), {==}, ro, c8, cv, of, hl, f16, ends.in(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, c8, ou)), o, t2)

def cover(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mbg.Places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> P.Cover(My.Notes(ps2, xs, qs, hp), Wa.Room(y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))):
  ((_, +c), _) = h
  c

# LEMMA
def kept(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +ds: Bs(), +ys: Bs(), +ro: Rst.Room(two), +h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), ru: Mhy.Runs(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, ds, ys), o: Hp.Ex(La.Two, p1 => Hp.Ex(Tax.Gave, g1 => Mwr.Old(l, two, vs, v, bs, ws, us, t, i, p1, g1)))) -> Kept(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  (+p1, (+g1, +k)) = o
  kept.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, p1, g1, ro, Mpt.count(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), cover(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, Mbg.places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h)), k, run.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, ds, ys, ru), facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h))
