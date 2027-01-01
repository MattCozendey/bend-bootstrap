# The start behind Show, and the step of the cells: LEMMA task of ./lanes_more_goal.bend with the rest of the memory as before
# ==========================================================================================================================

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_shows_free.bend as Fe
import ./lanes_flag_quiet.bend as Fq
import ./lanes_fresh.bend as Frx
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ./lanes_lane_call.bend as Lc
import ./lanes_enter_step.bend as Les
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_more_cells.bend as Mc
import ./lanes_more_class.bend as Mcl
import ./lanes_more_call.bend as Mcx
import ./lanes_more_due.bend as Mdu
import ./lanes_more_goal.bend as Mgl
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_parts.bend as Mpt
import ./lanes_more_places.bend as Mpx
import ./lanes_more_stand.bend as Msd
import ./lanes_more_slots.bend as Msl
import ./lanes_more_task.bend as Mtk
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_more_news.bend as Ne
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_pieces.bend as P
import ./lanes_records_kept.bend as Rk
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ./lanes_rest.bend as Rst
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_shows_space.bend as Sp
import ./lanes_shows_spans.bend as Spn
import ./lanes_show_space.bend as Ss
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Spots() -> Data:
  H.Spots()

# what the lane shows, its new notes
def Js(+new: Spots(), +olds: Spots()) -> Spots():
  Ap.app(H.Spots.cells(new), H.Spots.cells(olds))

def Ns(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat) -> Spots():
  My.Notes(ps2, xs, qs, hp)

def New(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> S.Space:
  Mgl.New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)

def Mem(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> H.Mem():
  Mc.Mem(y, ss, l, Mgl.Mem(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), m0)

def Cells(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> S.Cells:
  S.Cells{Mem(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), Ap.app(Js(new, olds), shown), Ap.app(Ns(ps2, xs, qs, hp), notes), P.Lanes.put(ss, l, New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))}

def assoc(xs: Spots(), +ys: Spots(), +zs: Spots()) -> {Ap.app(xs, Ap.app(ys, zs)) == Ap.app(Ap.app(xs, ys), zs) : Spots()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Spots(), Spots(), r => Con{x, r}, Ap.app(rest, Ap.app(ys, zs)), Ap.app(Ap.app(rest, ys), zs), assoc(rest, ys, zs))

def one.some(e: Rs.One, +a: Nat, +ns: Spots(), h: Spn.Some(ns)) -> Spn.Some(Rk.One.notes(e, a, ns)):
  match e:
    case Rs.One{True{}, True{}, _, _, _, _, _}:
      ({==}, h)
    case Rs.One{True{}, False{}, _, _, _, _, _}:
      h
    case Rs.One{False{}, _, _, _, _, _, _}:
      h

def all.some(es: Rs.Ones(), +a: Nat, +ns: Spots(), h: Spn.Some(ns)) -> Spn.Some(Rk.All.notes(es, a, ns)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      all.some(rest, Rs.Next(e, a), Rk.One.notes(e, a, ns), one.some(e, a, ns, h))

def some(+ps2: Rs.Ones(), +xs: Rl.News(), +qs: Rs.Ones(), +hp: Nat) -> Spn.Some(Ns(ps2, xs, qs, hp)):
  all.some(My.Es(ps2, xs, qs), hp, Nil{}, Unit{})

def four.of(+a: Nat, +bb: Nat, h: Gc.Le(4n, bb)) -> Gc.Le(4n, Nat.sub(Nat.add(a, bb), a)):
  %Equal.sym(Nat, Nat.sub(Nat.add(a, bb), a), bb, K.sub.add(a, bb)) : Gc.Le(4n, _)
  h

def four(+bb: Nat, h: Gc.Le(64n, bb)) -> Gc.Le(4n, Nat.sub(Nat.add(960n, bb), S.Watch.words())):
  four.of(960n, bb, K.le.trans(4n, 64n, bb, {==}, h))

def Places(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(P.Cover(Js(new, olds), Wa.Room(y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))), P.Cover(Ns(ps2, xs, qs, hp), Wa.Room(y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds)))), Gc.And(Les.Order(y, New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)), Mpx.Right(l, y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))))

def places.at(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +la: Mpt.Lays(y, start, lim, bb, old, hp, lr), +nu: Mcx.Nums(Ak.Limit(v), Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +c8: Gc.Le(Rl.Count(My.Es(ps2, xs, qs)), 8n), +sn: Gc.Le(64n, Ss.Far(Mcl.Np(two, vs, v), Ss.At(Ak.Limit(v), tp, Rs.All.end(My.Es(ps2, xs, qs), hp)))), +f: Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(Rs.All.end(My.Es(ps2, xs, qs), hp))), Mdu.Gq(two, vs, v, S.Bytes(Rs.All.end(My.Es(ps2, xs, qs), hp))), l, Ss.At(Ak.Limit(v), tp, Rs.All.end(My.Es(ps2, xs, qs), hp)), en, Mcl.Np(two, vs, v)),
  h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  (+hb, (+sp, (_, (+bh, (+od, +ti))))) = la
  ((_, ((_, (+nlim, +nlr)), _)), _) = nu
  (((_, ((+of, _), (((_, (_, (+fi, _))), _), _))), (((((_, (((+fit, _), _), _)), +re), _), _), _)), _) = h
  Mpx.shows(Ak.Limit(v), Mdu.Q(two, vs, v, Mdu.P(My.Es(ps2, xs, qs), hp)), Mdu.Gq(two, vs, v, Mdu.P(My.Es(ps2, xs, qs), hp)), l, y, Sp.Tn(Ak.Limit(v), Mdu.Q(two, vs, v, Mdu.P(My.Es(ps2, xs, qs), hp)), Rs.All.end(My.Es(ps2, xs, qs), hp), tp, Mcl.Np(two, vs, v)), m0, shown, notes, ss, start, lim, Nat.add(960n, bb), old, hp, lr, fr, to, tp, full, en, next, new, olds, Rs.All.end(My.Es(ps2, xs, qs), hp), Ns(ps2, xs, qs, hp), Mcl.Np(two, vs, v),
    of, fi, sp, four(bb, hb), bh, od, ti, nlr, nlim, Mcx.limit(v, start, lim, Ne.Base(bb), hp, lr, tp, en, re), Rk.fit(My.Es(ps2, xs, qs), hp), Msl.eight(My.Es(ps2, xs, qs), hp, c8), sn, f, Frx.spans.are(y, 0n, m0, shown, notes, ss, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), of, fi), fit)

# LEMMA
def places(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  +nu = Mpt.nums(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h)
  places.at(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, Mpt.lays.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), nu, Mpt.count(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), Mpt.far(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), Mpt.fits(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, nu, h), h)

def Goal(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Lc.Start.now(N.Prog{bp, n, y, top, two, ms}, ep, said, Cells(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), bs2, l, own, e, Ta.Es(es, xs, hp)), Gc.And(Rst.Cells.step(y, l, Nil{}, Nil{}, S.Cells{m0, shown, notes, ss}, Cells(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)), Mpx.Right(l, y, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))))

def turned(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +y: Rt.Layout, +m: H.Mem(), +m0: H.Mem(), +new: Spots(), +olds: Spots(), +shown: Spots(), +ns: Spots(), +notes: Spots(), +ss: List<&2, S.Lane>, +bs: Bs(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>,
  h: Gc.And(Nc.Task.now(g, ep, said, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), ns, ss}, bs, l, own, e, es), Gc.And(S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), ns, ss}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, m, m0), N.Stay(notes, m, m0))))) ->
  Gc.And(Nc.Task.now(g, ep, said, S.Cells{m, Ap.app(Js(new, olds), shown), ns, ss}, bs, l, own, e, es), Gc.And(S.Cells.fine(y, S.Cells{m, Ap.app(Js(new, olds), shown), ns, ss}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, m, m0), N.Stay(notes, m, m0)))):
  (%assoc(H.Spots.cells(new), H.Spots.cells(olds), shown) : Gc.And(Nc.Task.now(g, ep, said, S.Cells{m, _, ns, ss}, bs, l, own, e, es), Gc.And(S.Cells.fine(y, S.Cells{m, _, ns, ss}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, m, m0), N.Stay(notes, m, m0)))); h)

def Turned(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  +k = {Mgl.Mem(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2) : H.Mem()}
  Gc.And(Nc.Task.now(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{k, Ap.app(Js(new, olds), shown), Ap.app(Ns(ps2, xs, qs, hp), notes), P.Lanes.put(ss, l, New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))}, bs2, l, own, e, Ta.Es(es, xs, hp)),
    Gc.And(S.Cells.fine(y, S.Cells{k, Ap.app(Js(new, olds), shown), Ap.app(Ns(ps2, xs, qs, hp), notes), P.Lanes.put(ss, l, New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))}), Gc.And(N.Stay(Con{Se.Bottom(), shown}, k, m0), N.Stay(notes, k, m0))))

def begin.at(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +fw: N.Spaces.few(ss), +pl: Places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), +go: Turned(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Goal(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  ((+c1, +c2), (+or, +ri)) = pl
  (+tk, (+f2, (+w1, +w2))) = go
  (((_, ((+of, _), (((_, (_, (+fi, (+od, _)))), _), _))), _), (_, (_, ((+hl, _), _)))) = h
  +k = {Mgl.Mem(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2) : H.Mem()}
  (Mc.start(N.Prog{bp, n, y, top, two, ms}, ep, said, y, l, m0, k, shown, notes, Js(new, olds), Ns(ps2, xs, qs, hp), ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), bs2, own, e, Ta.Es(es, xs, hp), of, fi, c1, c2, w1, w2, tk),
    (Mc.step(y, l, m0, k, shown, notes, Js(new, olds), Ns(ps2, xs, qs, hp), ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), hl, of, fi, f2, Spn.some(new, olds), some(ps2, xs, qs, hp), c1, c2, or, od, fw), ri))

# LEMMA
def begin(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +fw: N.Spaces.few(ss), +h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Goal(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  begin.at(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, fw, places(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), turned(N.Prog{bp, n, y, top, two, ms}, ep, said, y, Mgl.Mem(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), m0, new, olds, shown, Ap.app(Ns(ps2, xs, qs, hp), notes), notes, P.Lanes.put(ss, l, New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)), bs2, l, own, e, Ta.Es(es, xs, hp), Mgl.task(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h)), h)
