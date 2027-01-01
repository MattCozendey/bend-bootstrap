# The tasks in front of the own one, behind Show
# ==============================================
#
#   parked   LEMMA: a parked program stays parked when the first lane shows its frames

import Base
import Base
import ./lanes_flag_quiet.bend as Fq
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ./lanes_rest_parks.bend as Hpk
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_more_around.bend as Mar
import ./lanes_more_begin.bend as Mbg
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_ran.bend as Mrn
import ./lanes_more_stand.bend as Msd
import ./lanes_more_stays.bend as Mstay
import ./lanes_more_task.bend as Mtk
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ./lanes_topped.bend as Td2

def Bs() -> Data:
  Mm.Buffers

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Facts(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Mar.Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, My.Es(ps2, xs, qs))

def facts(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  (((((_, (+sv, _)), (_, ((+a1, (+wi, +a2)), (((_, +sl), _), +vw)))), _), (((((_, +ou), _), ((+tw, (+pv, +lg)), _)), _), ((_, ((+ln, _), (+th, _))), _))), (_, (_, (_, (_, (_, (_, +f16))))))) = h
  (_, (((_, (_, (_, +bh))), _), _)) = ou
  (((a1, a2), (wi, vw)), (((sv, sl), (tw, (pv, lg))), ((f16, th), ((Mrn.room(y, l, ss, shown, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, ou), bh), ln))))

def last.view(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> S.View.of(bs2, l, two, So.Out(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i))):
  (_, (_, (_, (_, (_, (+w, _)))))) = h
  w

def moved(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), z: Mar.Zeros(us, bb)) -> Gc.And(Mstay.Two(bs2, us), Mar.Zeros(bs2, bb)):
  Mar.around(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bb, hp, q, My.Es(ps2, xs, qs), N.Task.count(own, es, Ta.All(xs, zs)), Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), bs2, facts(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), last.view(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h), z)

def late(+bb: Nat) -> {Nat.add(1n+bb, 958n) == Td2.Late(bb) : Nat}:
  Equal.cong(Nat, Nat, k => 1n+k, Nat.add(bb, 958n), Nat.add(958n, bb), K.add.comm(bb, 958n))

def first(+bb: Nat) -> {Nat.add(bb, 0n) == bb : Nat}:
  K.add.zero(bb)

# the two places of the watched frames, for a space whose frames are in front of 960 + bb
def High(+bb: Nat, +v: Bs()) -> Data:
  Gc.And(Mar.Zero(v, Nat.add(bb, 0n)), Mar.Zero(v, Nat.add(1n+bb, 958n)))

def high(+bb: Nat, +v: Bs(), h: Mar.Zeros(v, bb)) -> High(bb, v):
  (a, b) = h
  ((%Equal.sym(Nat, Nat.add(bb, 0n), bb, first(bb)) : Mar.Zero(v, _); a), (%Equal.sym(Nat, Nat.add(1n+bb, 958n), Td2.Late(bb), late(bb)) : Mar.Zero(v, _); b))

def low(+bb: Nat, +v: Bs(), h: High(bb, v)) -> Mar.Zeros(v, bb):
  (a, b) = h
  ((%first(bb) : Mar.Zero(v, _); a), (%late(bb) : Mar.Zero(v, _); b))

def zeros(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Hpk.Highs(Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), us)) -> Mar.Zeros(us, bb):
  low(bb, us, h)

def highs(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mar.Zeros(bs2, bb)) -> Hpk.Highs(Mbg.New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), bs2):
  high(bb, bs2, h)

def highs.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), z: Hpk.Highs(Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), us)) -> Hpk.Highs(Mbg.New(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), bs2):
  highs(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, K.p2.snd(Mstay.Two(bs2, us), Mar.Zeros(bs2, bb), moved(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, h, zeros(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2, z))))
