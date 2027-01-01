# The premises of LEMMA turn of ./lanes_shows_turn.bend, from Hyp of ./lanes_more_task.bend
# =========================================================================================

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_ends.bend as Ed
import ./lanes_shows_free.bend as Fe
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ./lanes_shows_turn.bend as Lst
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_more_class.bend as Mcl
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_call.bend as Mcx
import ./lanes_more_due.bend as Mdu
import ./lanes_more_late.bend as Mla
import ./lanes_more_links.bend as Mli
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_end.bend as Mnd
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_ran.bend as Mrn
import ./lanes_more_saves.bend as Msa
import ./lanes_more_stand.bend as Msd
import ./lanes_more_shown.bend as Msh
import ./lanes_more_slots.bend as Msl
import ./lanes_more_space.bend as Msp
import ./lanes_more_sure.bend as Msu
import ./lanes_more_task.bend as Mtk
import ./lanes_more_view.bend as Mvi
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ./lanes_next_joined.bend as Nj
import ./lanes_note_run.bend as Nrx
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_shows_pads.bend as Pa
import ./lanes_program.bend as Pr
import ./lanes_records_all.bend as Ra
import ../../../../Compiler/Select/proofs/rel.bend as Rf
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_show.bend as Sh
import ./lanes_saves_on.bend as So
import ./lanes_show_space.bend as Ss
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ../../tuning.bend as Tn
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The numbers of the room
# -----------------------

def deep(+y: Rt.Layout, +bb: Nat, +ey: {y == Tn.layout() : Rt.Layout}, h: Gc.Le(Rt.Layout.start(y), Nat.add(960n, bb))) -> Gc.Le(64n, bb):
  {(%ey : Gc.Le(Rt.Layout.start(_), Nat.add(960n, bb)); h) : Gc.Le(Rt.Layout.start(Tn.layout()), Nat.add(960n, bb))}

def Lays(+y: Rt.Layout, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat) -> Data:
  Gc.And(Gc.Le(64n, bb), Gc.And({Rt.Layout.spare(y) == 64n : Nat}, Gc.And(Gc.Le(964n, Ne.Base(bb)), Gc.And(Gc.Le(Ne.Base(bb), start), Gc.And(Gc.Le(Sh.Near(y, lim), old), Gc.Le(hp, lr))))))

def lays(+y: Rt.Layout, +q: Nat, +l: Nat, +ss: List<&2, S.Lane>, +shown: H.Spots(), +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +ey: {y == Tn.layout() : Rt.Layout}, h: Msp.Out(y, q, l, ss, shown, start, lim, bb, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds)) -> Lays(y, start, lim, bb, old, hp, lr):
  ((((+s0, _), (+sp, _)), ((+bs, +ol), ((+hl, _), _))), (((_, (_, (+l9, _))), _), _)) = h
  (deep(y, bb, ey, s0), (sp, (l9, (bs, (ol, hl)))))

def lays.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Lays(y, start, lim, bb, old, hp, lr):
  (((_, (_, (((_, (+ey, _)), _), _))), (((((_, +ou), _), _), _), _)), _) = h
  lays(y, q, l, ss, shown, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, ey, ou)

def count(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Gc.Le(Rl.Count(My.Es(ps2, xs, qs)), 8n):
  ((_, (_, (((_, ((+ln, _), _)), _), _))), _) = h
  Msh.most(My.Es(ps2, xs, qs), ln)

# LEMMA
def nums(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Mcx.Nums(Ak.Limit(v), Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en):
  ((_, (((((_, +ou), +re), _), _), (((_, ((+ln, _), _)), _), _))), _) = h
  Mcx.nums(Ak.Limit(v), y, q, l, ss, shown, Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, Mcx.limit(v, start, lim, Ne.Base(bb), hp, lr, tp, en, re), Msl.eight(My.Es(ps2, xs, qs), hp, Msh.most(My.Es(ps2, xs, qs), ln)), ou)

# The call
# --------

def pointers(+ms: Lw.Marks(), +mz: Lw.Marks(), +es: Rs.Ones(), +n: Lr.Nums, +b: Nat, +m: H.Mem(), +e: {ms == mz : Lw.Marks()}, h: Ra.Pointers(es, n, mz, b, m)) -> Ra.Pointers(es, n, ms, b, m):
  %Equal.sym(Lw.Marks(), ms, mz, e) : Ra.Pointers(es, n, _, b, m)
  h

def based(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +sz: So.Sized(two, u), +pu: Wa.Pages(u, q), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Mcx.Base.of(l, two, vs, v, u, n, ms, top, e, kw, S.Cpu{pc, fp, alt, sp, acc}, m, shown, My.Es(ps2, xs, qs), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds):
  (((_, ((+of, _), ((((_, +em), (_, (+fi, _))), _), _))), (((((_, +ou), _), _), _), (((_, ((+ln, _), (_, (+po, _)))), _), _))), (_, (((_, +et), ((+wi, _), (+fm, (_, +so)))), (_, (_, (_, (_, +f16))))))) = h
  (((f16, pu), (sz, ln)), ((Mrn.room(y, l, ss, shown, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, ou), pointers(ms, Pr.Marks(y, st, ps), My.Es(ps2, xs, qs), n, My.First(Ne.Base(bb)), m, em, po)), ((et, wi), ((fm, Mcx.keeps(y, q, l, ss, shown, notes, m0, m, My.Es(ps2, xs, qs), start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, of, fi, Msl.eight(My.Es(ps2, xs, qs), hp, Msh.most(My.Es(ps2, xs, qs), ln)), ou)), so))))

# LEMMA
def call(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +b0: Mcx.Base.of(l, two, vs, v, u, n, ms, top, e, kw, S.Cpu{pc, fp, alt, sp, acc}, m, shown, My.Es(ps2, xs, qs), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), +nu: Mcx.Nums(Ak.Limit(v), Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) ->
  Mcx.Shows(l, two, vs, v, u, n, ms, top, e, kw, S.Cpu{pc, fp, alt, sp, acc}, m, shown, My.Es(ps2, xs, qs), notes2, ss2, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, S.Bytes(tp), S.Bytes(start), S.Bytes(lim)):
  ((_, ((((_, +re), _), _), _)), (((_, (+ca, _)), _), ((_, (_, (_, (+yes, _)))), ((+lj, +em), (_, (_, (+ee, _))))))) = h
  Mnd.call(l, two, vs, v, u, n, ms, top, e, kw, S.Cpu{pc, fp, alt, sp, acc}, m, shown, My.Es(ps2, xs, qs), notes, ss, notes2, ss2, q, y, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, b0, nu, re, yes, ca, ee)

# LEMMA
def far(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Gc.Le(64n, Ss.Far(Mcl.Np(two, vs, v), Ss.At(Ak.Limit(v), tp, Rs.All.end(My.Es(ps2, xs, qs), hp)))):
  (_, (_, ((_, (_, (_, (_, +so)))), _))) = h
  Mnd.far(Mdu.Nb(two, vs, v), Mcl.Np(two, vs, v), Ss.At(Ak.Limit(v), tp, Rs.All.end(My.Es(ps2, xs, qs), hp)), Mcl.nursery(two, vs, v, so))

# LEMMA
def fits(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +nu: Mcx.Nums(Ak.Limit(v), Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(Rs.All.end(My.Es(ps2, xs, qs), hp))), Mdu.Gq(two, vs, v, S.Bytes(Rs.All.end(My.Es(ps2, xs, qs), hp))), l, Ss.At(Ak.Limit(v), tp, Rs.All.end(My.Es(ps2, xs, qs), hp)), en, Mcl.Np(two, vs, v)):
  ((_, ((((_, +re), _), _), _)), (_, ((_, (_, (_, (+yes, +so)))), ((+lj, +em), (_, (_, (+ee, _))))))) = h
  Mnd.fits(l, two, vs, v, u, Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, lj, em, re, yes, so, nu, ee)

def held.of(+l: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +top: Nat, +c: Ssp.Call, +w: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +u: Bs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +gd: Ssp.T(Ssp.Call.is_good(c)), h: N.Call.at(n, ms, top, l, c, w, S.Cpu{pc, fp, alt, sp, acc}, u, S.Cells{m, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds))) -> S.Holds(m, S.Lay{new, olds}, shown, Rf.Frames.tree(S.Call.frames(c)), w):
  (_, (_, (+ks, (_, (_, (_, (_, (+hh, _)))))))) = h
  Nj.holds(c, w, m, S.Lay{new, olds}, shown, gd, (ks, hh))

# LEMMA
def held(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> S.Holds(m, S.Lay{new, olds}, shown, Rf.Frames.tree(S.Call.frames(e)), kw):
  (_, (((_, (+ca, _)), _), ((_, ((_, +gd), _)), _))) = h
  held.of(l, n, ms, top, e, kw, pc, fp, alt, sp, acc, u, m, shown, notes, ss, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, gd, ca)

# The saved words
# ---------------

# LEMMA
def topped(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Msa.Topped(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Nat.add(S.Own.count(own), Ta.Len(es))):
  (((((_, ((+rv, _), _)), (_, (_, (((+rw, _), _), _)))), (_, (_, (_, (_, ((_, +c24), _)))))), (((_, (_, (((_, (_, (+f, _))), _), _))), +la), (_, (_, +tt)))), _) = h
  Msa.tops(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Nat.add(S.Own.count(own), Ta.Len(es)), rv, rw, c24, K.le.add(Nat.add(S.Own.count(own), Ta.Len(es)), Ta.Lens(Ta.All(xs, zs))), f, la, tt)

def joined(+own: Maybe<&2, S.Own>, +c: Ssp.Call, +kw: Nt.Wd, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +w: Bs(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, h: N.Task.words(own, c, kw, es, nt, Nil{}, w, two, S.Cells{m, shown, notes, ss}, s)) ->
  Gc.And(N.Entries.count(w, two, S.Own.count(own), es), Gc.And(S.Own.at(own, w, two), Gc.And(S.Offers.at(es, w, two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), N.Join.now(w, two, c, S.Call.is_own(own, c), S.Watched.own(own, S.Call.is_own(own, c), S.Watched.entries(es, S.Watched.noted(nt))))))):
  (+a, (_, (+b, (+c1, ((+d, _), _))))) = h
  (a, (b, (c1, d)))

def Words(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(N.Entries.count(Mcs.Saved(two, v, ws, i, t, p, gg), two, S.Own.count(own), es), Gc.And(S.Own.at(own, Mcs.Saved(two, v, ws, i, t, p, gg), two), Gc.And(S.Offers.at(es, Mcs.Saved(two, v, ws, i, t, p, gg), two, Gr.U(Nat.add(64n, Nat.double(S.Own.count(own))))), N.Join.now(Mcs.Saved(two, v, ws, i, t, p, gg), two, e, S.Call.is_own(own, e), S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs)))))))),
    Gc.And(S.Link.is(Mcs.Saved(two, v, ws, i, t, p, gg), two, 20, Gr.U(N.Task.count(own, es, Ta.All(xs, zs)))), S.Link.is(Mcs.Saved(two, v, ws, i, t, p, gg), two, 44, Gr.U(Nat.add(S.Own.count(own), Ta.Len(es))))))

def words(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Words(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2):
  (((_, (_, (_, (_, ((_, (+l20, _)), _))))), (((_, (_, (((+l44, _), _), _))), _), _)), (((_, (_, (_, (_, +tw)))), _), _)) = h
  (joined(own, e, kw, es, Ta.All(xs, zs), Mcs.Saved(two, v, ws, i, t, p, gg), two, m, shown, notes, ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), tw), (l20, l44))

# LEMMA
def joins(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +tq: Msa.Topped(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Nat.add(S.Own.count(own), Ta.Len(es))), h: Words(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) ->
  Lst.Joins(T.D(ws, G.Join()), Gr.U(N.Task.count(own, es, Ta.All(xs, zs))), So.Fc.on(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)), e, S.Call.is_own(own, e), S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs))))):
  ((_, (_, (_, +jn))), (+l20, +l44)) = h
  Msu.joins(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Ed.Last(p, gg, t, i, v), gg, i, Nat.add(S.Own.count(own), Ta.Len(es)), e, S.Call.is_own(own, e), S.Watched.own(own, S.Call.is_own(own, e), S.Watched.entries(es, S.Watched.noted(Ta.All(xs, zs)))), sl, tq, l20, l44, jn)

# LEMMA
def marks(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +tq: Msa.Topped(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Nat.add(S.Own.count(own), Ta.Len(es))), +nu: Mcx.Nums(Ak.Limit(v), Rs.All.end(My.Es(ps2, xs, qs), hp), start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +wo: Words(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Ta.Marks(S.Own.count(own), Ta.Es(es, xs, hp), So.Fc.on(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i))):
  ((((+near, _), _), _), ((+a4, _), _)) = nu
  ((+ec, _), (_, +l44)) = wo
  ((((((_, (+sv, _)), (_, ((+lo, _), _))), (_, ((_, (+wi, _)), _))), _), (((_, ((_, (+pv, +lg)), _)), _), ((((_, ((+hq, +hr), +ek)), ((_, (+l8, +fu)), _)), (_, (+th, _))), _))), (_, (_, (_, (_, (_, (_, +f16))))))) = h
  Msu.marks(ps2, xs, qs, two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, gg, i, Mcs.Saved(two, v, ws, i, t, p, gg), S.Own.count(own), es, zs, q, sv, hq, hr, ek, l8, lo, wi, th, f16, pv, lg, near, a4, {==}, tq, l44, ec, fu)

# LEMMA
def vals(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), +rw: Lt.Room(ws), +tq: Msa.Topped(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, Nat.add(S.Own.count(own), Ta.Len(es))), +l20: S.Link.is(Mcs.Saved(two, v, ws, i, t, p, gg), two, 20, Gr.U(N.Task.count(own, es, Ta.All(xs, zs)))), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) ->
  Mvi.Vals(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i), pc, fp, alt, sp, acc, Gr.U(N.Task.count(own, es, Ta.All(xs, zs))), Gr.U(N.Task.count(own, es, Ta.All(xs, zs))), T.D(ws, G.Join()), 0, So.Fc.on(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i)), U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(N.Task.count(own, es, Ta.All(xs, zs)))))):
  ((_, (_, (_, (_, +tt)))), ((((_, ((+cp, _), _)), _), _), _)) = h
  Msu.vals(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, pc, fp, alt, sp, acc, Ed.Last(p, gg, t, i, v), gg, i, Nat.add(S.Own.count(own), Ta.Len(es)), sl, rw, tq, tt, cp, l20)

def ready.of(+x: U32, +ws: Vs(), +la: Bs(), +two: Nat, +c: Nat, +fc: U32, +ri: U32, +rd: U32, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +said: List<&2, Nat>, +sl: So.Sized(two, la), +e: {x == U32.and(rd, Nrx.Mask(Gr.U(c))) : U32}, +la2: Mla.Late(ws, c, fc, ri, rd), h: N.Ready.of(So.Out(two, ws, la), two, own, es, said)) -> N.Ready.now(x, S.Own.count(own), es, said):
  (+r, (+a, +b)) = h
  Mli.ready(x, r, ws, c, fc, ri, rd, S.Own.count(own), es, said, e, Mcs.some(S.Link(So.Out(two, ws, la), two, G.At.ready()), r, T.D(ws, G.Ready()), a, Ns.six.ready(two, ws, la, Ns.written(two, ws, la, sl))), b, la2)

# LEMMA
def ready(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), +sl: So.Sized(two, Ed.Last(p, gg, t, i, v)), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> N.Ready.now(U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(N.Task.count(own, es, Ta.All(xs, zs))))), S.Own.count(own), es, said):
  ((_, ((_, +la), _)), ((_, ((_, (_, (_, +rd))), _)), _)) = h
  ready.of(U32.and(T.D(vs, G.Ready()), Nrx.Mask(Gr.U(N.Task.count(own, es, Ta.All(xs, zs))))), ws, Ed.Last(p, gg, t, i, v), two, N.Task.count(own, es, Ta.All(xs, zs)), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()), own, es, said, sl, {==}, la, rd)

# The entries
# -----------

def len.ones(xs: Rl.News(), +a: Nat) -> {Ta.Len(Rl.Entries(xs, a)) == Rl.Count(Rl.Ones(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Ta.Len(Rl.Entries(rest, Rs.Next(Rl.New.one(x), a))), Rl.Count(Rl.Ones(rest)), len.ones(rest, Rs.Next(Rl.New.one(x), a)))

def len.es(+o: Nat, +es: Ta.Entries(), +xs: Rl.News(), +a: Nat) -> {Nat.add(Nat.add(o, Ta.Len(es)), Rl.Count(Rl.Ones(xs))) == Nat.add(o, Ta.Len(Ta.Es(es, xs, a))) : Nat}:
  %len.ones(xs, a) : {Nat.add(Nat.add(o, Ta.Len(es)), _) == Nat.add(o, Ta.Len(Ta.Es(es, xs, a))) : Nat}
  %Equal.sym(Nat, Ta.Len(Ta.Es(es, xs, a)), Nat.add(Ta.Len(es), Ta.Len(Rl.Entries(xs, a))), Ta.len.app(es, Rl.Entries(xs, a))) : {Nat.add(Nat.add(o, Ta.Len(es)), Ta.Len(Rl.Entries(xs, a))) == Nat.add(o, _) : Nat}
  K.add.assoc(o, Ta.Len(es), Ta.Len(Rl.Entries(xs, a)))

def full.eq(+k: Nat, +j: Nat, +zs: Ta.Noteds(), +e: {k == j : Nat}, h: Ta.Full(k, zs)) -> Ta.Full(j, zs):
  (%e : Ta.Full(_, zs); h)

def le.eq(+k: Nat, +j: Nat, +c: Nat, +e: {k == j : Nat}, h: Gc.Le(k, c)) -> Gc.Le(j, c):
  (%e : Gc.Le(_, c); h)

def sum.eq(+k: Nat, +j: Nat, +d: Nat, +c: Nat, +e: {k == j : Nat}, h: Gc.Le(Nat.add(k, d), c)) -> Gc.Le(Nat.add(j, d), c):
  (%e : Gc.Le(Nat.add(_, d), c); h)

def Lens(+own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +hp: Nat) -> Data:
  Gc.And(Gc.Le(Nat.add(Pa.Up(ps2, 0n), Rl.Count(Rl.Ones(xs))), 8n), Gc.And(Gc.Le(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(es, xs, hp))), 8n), Ta.Full(Nat.add(S.Own.count(own), Ta.Len(Ta.Es(es, xs, hp))), zs)))

# LEMMA
def lens(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Mtk.Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Lens(own, es, xs, zs, ps2, hp):
  ((_, (_, ((((_, (_, +ek)), ((_, (+l8, +fu)), _)), _), _))), _) = h
  +d = Nat.add(Nat.add(S.Own.count(own), Ta.Len(es)), Rl.Count(Rl.Ones(xs)))
  +e = Nat.add(S.Own.count(own), Ta.Len(Ta.Es(es, xs, hp)))
  (sum.eq(Nat.add(S.Own.count(own), Ta.Len(es)), Pa.Up(ps2, 0n), Rl.Count(Rl.Ones(xs)), 8n, ek, l8), (le.eq(d, e, 8n, len.es(S.Own.count(own), es, xs, hp), l8), full.eq(d, e, zs, len.es(S.Own.count(own), es, xs, hp), fu)))
