# The task of the lane after Show, from LEMMA turn of ./lanes_shows_turn.bend
# ==========================================================================
#
# Hyp: what the pass, the start of the call and the entries of ./lanes_more_ran.bend say. task: Nc.Task.now of the new cells.

import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_ends.bend as Ed
import ./lanes_enter_state.bend as Ens
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_ghost.bend as Ghs
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/lets.bend as Lt
import ./lanes_words.bend as Lw
import ./lanes_more_behind.bend as Mbh
import ./lanes_more_class.bend as Mcl
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_due.bend as Mdu
import ./lanes_more_entries.bend as Men
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_end.bend as Mnd
import ./lanes_more_passed.bend as Mpa
import ./lanes_more_stand.bend as Msd
import ./lanes_more_seen.bend as Mse
import ./lanes_more_shown.bend as Msh
import ./lanes_shows_memory.bend as My
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_more_news.bend as Ne
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_placed.bend as Pla
import ./lanes_records_links.bend as Rl
import ./lanes_records.bend as Rs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_sees.bend as Se
import ../../Machine/proofs/group.bend as Sl
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Runs(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, N.Task.count(own, es, Ta.All(xs, zs)), y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, Ta.All(xs, zs))),
    Gc.And(Gc.And(Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, N.Task.count(own, es, Ta.All(xs, zs)), y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, Ta.All(xs, zs)), Mla.Late(ws, N.Task.count(own, es, Ta.All(xs, zs)), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()))),
      Gc.And(Gc.And(Men.Is(Msd.Z(y, n, st, ps, m0, shown, notes, ss, m, v, Mcs.Saved(two, v, ws, i, t, p, gg), q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), Mcs.K0(own, es), Ta.All(xs, zs), T.D(vs, G.Ripe()), N.Task.count(own, es, Ta.All(xs, zs)), xs, zs, ps2, qs), Msh.Shown(My.Es(ps2, xs, qs), two, vs, v, hp, Ne.Ba(bb), Gr.U(N.Task.count(own, es, Ta.All(xs, zs))))),
        Gc.And(Mpa.Order(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets, p, gg, t, i), Mpa.Tops(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), sets)))))

def Start(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Nc.At.start(N.Prog{bp, n, y, top, two, ms}, l, own, e, es, Ta.All(xs, zs), S.Cells{m0, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), m, shown, kw, S.Cpu{pc, fp, alt, sp, acc}, u, Mcs.Saved(two, v, ws, i, t, p, gg)),
    Gc.And(Gc.And(S.Link.is(Mcs.Saved(two, v, ws, i, t, p, gg), two, G.At.epoch(), ep), Gc.And(S.Link.is(Mcs.Saved(two, v, ws, i, t, p, gg), two, 17, S.Doing(l, own)), Gc.And(N.Own.place(own, Mcs.Saved(two, v, ws, i, t, p, gg), two), N.Ready.of(Mcs.Saved(two, v, ws, i, t, p, gg), two, own, es, said)))),
      Gc.And(S.Records.at(es, S.Cells{m, shown, notes, ss}), N.Stay(Se.Open(S.Cells{m0, shown, notes, ss}), m, m0))))

def Global(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(Pla.Frames(top), {two == Nat.double(top) : Nat}), Gc.And(Gc.And(Gc.Le(Gc.Tree.count(Ssp.Call.trees(e)), top), Ssp.T(Ssp.Call.is_good(e))), Gc.And(H.Flat.none(m), Gc.And({Ak.Room(two, vs, v) == True{} : Bool}, Mcl.Some(two, vs, v)))))

def Lane(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), {Mdu.M(vs) == Gr.U(l) : U32}), Gc.And(Mnd.Moded(l, two, vs, Mcs.Saved(two, v, ws, i, t, p, gg)), Gc.And(S.View.of(bs2, l, two, So.Out(two, Mpa.Ws(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), ws, sets), Mpa.Mem(My.Es(ps2, xs, qs), two, vs, v, hp, bb, N.Task.count(own, es, Ta.All(xs, zs)), gg, i))), Gc.And(Mse.End(l, u, v, en), Wa.Fits16(q)))))

def Hyp(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs()) -> Data:
  Gc.And(Runs(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), Gc.And(Start(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), Gc.And(Global(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2), Lane(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2))))

# The sizes
# ---------

def Sizes(+two: Nat, +v: Bs(), +la: Bs(), +w: Bs(), +u: Bs(), +ws: Vs(), +q: Nat) -> Data:
  Gc.And(Gc.And(So.Sized(two, v), So.Sized(two, la)), Gc.And(Gc.And(So.Sized(two, w), So.Sized(two, u)), Gc.And(Lt.Room(ws), Gc.And(Wa.Pages(v, q), Gc.And(Wa.Pages(w, q), Wa.Pages(u, q))))))

def pages.from(+u: Bs(), +w: Bs(), +q: Nat, +e: Sc.Buffer.same(u, w, 1), +h: Wa.Pages(w, q)) -> Wa.Pages(u, q):
  Mcs.pages(w, u, q, Ghs.size.same(u, w, 1, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, 1), Mm.Buffers.at(w, 1), e)), h)

def sizes.w(+l: Nat, +two: Nat, +v: Bs(), +la: Bs(), +u: Bs(), +ws: Vs(), +us: Bs(), +q: Nat, +sv: So.Sized(two, v), +sl: So.Sized(two, la), +rw: Lt.Room(ws), +pv: Wa.Pages(v, q), +pu: Wa.Pages(us, q), +vw: S.View.of(us, l, two, So.Out(two, ws, la)), +in: N.Calls.in(u, two), +se: Sc.Buffer.same(u, So.Out(two, ws, la), 1)) -> Sizes(two, v, la, So.Out(two, ws, la), u, ws, q):
  +w = So.Out(two, ws, la)
  +pw = {K.p2.fst(Wa.Pages(w, q), Sc.Buffer.same(us, w, 1), Ens.pages.move(us, l, two, w, q, pu, vw)) : Wa.Pages(w, q)}
  +f = {Wa.fst({Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Ko.Size(two))} : Mu()}, sv) : {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}}
  ((sv, sl), ((Mbh.sized(So.Puts(two, ws, la), two, la, So.there(two, ws, la, sl), sl), (f, Wa.snd(N.Scan.none(u, two), {W.Size(u, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, in))), (rw, (pv, (pw, pages.from(u, w, q, se, pw))))))

def sizes(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +xs: Rl.News(), +zs: List<&2, S.Noted>, +ps2: Rs.Ones(), +qs: Rs.Ones(), +sets: Lt.Sets(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +kw: Nt.Wd, +ep: U32, +said: List<&2, Nat>, +bs2: Bs(), h: Hyp(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, bp, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, xs, zs, ps2, qs, sets, pc, fp, alt, sp, acc, kw, ep, said, bs2)) -> Sizes(two, v, Ed.Last(p, gg, t, i, v), Mcs.Saved(two, v, ws, i, t, p, gg), u, ws, q):
  ((((((_, (+sv, _)), _), (_, (_, (((+rw, +sl), _), +vw)))), ((_, (_, +pu)), _)), (((_, ((_, (+pv, _)), _)), _), _)), ((((+in, (_, ((+se, _), _))), _), _), _)) = h
  sizes.w(l, two, v, Ed.Last(p, gg, t, i, v), u, ws, us, q, sv, sl, rw, pv, pu, vw, in, se)
