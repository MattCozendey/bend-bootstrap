# The pass and the state before Show
# ==================================
#
# What Called of ./lanes_lane_call.bend says of the lane, in the words of the lemmas behind it.
#
#   prog    LEMMA: the names of the program
#   site    LEMMA: Site of ./lanes_more_calls.bend
#   nums    LEMMA: Site, Calls and Late, with the count of the task

import Base
import Base
import ./lanes_shows_asked.bend as Ak
import ./lanes_due_places.bend as Dpl
import ../../../../Compiler/Select/proofs/find.bend as Fi
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_flag_quiet.bend as Fq
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_more_calls.bend as Mcs
import ./lanes_more_known.bend as Mkn
import ./lanes_more_late.bend as Mla
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_stand.bend as Msd
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/num.bend as Nu
import ./lanes_placed.bend as Pla
import ./lanes_program.bend as Pr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ./lanes_steps.bend as T
import ./lanes_shows_tail.bend as Tax
import ../../tuning.bend as Tn
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_behind_next.bend as Bn

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Named(+bp: S.Blocks(), +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts()) -> Data:
  Gc.And(Gc.And(Fi.Named(st, ps), {ms == Pr.Marks(y, st, ps) : Lw.Marks()}), Gc.And(Gc.And({y == Tn.layout() : Rt.Layout}, {bp == Fq.Whole(st, ps) : S.Blocks()}), Gc.And(Pla.Frames(top), {two == Nat.double(top) : Nat})))

def prog.of(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ssp.Fix, +us: Bs(), +ey: {y == Tn.layout() : Rt.Layout}, fi: Ssp.Fix.fine(q), +h: Pr.Loaded(q, bp, n, y, top, two, ms, us)) -> Hp.Ex(Fq.Bs(), st => Hp.Ex(Fq.Pts(), ps => Named(bp, y, top, two, ms, st, ps))):
  match q fi h:
    case Ssp.Fix{+x, +lim, +max, +st, +ps} Tuple{_, Tuple{+na, _}} Tuple{Tuple{_, +eb}, Tuple{Tuple{+em, _}, Tuple{Tuple{+ed, +ti}, +ev}}}:
      (st, (ps, ((na, em), ((ey, eb), (Pla.frames(Ssp.Fix{x, lim, max, st, ps}, bp, n, y, top, two, ms, us, h), ed)))))

# LEMMA
def prog(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ssp.Fix, +s: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +us: Bs(), h: N.Loaded(N.Turn{N.Prog{bp, n, y, top, two, ms}, q, s, r, e0, wd}, us)) -> Hp.Ex(Fq.Bs(), st => Hp.Ex(Fq.Pts(), ps => Named(bp, y, top, two, ms, st, ps))):
  (_, (+lo, (_, (_, (+ey, +fi))))) = h
  prog.of(bp, n, y, top, two, ms, q, us, ey, fi, lo)

def wide(+c: Nat, +k: Nat, e: {c == k : Nat}, h: Gc.Le(c, 24n)) -> Gc.Le(k, 24n):
  %e : Gc.Le(_, 24n)
  h

# LEMMA
def site(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +bp: S.Blocks(), +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +kw: Nt.Wd, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +pg: Named(bp, y, top, two, ms, st, ps), sd: Bn.Stood(y, n, ms, S.Cells{m0, shown, notes, ss}, us, l, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), q),
  at: Nc.At.start(N.Prog{bp, n, y, top, two, ms}, l, own, e, es, nt, S.Cells{m0, shown, notes, ss}, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), m, shown, kw, S.Cpu{pc, fp, alt, sp, acc}, u, Mcs.Saved(two, v, ws, i, t, p, gg)), +kn: Mkn.Knowns(nt, Fq.Whole(st, ps)), +he: Tw.Is(vs, G.Ent(), Gr.U(c)), +lc: Gc.Le(c, 24n), +ag: Gc.Alt(Tw.Is(vs, G.Again(), 1), Tw.Is(vs, G.Again(), 0))) ->
  Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  ((+na, +em), ((+ey, _), _)) = pg
  ((+cf, (+re, _)), ((_, (+of, +od)), +qs)) = sd
  ((_, (_, +sn)), (+ca, (_, (_, +tw)))) = at
  ((of, qs), ((((na, em), (ey, (cf, (od, re)))), Msd.parts(n, ms, top, l, e, kw, S.Cpu{pc, fp, alt, sp, acc}, u, m, shown, notes, ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), ca)), ((sn, kn),
    (Mcs.words(own, e, kw, es, nt, Mcs.Saved(two, v, ws, i, t, p, gg), two, m, shown, notes, ss, Msd.Space(start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds), tw), ((he, lc), ag)))))

# With the count
# --------------

def Nums(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>) -> Data:
  Gc.And(Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, N.Task.count(own, es, nt), y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), Gc.And(Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, N.Task.count(own, es, nt), y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), Mla.Late(ws, N.Task.count(own, es, nt), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready()))))

def nums.end(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +h: Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +ca: Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), la: Gc.And({c == N.Task.count(own, es, nt) : Nat}, Gc.And(Mla.Late(ws, N.Task.count(own, es, nt), T.D(vs, G.Fc()), T.D(vs, G.Ripe()), T.D(vs, G.Ready())), {T.D(vs, G.Fc()) == T.D(vs, G.Ripe()) : U32}))) ->
  Nums(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  (+ec, (+lt, _)) = la
  ((%ec : Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, _, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt); h), ((%ec : Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, _, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt); ca), lt))

def nums.of(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +h: Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt), +ca: Mcs.Calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, st, ps, m0, shown, notes, ss, m, q, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt)) -> Nums(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  ((_, (+sm, _)), (_, (_, ((_, (+l20, (+l24, _))), ((+he, +lc), +al))))) = h
  ((_, +rs), ((_, (+pv, +lg)), _)) = ca
  nums.end(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, h, ca, Mcs.last.at(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, ak, r, rs, Dpl.small.fits(q, sm), lg, pv, l20, l24, he, lc, al, Mcs.saved(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, r)))

# LEMMA
def nums(+l: Nat, +two: Nat, +b: Nat, +vs: Vs(), +v: Bs(), +bs: Bs(), +ws: Vs(), +cs: Bs(), +us: Bs(), +i: Nat, +t: U32, +p: La.Two, +gg: Tax.Gave, +c: Nat, +y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +st: Fq.Bs(), +ps: Fq.Pts(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m: H.Mem(), +u: Bs(), +q: Nat, +top: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +own: Maybe<&2, S.Own>, +e: Ssp.Call, +es: List<&2, S.Entry>, +nt: List<&2, S.Noted>, +f30: {Nu.fits(Nm.n30(), Ko.Size(two)) == True{} : Bool}, +ak: Ak.Asks(Gr.U(l), vs, bs), +r: Mcs.Pass(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg), +h: Mcs.Site(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt)) -> Nums(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt):
  nums.of(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, ak, r, h, Mcs.calls(l, two, b, vs, v, bs, ws, cs, us, i, t, p, gg, c, y, n, ms, st, ps, m0, shown, notes, ss, m, u, q, top, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, own, e, es, nt, f30, ak, r, h))
