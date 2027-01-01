# lane_gathered.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_gathered.bend as Me0
import ./told_lane_gather.bend as G0
import ./told_lane_majored.bend as J0
import ../lane_gather.bend as G
import ../gc_heap.bend as Hp
import ../lane_majored.bend as J
import ../../../../Shared/proofs/kit.bend as K
import ../lane_room.bend as Lm
import ../lane_major.bend as M
import ../gc_major.bend as Mj
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../lane_sweep.bend as Sw
import ../lane_whole.bend as W
import ../gc_marks.bend as Mk

def major.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was)), +m: Me0.Words(), +top: Nat, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Me0.Spots(),
  +at: G0.Major.at(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, xs, a, r, m, top, full, g0, b, g, end, cs)) ->
  G0.Majored(2n+k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Sp.Regs{start, lim, Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g):
  (+fine, (+linked, (+asks, (+placed, (+gaps, (+al, +cells)))))) = known
  ((+pg, (+ok, (+enough, (+pf, (_, +bd))))), (+gr, (+te, (((+ages, (+sz, +si)), (+see, (+wf, (+st, (+fr, +rn))))), (+lt, +room))))) = at
  +fo = K.le.trans(4n, 1n+Rt.Layout.start(y), o, K.le.trans(4n, Rt.Layout.start(y), 1n+Rt.Layout.start(y), Mj.fine.start(y, fine), K.le.succ(Rt.Layout.start(y), Rt.Layout.start(y), K.le.refl(Rt.Layout.start(y)))), so)
  J0.major.young(k, y, start, lim, o, lq, fl, dn, ks, was, Rt.Runtime.funs.of(y), fs, xs, a, (fine, ((Sw.funs.self(y), linked), asks)), m, cs, us, g, r, b, Nt.Wd.adr{c}, top, full, end, next,
    (placed, (gaps, (al, (pf, (pg, (ok, (enough, (J.pages.up(y, g0, g, sp, gr), ((fo, so), (ages, (fr, ((te, rn), ((Me0.sized.of(lq, cs, Lm.Was.count(was), Sp.Tree.count(xs), b, top, sz, si, wi), (bd, (lt, room))), ((Me0.grown.most(ks, o, g0, g, gr, out), cells), (Lm.since.from(o, 0n, ks, was, xs, m, r, st, K.le.of_zero(r)), (wf, see)))))))))))))))))

def majors(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was))) ->
  G0.Majors(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0):
  +m => +top => +b => +g => +end => +cs => +at => major.at(k, y, start, lim, o, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0, known, sp, so, out, wi, m, top, b, g, end, cs, at)

def outside.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  bf: G0.Before(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> W.Outside(ks, o, G.Most(g)):
  (_, (_, (_, (_, (_, (_, (_, (_, fk)))))))) = bf
  Me0.outside.of(ks, start, hp, o, G.Most(g), fk)

def within.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  bf: G0.Before(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))):
  (_, (_, (_, ((_, wi), _)))) = bf
  wi

def gather.lane(+k: Nat, +y: Rt.Layout, q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  G0.Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  match q known so before:
    case R.Places{+start, +lim, +o} +kn +so0 +bf:
      G0.gather.lane(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, fs, M.Major.fun(y), us, xs, a)(kn, r, m, v, b, c, hp, full, end, next, g, new, old, bf,
        majors(k, y, start, lim, o, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g, kn, sp, so0, outside.at(k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf), within.at(k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf)))
