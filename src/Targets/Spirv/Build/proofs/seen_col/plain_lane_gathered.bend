# lane_gathered.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_gathered.bend as Me0
import ./plain_lane_gather.bend as G0
import ./plain_lane_majored.bend as J0
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_majored.bend as J
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as M
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk

def major.at(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was)), +m: Me0.Words(), +top: Nat, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Me0.Spots(),
  +at: G.Major.at(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, xs, a, r, m, top, full, g0, b, g, end, cs), +fo9: Sp.Le(Gv9.Lo(own9), o), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, o)) ->
  G0.Majored(own9, 2n+k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Sp.Regs{start, lim, Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g):
  (+fine, (+linked, (+asks, (+placed, (+gaps, (+al, +cells)))))) = known
  ((+pg, (+ok, (+enough, (+pf, (_, +bd))))), (+gr, (+te, (((+ages, (+sz, +si)), (+see, (+wf, (+st, (+fr, +rn))))), (+lt, +room))))) = at
  +fo = fo9
  J0.major.young(own9, k, y, start, lim, o, lq, fl, dn, ks, was, Rt.Runtime.funs.of(y), fs, xs, a, (fine, ((Sw.funs.self(y), linked), asks)), m, cs, us, g, r, b, Nt.Wd.adr{c}, top, full, end, next,
    (placed, (gaps, (al, (pf, (pg, (ok, (enough, (J.pages.up(y, g0, g, sp, gr), ((fo, so), (ages, (fr, ((te, rn), ((Me0.sized.of(lq, cs, Lm.Was.count(was), Sp.Tree.count(xs), b, top, sz, si, wi), (bd, (lt, room))), ((Me0.grown.most(ks, o, g0, g, gr, out), cells), (Lm.since.from(o, 0n, ks, was, xs, m, r, st, K.le.of_zero(r)), (wf, see)))))))))))))))), lr9, sk9)

def majors(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was)), +fo9: Sp.Le(Gv9.Lo(own9), o), +lr9: Sp.Le(o, r), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, o)) ->
  G0.Majors(own9, k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0):
  +m => +top => +b => +g => +end => +cs => +at => major.at(own9, k, y, start, lim, o, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0, known, sp, so, out, wi, m, top, b, g, end, cs, at, fo9, lr9, sk9)

def outside.at(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  bf: G0.Before(own9, k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> W.Outside(ks, o, G.Most(g)):
  (_, (_, (_, (_, (_, (_, (_, (_, fk)))))))) = bf
  Me0.outside.of(ks, start, hp, o, G.Most(g), fk)

def within.at(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +xs: Sp.Tree, +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  bf: G0.Before(own9, k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))):
  (_, (_, (_, ((_, wi), _)))) = bf
  wi

def gather.lane(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Me0.Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(own9, k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, hp, Lm.Old(q))) ->
  G0.Gathered(own9, 3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  match q known so before:
    case R.Places{+start, +lim, +o} +kn +so0 +bf:
      (_, ((+lo9, (+fn9, (+ag9, +ho9))), _)) = bf
      +fo9 = K.le.trans(Gv9.Lo(own9), start, o, lo9, K.le.trans(start, hp, o, Wr.fit.le(new, start, hp, fn9), ho9))
      +ab9 = Wr.aged.from(old, o, r, b, ag9)
      G0.gather.lane(own9, k, y, R.Places{start, lim, o}, lq, fl, dn, ks, fs, M.Major.fun(y), us, xs, a)(kn, r, m, v, b, c, hp, full, end, next, g, new, old, bf, sk9,
        majors(own9, k, y, start, lim, o, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g, kn, sp, so0, outside.at(own9, k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf), within.at(own9, k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf), fo9, K.le.trans(o, b, r, L.fst(Sp.Le(o, b), Sp.Le(b, r), ab9), L.snd(Sp.Le(o, b), Sp.Le(b, r), ab9)), Gv9.kin.less(Gv9.Low.shut(own9), ks, 0n, hp, o, 0n, 0n, o, K.le.refl(0n), K.le.of_zero(hp), K.le.refl(o), sk9)))
