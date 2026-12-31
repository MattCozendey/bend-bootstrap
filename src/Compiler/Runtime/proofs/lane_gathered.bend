# collector of a lane: Gather.code with the repaired Rt.major
# ===========================================================
#
# lane_gather.bend takes what Rt.major does as a premise; lane_majored.bend has it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_ensure.bend as En
import ./gc_major.bend as Mj
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_sim.bend as Sm
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_whole.bend as W
import ./lane_majored.bend as J
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# the shown cells are where the lane never writes
def outside.of(ks: Spots(), +lo: Nat, +hi: Nat, +o: Nat, +most: Nat, h: Sm.Spots.far(ks, lo, hi, o, most)) -> W.Outside(ks, o, most):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, Tuple{e, t}}:
      (e, outside.of(rest, lo, hi, o, most, t))

def sized.of(lq: Sp.Lim, +cs: Spots(), +z: Nat, +n: Nat, +b: Nat, +t: Nat, +h: Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, b)), t), +si: Sp.Le(Mk.Size(cs), z), wi: Lm.Within(lq, z)) -> J.Sized(lq, Yo.Young(cs), n, b, t):
  match lq wi:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +m} w:
      (h, Lm.within.le(Sp.Lim.most{l, m}, Mk.Size(Yo.Young(cs)), z, w, K.le.trans(Mk.Size(Yo.Young(cs)), Mk.Size(cs), z, G.size.young(cs), si)))

def grown.most(+ks: Spots(), +o: Nat, +g: Hp.Eng, +h: Hp.Eng, gr: En.Grown(g, h), out: W.Outside(ks, o, G.Most(g))) -> W.Outside(ks, o, G.Most(h)):
  (e, _) = gr
  %Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), e) : W.Outside(ks, o, Nat.mul(_, Nt.Page.words()))
  out

# Rt.major, as Gather.code calls it
def major.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was)), +m: Words(), +top: Nat, +b: Nat, +g: Hp.Eng, +end: Nat, +cs: Spots(),
  +at: G.Major.at(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, xs, a, r, m, top, full, g0, b, g, end, cs)) ->
  G.Majored(2n+k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, m, Sp.Regs{start, lim, Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g):
  (+fine, (+linked, (+asks, (+placed, (+gaps, (+al, +cells)))))) = known
  ((+pg, (+ok, (+enough, (+pf, (_, +bd))))), (+gr, (+te, (((+ages, (+sz, +si)), (+see, (+wf, (+st, (+fr, +rn))))), (+lt, +room))))) = at
  +fo = K.le.trans(4n, 1n+Rt.Layout.start(y), o, K.le.trans(4n, Rt.Layout.start(y), 1n+Rt.Layout.start(y), Mj.fine.start(y, fine), K.le.succ(Rt.Layout.start(y), Rt.Layout.start(y), K.le.refl(Rt.Layout.start(y)))), so)
  J.major.young(k, y, start, lim, o, lq, fl, dn, ks, was, Rt.Runtime.funs.of(y), fs, xs, a, (fine, ((Sw.funs.self(y), linked), asks)), m, cs, us, g, r, b, Nt.Wd.adr{c}, top, full, end, next,
    (placed, (gaps, (al, (pf, (pg, (ok, (enough, (J.pages.up(y, g0, g, sp, gr), ((fo, so), (ages, (fr, ((te, rn), ((sized.of(lq, cs, Lm.Was.count(was), Sp.Tree.count(xs), b, top, sz, si, wi), (bd, (lt, room))), ((grown.most(ks, o, g0, g, gr, out), cells), (Lm.since.from(o, 0n, ks, was, xs, m, r, st, K.le.of_zero(r)), (wf, see)))))))))))))))))

def majors(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +c: Nat, +full: Nat, +next: Nt.Wd, +g0: Hp.Eng,
  +known: G.Known(y, R.Places{start, lim, o}, lq, fs, M.Major.fun(y), us, ks, xs, a), +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g0)), +so: Sp.Le(1n+Rt.Layout.start(y), o), +out: W.Outside(ks, o, G.Most(g0)), +wi: Lm.Within(lq, Lm.Was.count(was))) ->
  G.Majors(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0):
  +m => +top => +b => +g => +end => +cs => +at => major.at(k, y, start, lim, o, lq, fl, dn, ks, was, fs, us, xs, a, r, c, full, next, g0, known, sp, so, out, wi, m, top, b, g, end, cs, at)

def outside.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +xs: Sp.Tree, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  bf: G.Before(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> W.Outside(ks, o, G.Most(g)):
  (_, (_, (_, (_, (_, (_, (_, (_, fk)))))))) = bf
  outside.of(ks, start, hp, o, G.Most(g), fk)

def within.at(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +xs: Sp.Tree, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  bf: G.Before(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) -> Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))):
  (_, (_, (_, ((_, wi), _)))) = bf
  wi

# LEMMA GATHER: outside of a stop, in a program with the repaired Room and Major
def gather.lane(+k: Nat, +y: Rt.Layout, q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G.Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old)) ->
  G.Gathered(3n+k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  match q known so before:
    case R.Places{+start, +lim, +o} +kn +so0 +bf:
      G.gather.lane(k, y, R.Places{start, lim, o}, lq, fl, dn, ks, fs, M.Major.fun(y), us, xs, a)(kn, r, m, v, b, c, hp, full, end, next, g, new, old, bf,
        majors(k, y, start, lim, o, lq, fl, dn, ks, Lm.Was{m, r, Nat.add(Mk.Size(new), Mk.Size(old))}, fs, us, xs, a, r, c, full, next, g, kn, sp, so0, outside.at(k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf), within.at(k, y, start, lim, o, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old, bf)))
