# collector of a lane: the words outside of the lane stay
# ========================================================
#
# The lemmas of Gather and of Rt.tidy hold for each list ks of cells that stay. So the places ps where the lane has nothing may be such cells too: the run is one,
# and the memory at its end is one. ps are places of one word or more, from the address 4 on, none in the nursery, that end before the old space or start where the memory of
# the lane never comes.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_keep.bend as Kp
import ./gc_room.bend as Rm
import ./gc_sim.bend as Sm
import ./gc_gather.bend as Ga
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as M
import ./lane_scan.bend as Lc
import ./lane_gather.bend as G
import ./lane_gathered.bend as Gd
import ./lane_tidied.bend as Td

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# What stays
# ----------

# ps are places outside of the lane
def Places(+ps: Spots(), +q: R.Places, +hp: Nat, +g: Hp.Eng) -> Data:
  Sp.And(Sh.Cells(ps), Sp.And(Sh.High(ps), Sm.Spots.far(ps, Lm.Start(q), hp, Lm.Old(q), G.Most(g))))

# the words of ps are at the end of a collection what they were in m, also when it found no memory
def Out(+ps: Spots(), +m: Words(), e: Rm.Got) -> Data:
  match e:
    case Rm.Got.goes{_, +n, _, _, _}:
      Hp.Spots.same(ps, m, n)
    case Rm.Got.full{+n, _, _}:
      Hp.Spots.same(ps, m, n)

def out.of(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +f: Nt.Wd, +dn: Bool, +ks: Spots(), +ps: Spots(), +m: Words(), +r: Nat, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, e: Rm.Got, h: Lm.Got.is(y, q, lq, f, dn, Kp.app(ks, ps), Lm.Was{m, r, 0n}, g, xs, a, e)) -> Out(ps, m, e):
  match e h:
    case Rm.Got.goes{_, +n, _, _, _} Tuple{_, Tuple{Tuple{_, Tuple{Tuple{s, _}, _}}, _}}:
      Lc.same.right(ks, ps, m, n, s)
    case Rm.Got.full{+n, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}:
      Lc.same.right(ks, ps, m, n, s)

# One run
# -------

def Res.goes(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.adr{_}, _}:
      True{}
    case _:
      False{}

def out.same(e1: Rm.Got, e2: Rm.Got, +ps: Spots(), +m: Words(), +us: Words(), +res: Nt.Res, +a: {res == R.Res.wide(Rm.Got.res(e1), us) : Nt.Res}, +b: {res == R.Res.wide(Rm.Got.res(e2), us) : Nt.Res}, h: Out(ps, m, e2)) -> Out(ps, m, e1):
  match e1 e2 a b h:
    case Rm.Got.goes{+r1, +m1, +rg1, +g1, _} Rm.Got.goes{+r2, +m2, +rg2, +g2, _} +ea +eb s:
      +x = {R.Res.wide(Rm.Got.res(Rm.Got.goes{r1, m1, rg1, g1, Nil{}}), us) : Nt.Res}
      +z = {R.Res.wide(Rm.Got.res(Rm.Got.goes{r2, m2, rg2, g2, Nil{}}), us) : Nt.Res}
      %Equal.cong(Nt.Res, Words(), t => Lc.Res.mem(t), z, x, Equal.trans(Nt.Res, z, res, x, Equal.sym(Nt.Res, res, z, eb), ea)) : Hp.Spots.same(ps, m, _)
      s
    case Rm.Got.goes{+r1, +m1, +rg1, +g1, +c1} Rm.Got.full{+m2, +rg2, +g2} +ea +eb _:
      +x = {R.Res.wide(Rm.Got.res(Rm.Got.goes{r1, m1, rg1, g1, c1}), us) : Nt.Res}
      +z = {R.Res.wide(Rm.Got.res(Rm.Got.full{m2, rg2, g2}), us) : Nt.Res}
      K.ft(Out(ps, m, Rm.Got.goes{r1, m1, rg1, g1, c1}), Equal.cong(Nt.Res, Bool, t => Res.goes(t), x, z, Equal.trans(Nt.Res, x, res, z, Equal.sym(Nt.Res, res, x, ea), eb)))
    case Rm.Got.full{+m1, +rg1, +g1} Rm.Got.full{+m2, +rg2, +g2} +ea +eb s:
      +x = {R.Res.wide(Rm.Got.res(Rm.Got.full{m1, rg1, g1}), us) : Nt.Res}
      +z = {R.Res.wide(Rm.Got.res(Rm.Got.full{m2, rg2, g2}), us) : Nt.Res}
      %Equal.cong(Nt.Res, Words(), t => Lc.Res.mem(t), z, x, Equal.trans(Nt.Res, z, res, x, Equal.sym(Nt.Res, res, z, eb), ea)) : Hp.Spots.same(ps, m, _)
      s
    case Rm.Got.full{+m1, +rg1, +g1} Rm.Got.goes{+r2, +m2, +rg2, +g2, +c2} +ea +eb _:
      +x = {R.Res.wide(Rm.Got.res(Rm.Got.full{m1, rg1, g1}), us) : Nt.Res}
      +z = {R.Res.wide(Rm.Got.res(Rm.Got.goes{r2, m2, rg2, g2, c2}), us) : Nt.Res}
      K.ft(Out(ps, m, Rm.Got.full{m1, rg1, g1}), Equal.cong(Nt.Res, Bool, t => Res.goes(t), z, x, Equal.trans(Nt.Res, z, res, x, Equal.sym(Nt.Res, res, z, eb), ea)))

# The premises with more cells that stay
# --------------------------------------

def known.more(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +major: Nt.Fun, +us: Words(), +ks: Spots(), +ps: Spots(), +xs: Sp.Tree, +a: Nat, known: G.Known(y, q, lq, fs, major, us, ks, xs, a), +cp: Sh.Cells(ps), +hp: Sh.High(ps)) -> G.Known(y, q, lq, fs, major, us, Kp.app(ks, ps), xs, a):
  (fine, (linked, (asks, (placed, (gaps, (al, (ck, hk))))))) = known
  (fine, (linked, (asks, (placed, (gaps, (al, (Sh.cells.app(ks, ps, ck, cp), M.high.app(ks, ps, hk, hp))))))))

def before.more(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +ps: Spots(), +xs: Sp.Tree, +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  bf: G.Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old), +fp: Sm.Spots.far(ps, Lm.Start(q), hp, Lm.Old(q), G.Most(g))) -> G.Before(k, y, q, lq, fl, dn, Kp.app(ks, ps), xs, r, m, v, b, c, hp, full, end, g, new, old):
  (held, (fits, (ee, (rt, (vf, (hx, (wf, (wh, fk)))))))) = bf
  (held, (fits, (ee, (rt, (vf, (Sh.widen(xs, m, new, old, ks, Kp.app(ks, ps), Sh.sub.left(ks, ks, ps, Sh.sub.refl(ks)), Sp.At.list{r}, hx), (wf, (wh, Lc.far.app(ks, ps, Lm.Start(q), hp, Lm.Old(q), G.Most(g), fk, fp)))))))))

# Rt.gather
# ---------

def Gathered(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +v: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res}, Sp.And(Lm.Got.is(y, q, lq, fl, dn, ks, Lm.Was{m, r, 0n}, g, xs, a, e), Out(ps, m, e))))

def gathered.join(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +v: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng,
  one: G.Gathered(k, y, q, lq, fl, dn, ks, fs, us, xs, a, r, v, m, rg, g), two: G.Gathered(k, y, q, lq, fl, dn, Kp.app(ks, ps), fs, us, xs, a, r, v, m, rg, g)) -> Gathered(k, y, q, lq, fl, dn, ks, ps, fs, us, xs, a, r, v, m, rg, g):
  (+e1, (+run1, got1)) = one
  (+e2, (+run2, got2)) = two
  (e1, (run1, (got1, out.same(e1, e2, ps, m, us, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, v), Lm.St(m, rg, g, us), fs), run1, run2, out.of(y, q, lq, fl, dn, ks, ps, m, r, g, xs, a, e2, got2)))))

# LEMMA: Gather leaves each word outside of the lane as it is
def gather.outside(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Words(), +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G.Before(k, y, q, lq, fl, dn, ks, xs, r, m, v, b, c, hp, full, end, g, new, old), +places: Places(ps, q, hp, g)) ->
  Gathered(3n+k, y, q, lq, fl, dn, ks, ps, fs, us, xs, a, r, v, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (cp, (hi, fp)) = places
  +k2 = Kp.app(ks, ps)
  gathered.join(3n+k, y, q, lq, fl, dn, ks, ps, fs, us, xs, a, r, v, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g,
    Gd.gather.lane(k, y, q, lq, fl, dn, ks, fs, us, xs, a, known, r, m, v, b, c, hp, full, end, next, g, new, old, sp, so, before),
    Gd.gather.lane(k, y, q, lq, fl, dn, k2, fs, us, xs, a, known.more(y, q, lq, fs, M.Major.fun(y), us, ks, ps, xs, a, known, cp, hi), r, m, v, b, c, hp, full, end, next, g, new, old, sp, so,
      before.more(k, y, q, lq, fl, dn, ks, ps, xs, r, m, v, b, c, hp, full, end, g, new, old, before, fp)))

# Rt.tidy
# -------

def Tidied(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: List<&2, A.Blk>, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res},
    Sp.And(Lm.Got.is(y, q, lq, f, False{}, ks, Lm.Was{m, r, 0n}, g, ys, a, e), Sp.And(Ke.Flat.kept(f, Hp.Eng.max(g), ds, xs, ys), Out(ps, m, e)))))))

def tidied.join(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ds: List<&2, A.Blk>, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +u: Nat, +m: Words(), +rg: Sp.Regs, +g: Hp.Eng,
  one: Td.Tidied(k, y, q, lq, ds, ks, fs, us, xs, a, r, u, m, rg, g), two: Td.Tidied(k, y, q, lq, ds, Kp.app(ks, ps), fs, us, xs, a, r, u, m, rg, g)) -> Tidied(k, y, q, lq, ds, ks, ps, fs, us, xs, a, r, u, m, rg, g):
  (+e1, (+f1, (+y1, (+run1, (got1, kept))))) = one
  (+e2, (+f2, (+y2, (+run2, (got2, _))))) = two
  (e1, (f1, (y1, (run1, (got1, (kept, out.same(e1, e2, ps, m, us, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, Sp.Tree.count(xs), a, u), Lm.St(m, rg, g, us), fs), run1, run2, out.of(y, q, lq, f2, False{}, ks, ps, m, r, g, y2, a, e2, got2))))))))

# LEMMA: Rt.tidy leaves each word outside of the lane as it is
def tidy.outside(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +ps: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +known: G.Known(y, q, lq, fs, M.Major.fun(y), us, ks, xs, a), +r: Nat, +m: Words(), +u: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(),
  +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +so: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G.Before(k, y, q, lq, fl, False{}, ks, xs, r, m, u, b, c, hp, full, end, g, new, old), +much: Ti.Much(g, k), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +places: Places(ps, q, hp, g)) ->
  Tidied(4n+k, y, q, lq, ds, ks, ps, fs, us, xs, a, r, u, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g):
  (cp, (hi, fp)) = places
  +k2 = Kp.app(ks, ps)
  tidied.join(4n+k, y, q, lq, ds, ks, ps, fs, us, xs, a, r, u, m, G.Gather.regs(q, b, c, hp, Nat.add(Sp.Tree.count(xs), r), full, end, next), g,
    Td.tidy.lane(k, y, q, lq, fl, ds, ks, fs, us, xs, a, known, r, m, u, b, c, hp, full, end, next, g, new, old, sp, so, before, much, flat, valid),
    Td.tidy.lane(k, y, q, lq, fl, ds, k2, fs, us, xs, a, known.more(y, q, lq, fs, M.Major.fun(y), us, ks, ps, xs, a, known, cp, hi), r, m, u, b, c, hp, full, end, next, g, new, old, sp, so,
      before.more(k, y, q, lq, fl, False{}, ks, ps, xs, r, m, u, b, c, hp, full, end, g, new, old, before, fp), much, flat, valid))
