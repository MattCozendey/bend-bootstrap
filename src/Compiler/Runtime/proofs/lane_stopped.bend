# collector of a lane: Rt.collect in a stop
# =========================================
#
# In a stop the first lane collects what all lanes had, and goes on alone, or with new lanes. The state is the one that Halt of Targets/Spirv/Machine/group.bend leaves: Reg.old and
# Reg.from are o, Reg.slide is z, Reg.to and Reg.full are 0, and Reg.gaps is gp. What lies before o, behind a checkpoint, is among the cells ks, which stay. At the end the old space
# starts at z. Where the nursery is then, Owner.start says, so nothing is said of it here.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sel
import ./gc_slide.bend as Sl
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./lane_major.bend as Mr
import ./gc_mem.bend as M
import ./gc_write.bend as Wr
import ./gc_marks.bend as Mk
import ./gc_sim.bend as Sm
import ./gc_fits.bend as Ft
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_back.bend as Bk
import ./gc_steps.bend as St
import ./gc_locals.bend as Lo
import ./gc_code.bend as Co
import ./gc_funs.bend as Fu
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_tidy.bend as Ti
import ./gc_kept.bend as Ke
import ./gc_olds.bend as Ol
import ./gc_collect.bend as Cl
import ./gc_core.bend as Cr
import ./arr_spec.bend as A
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_major.bend as Ma
import ./lane_whole.bend as W
import ./lane_gather.bend as G
import ./lane_sweep.bend as Sw
import ./lane_tidied.bend as Td
import ./lane_reserve.bend as Rv
import ./lane_hold.bend as H
import ./lane_code.bend as Lc
import ./lane_collect.bend as C
import ./lane_rooted.bend as Ro
import ./lane_back.bend as Ba
import ./gc_young.bend as Yo
import ./lane_majored.bend as J
import ./lane_halted.bend as Hd
import ./lane_gathered.bend as Gd
import ./lane_collected.bend as Cd
import ./lane_tidy.bend as Lt
import ./gc_does.bend as D

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def May() -> Data:
  Maybe<&2, Nt.Wd>

# The premises
# ------------

# what does not change
def Place(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat) -> Data:
  Sp.And(Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{gp}} : May()}, Sp.And({Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : May()}, {Nt.Wds.get(us, 12n) == Some{Nt.Wd.adr{z}} : May()}))),
    Sp.And(Sp.And(Sp.Le(4n, w), Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), o), Sp.And(Sp.Le(o, start), Sp.And(Sp.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Sp.Le(o, z))))),
      Sp.And(Sp.And(Sh.Cells(ks), Sh.High(ks)), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), W.Outside(ks, o, most)))))

# The nursery ends at hp and the old space at top: when new cells go to a room at the end of the old space, the nursery is empty and the old space ends where the room does. The old
# cells are not in the nursery, and there is room for them and the gaps
def Fits(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +old: Spots(), +hp: Nat, +top: Nat) -> Data:
  Sp.And(Sp.Alt(Sp.And({l == lim : Nat}, Sp.And({hp0 == hp : Nat}, {top0 == top : Nat})), Sp.And({Nat.is_eq(l, lim) == False{} : Bool}, Sp.And({start == hp : Nat}, {hp0 == top : Nat}))),
    Sp.And(Sp.And(Sp.Spots.fit(new, start, hp), Sp.And(Sp.Spots.fit(old, o, top), Hp.Spots.apart(old, start, Nat.sub(hp, start)))),
      Sp.And(Sp.And(Sp.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), Sp.And(Sp.Le(hp, top), Sp.And(Sp.Le(z, top), Sp.Le(top, end)))), Sp.Le(Nat.add(gp, Mk.Size(old)), Nat.sub(top, o)))))

# no sweep of the arrays is due
def Small(+m: Words()) -> Data:
  Ti.Small(Nt.Mem.get(m, Nt.Flat.at()), Lt.Pages())

def Halted(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat) -> Data:
  Sp.And(C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a), Sp.And(Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), Sp.And(Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top),
    Sp.And(C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs), Sp.And(Sp.And(C.Arrays(m, g, xs, zs, ds), Small(m)), Ti.Much(g, k))))))

# The parts
# ---------

def placed.after(+us: Words(), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +h: R.Placed(us, R.Places{start, lim, o})) -> R.Placed(Hd.After(us, z), R.Places{start, lim, z}):
  Mr.placed.old(Mr.With.gaps(us), start, lim, o, z, Mr.placed.gaps(us, R.Places{start, lim, o}, h))

def given.of(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Cd.Given(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), ((four, (+base, (+os, (_, +oz)))), (cells, (ak, out)))), (_, (state, ((arrays, _), much))))) = halted
  (asks, (((placed, (placed.after(us, start, lim, o, z, placed), e11)), (Unit{}, ((four, (K.le.trans(Nat.add(Rl.Watch.back(), w), o, start, base, os), (base, K.le.trans(Nat.add(Rl.Watch.back(), w), o, z, base, oz)))),
    (cells, (ak, (0n, W.outside.far(ks, o, G.Most(g), start, 0n, o, G.Most(g), out, os, K.le.refl(o), K.le.of_zero(G.Most(g)), K.le.refl(G.Most(g))))))))), (state, (arrays, much))))

def pre.of(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Rv.Pre.is(y, R.Places{start, lim, o}, Hd.None(), new, old, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, 0n, end, Rs.Pre{hp, top}):
  (_, (_, ((_, ((fn, (+fo, _)), ((ho, (_, (_, te))), _))), _))) = halted
  (fn, (ho, (({==}, ({==}, Yo.fit.aged(old, o, top, fo))), (te, Unit{}))))

def order.of(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Cd.Order(R.Places{start, lim, o}, hp, top):
  (_, (_, ((_, ((+fn, (+fo, _)), ((_, (+ht, _)), _))), _))) = halted
  ((K.le.trans(start, hp, top, Wr.fit.le(new, start, hp, fn), ht), ht), Wr.fit.le(old, o, top, fo))

# the run of Rt.reserve up to Rt.reserve.from
def enter.if(+k: Nat, +us: Words(), +start: Nat, +lim: Nat, +o: Nat, +placed: R.Placed(us, R.Places{start, lim, o}), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rv.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +hp: Nat, +top: Nat,
  h: Sp.Alt(Sp.And({l == lim : Nat}, Sp.And({hp0 == hp : Nat}, {top0 == top : Nat})), Sp.And({Nat.is_eq(l, lim) == False{} : Bool}, Sp.And({start == hp : Nat}, {hp0 == top : Nat})))) ->
  {Rv.Reserve(1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{hp, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}:
  match h:
    case Inl{(e, (eh, et))}:
      %eh : {Rv.Reserve(1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{_, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      %et : {Rv.Reserve(1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{hp0, _}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      Rv.run.nursery(k, us, R.Places{start, lim, o}, placed, fs, found, n, m, hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next, g, e)
    case Inr{(ne, (eh, et))}:
      %eh : {Rv.Reserve(1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{_, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      %et : {Rv.Reserve(1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv.From(k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{start, _}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      Rv.run.room(k, us, R.Places{start, lim, o}, placed, fs, found, n, m, hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next, g, ne)

def reserved(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) ->
  Rv.Kept(y, R.Places{start, lim, o}, Hd.None(), Rs.Pre{hp, top}, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, Rv.Reserve(2n+k, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs)):
  ((+fine, (+wide, ((+lnew, _), ((+hn, (+hx, +few)), _)))), (((+placed, _), _), ((+start0, (_, ((_, (+ht, (_, +te))), _))), ((+pg, (+ok, _)), (_, +much))))) = halted
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Cd.Count(x, xs, zs)
  +m1 = Cd.Told(m, w, x, xs, zs)
  +rg = {Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Sp.Regs}
  +run = {enter.if(1n+k, us, start, lim, o, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, hp0, l, top0, end, next, g, hp, top, start0) : {Rv.Reserve(2n+k, n, m1, rg, g, us, fs) == Rv.From(1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs) : Nt.Res}}
  %Equal.sym(Nt.Res, Rv.Reserve(2n+k, n, m1, rg, g, us, fs), Rv.From(1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs), run) : Rv.Kept(y, q, Hd.None(), Rs.Pre{hp, top}, n, m1, rg, g, us, _)
  Rv.from.run(k, y, fine, q, Hd.None(), Unit{}, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, Cd.few.le(Hd.None(), n, Nat.sub(64n, x), few, Cd.count.le(x, xs, zs, hn, hx)), m1, Rs.Pre{hp, top}, rg, g, new, old, pg, ok, Ti.enough.much(g, k, much), Unit{},
    pre.of(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), K.le.trans(hp, top, end, ht, te))

# Rt.tidy
# -------

def then.of(e: Rm.Got, +us: Words(), +vs: Words(), +hs: Words(), h: Hd.Then(e, us, vs, hs)) -> Cd.Then(e, us, vs, hs):
  match e h:
    case Rm.Got.goes{_, _, _, _, _} g:
      g
    case Rm.Got.full{_, _, _} g:
      g

# without a sweep it is Rt.gather
def Tidy.run(+k: Nat, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +m: Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(R.Places{start, lim, o}, o, 0n, hp, top, 0n, end, next), g, us), fs)

def tidied.of(+k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +lnew: Sp.Funs.in(W.Funs(y), fs), +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +small: Ti.Small(fl, Lt.Pages()), h: Hd.Gathered(k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), g, xs, a, m, r, Tidy.run(1n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (+e, (+hs, (+run, (got, th)))) = h
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +res = R.Res.wide(Rm.Got.res(e), hs)
  (e, (hs, (fl, (xs, (D.fun.run(Lt.Tidy.fun(), k, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(q, o, 0n, hp, Nat.add(n, r), 0n, end, next), g, us), fs, res, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt.small.does(q, us, k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, res, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), small, run)), (got, ((ds, (flat, Ol.sims.refl(xs, ds, valid))), then.of(e, us, Hd.After(us, z), hs, th))))))))

def tidies(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +ro: Cd.Rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, top)) -> Cd.Tidied.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1):
  ((+fine, (_, ((+lnew, _), ((+hn, (+hx, +few)), (_, +ask))))), (((+placed, (+eg, (_, +ez))), ((+four, (+base, (+os, (+sl, +oz)))), ((+ck, +hk), (_, +out)))), ((_, ((+fn, (+fo, +ap)), ((_, (+ht, (+zt, _))), +sz))), ((_, (+ok, (+sp, (_, (_, (_, +seex)))))), (((+flat, (+vx, +vz)), +small), +much))))) = halted
  (_, (+pg1, (+gr, (_, +le)))) = up
  (_, (_, (_, (+sees, +fl)))) = ro
  +n = Sp.Tree.count(Cd.Roots(x, xs, zs))
  +c = Cd.Count(x, xs, zs)
  +ec = {Cd.roots.count(x, xs, zs) : {n == c : Nat}}
  +m2 = Cd.Filled(m, w, x, xs, zs, ws, top)
  +f0 = Nt.Mem.get(m, Nt.Flat.at())
  +ks2 = C.Marked(ks, w)
  +o4 = {K.le.trans(4n, w, o, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), o, L.le.up(Rl.Watch.back(), w), base)) : Sp.Le(4n, o)}
  +w1 = {K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), o, L.le.right(1n, Rl.Watch.back(), w, {==}), base) : Sp.Le(1n+w, o)}
  +arg = {Cd.before.end(Nat.sub(hp, start), n, c, top, end1, ec, le) : Sp.Le(Nat.add(Nat.sub(hp, start), Nat.add(n, top)), end1)}
  +te = {K.le.trans(top, Nat.add(n, top), end1, L.le.up(n, top), K.le.trans(Nat.add(n, top), Nat.add(Nat.sub(hp, start), Nat.add(n, top)), end1, L.le.up(Nat.sub(hp, start), Nat.add(n, top)), arg)) : Sp.Le(top, end1)}
  +se = {K.le.trans(start, hp, end1, Wr.fit.le(new, start, hp, fn), K.le.trans(hp, top, end1, ht, te)) : Sp.Le(start, end1)}
  +max = {Re.max.later(g, h, gr) : {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}}
  +out1 = {Gd.grown.most(ks, o, g, h, gr, out) : W.Outside(ks, o, G.Most(h))}
  +known = {(fine, (lnew, ((Cd.few.le(Hd.None(), n, Nat.sub(64n, x), few, (%Equal.sym(Nat, n, c, ec) : Sp.Le(_, Nat.sub(64n, x)); Cd.count.le(x, xs, zs, hn, hx))), (Unit{}, ask)), (placed, (eg, (ez, (ck, (four, (K.le.trans(4n, w, Nat.add(959n, w), four, L.le.up(959n, w)), hk))))))))) : Hd.Known(y, start, lim, o, z, gp, fs, us, ks2, Cd.Roots(x, xs, zs), a)}
  +before = {((pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, Ti.enough.much(g, k, much)), ((sl, se), J.pages.up(y, g, h, sp, gr))))), (((o4, os), (ht, (oz, zt))), ((fn, (fo, ap)), (sz, (arg, (sees, (fl, (Inl{w1}, (Inl{base}, out1)))))))))
    : Hd.Before(k, y, start, lim, o, z, gp, f0, ks2, Cd.Roots(x, xs, zs), top, m2, hp, end1, h, new, old)}
  +flat1 = {(%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max) : A.Flat.is(f0, ds, _); flat) : A.Flat.is(f0, ds, Hp.Eng.max(h))}
  +valid = {H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, Cd.take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz)) : Ke.Valid(Cd.Roots(x, xs, zs), ds)}
  %ec : Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, ks2, us, Hd.After(us, z), h, Cd.Roots(x, xs, zs), a, m2, top, Tidy.run(4n+k, start, lim, o, us, fs, top, _, a, m2, hp, Nat.add(_, top), end1, next, h))
  tidied.of(3n+k, y, fine, start, lim, o, z, f0, ds, ks2, fs, lnew, us, Cd.Roots(x, xs, zs), a, top, m2, hp, end1, next, h, fl, flat1, valid, small,
    Hd.gather.stop(k, y, start, lim, o, z, gp, f0, ks2, fs, us, Cd.Roots(x, xs, zs), a, known, top, m2, hp, end1, next, h, new, old, before))

# k is a variable here: Bend would count its words
def halted.end(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) ->
  Cd.Finished(y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  Cd.reserved.end(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, given.of(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), f, steps, Rs.Pre{hp, top}, pre.of(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), reserved(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), order.of(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted),
    +h => +end1 => +up => +ro => tidies(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, ro))

# LEMMA: a collection in a stop. All that the program needs comes to one old space, which starts at z, with the same trees and the same sharing, and with no gaps. Or there is no more
# memory
def collect.stop(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn,
  +asks: C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a), +place: Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), +fits: Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top), +state: C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs),
  +arrays: C.Arrays(m, g, xs, zs, ds), +small: Small(m)) ->
  Cd.Finished(y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  halted.end(Cl.Steps.of(g), y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, f, Cl.steps.of(g), (asks, (place, (fits, (state, ((arrays, small), Cl.much.of(g)))))))
