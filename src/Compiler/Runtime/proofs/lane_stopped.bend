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
import ./gc_keep.bend as Kp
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
import ./arr_sweep.bend as Sa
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

def Halted(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat) -> Data:
  Sp.And(C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a, zs), Sp.And(Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), Sp.And(Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top),
    Sp.And(C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k))))))

# The parts
# ---------

def placed.after(+us: Words(), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +h: R.Placed(us, R.Places{start, lim, o})) -> R.Placed(Hd.After(us, z), R.Places{start, lim, z}):
  Mr.placed.old(Mr.With.gaps(us), start, lim, o, z, Mr.placed.gaps(us, R.Places{start, lim, o}, h))

def given.of(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Cd.Given(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), ((four, (+base, (+os, (_, +oz)))), (cells, (ak, out)))), (_, (state, (arrays, much))))) = halted
  (asks, (((placed, (placed.after(us, start, lim, o, z, placed), e11)), (Unit{}, ((four, (K.le.trans(Nat.add(Rl.Watch.back(), w), o, start, base, os), (base, K.le.trans(Nat.add(Rl.Watch.back(), w), o, z, base, oz)))),
    (cells, (ak, (0n, W.outside.far(ks, o, G.Most(g), start, 0n, o, G.Most(g), out, os, K.le.refl(o), K.le.of_zero(G.Most(g)), K.le.refl(G.Most(g))))))))), (state, (arrays, much))))

def pre.of(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Rv.Pre.is(y, R.Places{start, lim, o}, Hd.None(), new, old, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, 0n, end, Rs.Pre{hp, top}):
  (_, (_, ((_, ((fn, (+fo, _)), ((ho, (_, (_, te))), _))), _))) = halted
  (fn, (ho, (({==}, ({==}, Yo.fit.aged(old, o, top, fo))), (te, Unit{}))))

def order.of(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) -> Cd.Order(R.Places{start, lim, o}, hp, top):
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

def reserved(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) ->
  Rv.Kept(y, R.Places{start, lim, o}, Hd.None(), Rs.Pre{hp, top}, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, Rv.Reserve(2n+k, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs)):
  ((+fine, (+wide, ((+lnew, _), ((+hn, (+hx, +few)), _)))), (((+placed, _), _), ((+start0, (_, ((_, (+ht, (_, +te))), _))), ((+pg, (+ok, _)), (_, +much))))) = halted
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Cd.Count(x, xs, zs)
  +m1 = Cd.Told(m, w, x, xs, zs)
  +rg = {Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Sp.Regs}
  +run = {enter.if(1n+k, us, start, lim, o, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, hp0, l, top0, end, next, g, hp, top, start0) : {Rv.Reserve(2n+k, n, m1, rg, g, us, fs) == Rv.From(1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs) : Nt.Res}}
  %Equal.sym(Nt.Res, Rv.Reserve(2n+k, n, m1, rg, g, us, fs), Rv.From(1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs), run) : Rv.Kept(y, q, Hd.None(), Rs.Pre{hp, top}, n, m1, rg, g, us, _)
  Rv.from.run(k, y, fine, q, Hd.None(), Unit{}, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, Cd.few.le(Hd.None(), n, C.Kept.most(zs, x), few, Cd.count.kept(x, xs, zs, hn, hx)), m1, Rs.Pre{hp, top}, rg, g, new, old, pg, ok, Ti.enough.much(g, k, much), Unit{},
    pre.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), K.le.trans(hp, top, end, ht, te))

# Rt.tidy
# -------

def then.of(ex: Lm.Aim, was: Lm.Was, e: Rm.Got, +us: Words(), +vs: Words(), +hs: Words(), h: Hd.Then(ex, was, e, us, vs, hs)) -> Cd.Then(Lm.Aim.off(ex), was, e, us, vs, hs):
  match ex was e h:
    case Lm.Aim{_, _, _} Lm.Was{_, _, _} Rm.Got.goes{_, _, _, _, _} g:
      (g, Unit{})
    case Lm.Aim{_, _, _} Lm.Was{_, _, _} Rm.Got.full{_, _, _} g:
      (g, Unit{})

def Res.adr(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.adr{_}, _}:
      True{}
    case _:
      False{}

# a run that gives an address has found its memory
def then.adr(ex: Lm.Aim, +was: Lm.Was, e: Rm.Got, +us: Words(), +vs: Words(), +r: Nat, +v: Nt.State, h: {Nt.Res.ret{Nt.Wd.adr{r}, v} == R.Res.wide(Rm.Got.res(e), vs) : Nt.Res}) -> Cd.Then(Lm.Aim.off(ex), was, e, us, vs, vs):
  match ex e h:
    case Lm.Aim{_, _, _} Rm.Got.goes{_, _, _, _, _} _:
      ({==}, Unit{})
    case Lm.Aim{+f, +ps, +on} Rm.Got.full{+m, +rg, +g} +x:
      K.ft(Cd.Then(Lm.Aim.off(Lm.Aim{f, ps, on}), was, Rm.Got.full{m, rg, g}, us, vs, vs), Equal.cong(Nt.Res, Bool, z => Res.adr(z), Nt.Res.ret{Nt.Wd.adr{r}, v}, R.Res.wide(Rm.Got.res(Rm.Got.full{m, rg, g}), vs), x))

def Tidy.run(+k: Nat, +start: Nat, +lim: Nat, +o: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +m: Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(R.Places{start, lim, o}, o, 0n, hp, top, 0n, end, next), g, us), fs)

# without a sweep it is Rt.gather
def tidied.small(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +lnew: Sp.Funs.in(W.Funs(y), fs), +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +small: Ti.Small(fl, Lt.Pages()), h: Hd.Gathered(ex, False{}, k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(1n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (+e, (+hs, (+run, (got, th)))) = h
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +res = R.Res.wide(Rm.Got.res(e), hs)
  (e, (hs, (fl, (xs, (D.fun.run(Lt.Tidy.fun(), k, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(q, o, 0n, hp, Nat.add(n, r), 0n, end, next), g, us), fs, res, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt.small.does(q, us, k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, res, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), small, run)), (got, ((ds, (flat, Ol.sims.refl(xs, ds, valid))), then.of(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs, th))))))))

# With a sweep all cells move first, and then the old space from z on has the live cells and no others
# --------------------------------------------------------------------------------------------------

def outside.up(ks: Spots(), +lo: Nat, +lo2: Nat, +hi: Nat, +le: Sp.Le(lo, lo2), h: W.Outside(ks, lo, hi)) -> W.Outside(ks, lo2, hi):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{Inl{e}, t}:
      (Inl{K.le.trans(Nat.add(k, a), lo, lo2, e, le)}, outside.up(rest, lo, lo2, hi, le, t))
    case Con{Sp.Spot{+a, +k}, +rest} Tuple{Inr{e}, t}:
      (Inr{e}, outside.up(rest, lo, lo2, hi, le, t))

def tidied.kept(+ex: Lm.Aim, +y: Rt.Layout, +q2: R.Places, +max: Nat, +ds: List<&2, A.Blk>, +ks: Spots(), +us: Words(), +vs: Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Words(), +r: Nat, +r2: Nat, +v: Nt.State, h: Td.Kept(y, q2, Hd.None(), max, ds, ks, vs, g, xs, a, m, r, Nt.Res.ret{Nt.Wd.adr{r2}, v})) ->
  Cd.Tidied(y, q2, Hd.None(), max, ds, ks, us, vs, Lm.Aim.off(ex), g, xs, a, m, r, Nt.Res.ret{Nt.Wd.adr{r2}, v}):
  (+e, (+f, (+ys, (+run, (got, kept))))) = h
  (e, (vs, (f, (ys, (run, (got, (kept, then.adr(ex, Lm.Was{m, r, 0n}, e, us, vs, r2, v, run))))))))

# the sweep ran
def big.goes(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +t: Nt.State,
  +run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  sw: Td.Swept(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, Hd.After(us, z), g, xs, a, m, r, r2, Sa.Sweep.run(3n+k, t, fs))) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  (+v, (+sr, kept)) = sw
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +res = {Nt.Res.ret{Nt.Wd.adr{r2}, v} : Nt.Res}
  +ran = {D.fun.run(Lt.Tidy.fun(), 3n+k, Ti.Words(r, n, a, 0n), Lt.Now(q, us, m, o, 0n, hp, Nat.add(n, r), 0n, end, next, g), fs, res, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt.big.swept(q, us, placed, 3n+k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, r2, t, v, run, sr)) : {Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g) == res : Nt.Res}}
  %Equal.sym(Nt.Res, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g), res, ran) : Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, _)
  tidied.kept(ex, y, R.Places{start, lim, z}, Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), g, xs, a, m, r, r2, v, kept)

# there was no memory
def big.full(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +m2: Words(), +rg: Sp.Regs, +h: Hp.Eng, +hs: Words(),
  +run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m2, rg, h, hs)} : Nt.Res},
  got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, Rm.Got.full{m2, rg, h}), th: Hd.Then(ex, Lm.Was{m, r, 0n}, Rm.Got.full{m2, rg, h}, us, Hd.After(us, z), hs)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e = {Rm.Got.full{m2, rg, h} : Rm.Got}
  +t = Lm.St(m2, rg, h, hs)
  (e, (hs, (fl, (xs, (D.fun.run(Lt.Tidy.fun(), 3n+k, Ti.Words(r, n, a, 0n), Lt.Now(q, us, m, o, 0n, hp, Nat.add(n, r), 0n, end, next, g), fs, Nt.Res.ret{Nt.Wd.none{}, t}, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt.big.full(q, us, placed, 3n+k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, t, run)), (got, ((ds, (flat, Ol.sims.refl(xs, ds, valid))), then.of(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs, th))))))))

def big.swept(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +m2: Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Spots(), +hs: Words(),
  +run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, Lm.St(m2, rg, h, hs)} : Nt.Res},
  +got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, Rm.Got.goes{r2, m2, rg, h, cs}), +eh: {hs == Hd.After(us, z) : Words()}) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  +vs = Hd.After(us, z)
  big.goes(ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, r2, Lm.St(m2, rg, h, vs), (%eh : {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, Lm.St(m2, rg, h, _)} : Nt.Res}; run),
    Td.swept.run(y, fine, start, lim, z, Hd.None(), fl, ks, vs, placed.after(us, start, lim, o, z, placed), fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew, m, r, g, xs, a, ds, k, much, flat, valid, Ti.big.zero(fl, Lt.Pages(), ds, big), ck, hk, outside.up(ks, o, z, G.Most(g), oz, out), K.le.trans(4n, o, z, four, oz), r2, m2, rg, h, cs, got))

def tidied.big(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), e: Rm.Got, +hs: Words(),
  run: {Sp.Fn.run(3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, e), th: Hd.Then(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  match e run got th:
    case Rm.Got.goes{+r2, +m2, +rg, +h, +cs} +run2 +got2 +eh:
      big.swept(ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, r2, m2, rg, h, cs, hs, run2, got2, eh)
    case Rm.Got.full{+m2, +rg, +h} +run2 got2 t2:
      big.full(ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, m2, rg, h, hs, run2, got2, t2)

# both
def tidied.due(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +lnew: Sp.Funs.in(W.Funs(y), fs), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd},
  one: Hd.Gathered(ex, False{}, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g), all: Hd.Gathered(ex, True{}, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g), due: Sp.Alt(Ti.Small(fl, Lt.Pages()), Ti.Big(fl, Lt.Pages(), ds))) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  match one all due:
    case h _ Inl{+small}:
      tidied.small(ex, 3n+k, y, fine, start, lim, o, z, fl, ds, ks, fs, lnew, us, xs, a, r, m, hp, end, next, g, hf, flat, valid, small, h)
    case _ Tuple{+e, Tuple{+hs, Tuple{run, Tuple{got, th}}}} Inr{+big}:
      tidied.big(ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, e, hs, run, got, th)

def tidied.of(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Spots(), +fs: List<&2, Nt.Fun>, +us: Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Spots(), +old: Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +pre: Hd.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs))) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  tidied.due(ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, lnew, hf, Hd.gather.stop(ex, False{}, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre),
    Hd.gather.stop(ex, True{}, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre), Ti.due(fl, Lt.Pages(), Fu.words.some(Rt.Sweep.pages(), {==}), ds, Hp.Eng.max(g), flat))

# what is asked of the aim ex: the old space ended at top; the words ps are before the roots, outside of the nursery and of the watched frames
def Spared(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat) -> Data:
  match ex:
    case Lm.Aim{+f, +ps, _}:
      Sp.And({f == Mr.Near(y, a, top, z) : Bool}, Sp.And(Sh.Cells(ps), Sp.And(Sm.Spots.out(ps, start, hp, top), Hp.Spots.apart(ps, w, Rl.Watch.back()))))

def spared.stopping(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +n: Nat, h: Spared(ex, y, a, z, w, start, hp, top)) -> Hd.Stopping(ex, y, a, z, start, hp, top, n):
  match ex h:
    case Lm.Aim{_, _, _} Tuple{e, Tuple{c, Tuple{o, _}}}:
      ((top, (e, L.le.up(n, top))), (c, o))

def same.third(+ps: Spots(), +m: Words(), +n: Words(), h: H.Same(Nil{}, Nil{}, ps, m, n)) -> Hp.Spots.same(ps, m, n):
  (_, (_, (s, _))) = h
  s

def spared.told(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +m: Words(), +v: Nt.Wd, +four: Sp.Le(4n, w), h: Spared(ex, y, a, z, w, start, hp, top)) -> Hp.Spots.same(Lm.Aim.ps(ex), m, Nt.Wds.set(m, w, v)):
  match ex h:
    case Lm.Aim{_, +ps, _} Tuple{_, Tuple{_, Tuple{_, +ap}}}:
      same.third(ps, m, Nt.Wds.set(m, w, v), Ro.same.put(m, Nil{}, Nil{}, ps, [v], w, four, Unit{}, Unit{}, Ro.apart.part(ps, w, Rl.Watch.back(), w, 1n, ap, K.le.refl(w), L.le.right(1n, Rl.Watch.back(), w, {==}))))

def spared.filled(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +o: Nat, +ws: Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Words(), +j: Nat, +hi: Nat, +sh: Sp.Le(start, hp), nums: Ro.Nums(w, start, hp, o, top, n, j, hi), h: Spared(ex, y, a, z, w, start, hp, top)) ->
  Hp.Spots.same(Lm.Aim.ps(ex), m, Ro.Mem(ws, n, m, w, j, top)):
  match ex nums h:
    case Lm.Aim{_, +ps, _} Tuple{+four, Tuple{Tuple{+b1, +b2}, Tuple{+le, Tuple{+ot, +more}}}} Tuple{_, Tuple{_, Tuple{+op, +ap}}}:
      same.third(ps, m, Ro.Mem(ws, n, m, w, j, top), Ro.rooted.same(Nil{}, Nil{}, ps, ws, n, len, m, w, j, top, start, hp, top, top, hi, (four, ((b1, K.le.trans(Nat.add(Rl.Watch.back(), w), o, top, b2, ot)), (le, (K.le.refl(top), more)))),
        (sh, (({==}, K.le.refl(top)), (ap, (hp, Sm.far.of(ps, start, hp, top, hi, op)))))))

def spared.fill(+ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +o: Nat, +ws: Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Words(), +j: Nat, +hi: Nat, +sh: Sp.Le(start, hp), -c: Data, all: Sp.And(Ro.Nums(w, start, hp, o, top, n, j, hi), c), h: Spared(ex, y, a, z, w, start, hp, top)) ->
  Hp.Spots.same(Lm.Aim.ps(ex), m, Ro.Mem(ws, n, m, w, j, top)):
  (nums, _) = all
  spared.filled(ex, y, a, z, w, start, hp, top, o, ws, n, len, m, j, hi, sh, nums, h)

# Rt.tidy, when no word is asked to stay in each case
def One(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +ws: Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Data:
  Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, Cd.Filled(m, w, x, xs, zs, ws, top)), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim.off(ex), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)))

def tidies.one(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Spared(ex, y, a, z, w, start, hp, top), +ro: Cd.Rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, top)) -> One(ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h):
  ((+fine, (_, ((+lnew, _), ((+hn, (+hx, +few)), (_, +ask))))), (((+placed, (+eg, (_, +ez))), ((+four, (+base, (+os, (+sl, +oz)))), ((+ck, +hk), (_, +out)))), ((_, ((+fn, (+fo, +ap)), ((_, (+ht, (+zt, _))), +sz))), ((_, (+ok, (+sp, (_, (_, (_, +seex)))))), ((+flat, (+vx, +vz)), +much))))) = halted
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
  +known = {(fine, (lnew, ((Cd.few.le(Hd.None(), n, C.Kept.most(zs, x), few, (%Equal.sym(Nat, n, c, ec) : Sp.Le(_, C.Kept.most(zs, x)); Cd.count.kept(x, xs, zs, hn, hx))), (Unit{}, ask)), (placed, (eg, (ez, (ck, (four, (K.le.trans(4n, w, Nat.add(959n, w), four, L.le.up(959n, w)), hk))))))))) : Hd.Known(y, start, lim, o, z, gp, fs, us, ks2, Cd.Roots(x, xs, zs), a)}
  +before = {((pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, Ti.enough.much(g, k, much)), ((sl, se), J.pages.up(y, g, h, sp, gr))))), (((o4, os), (ht, (oz, zt))), ((fn, (fo, ap)), (sz, (arg, (sees, (fl, (Inl{w1}, (Inl{base}, out1)))))))))
    : Hd.Before(k, y, start, lim, o, z, gp, f0, ks2, Cd.Roots(x, xs, zs), top, m2, hp, end1, h, new, old)}
  +flat1 = {(%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max) : A.Flat.is(f0, ds, _); flat) : A.Flat.is(f0, ds, Hp.Eng.max(h))}
  +valid = {H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, Cd.take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz)) : Ke.Valid(Cd.Roots(x, xs, zs), ds)}
  %ec : Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, m2), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, ks2, us, Hd.After(us, z), Lm.Aim.off(ex), h, Cd.Roots(x, xs, zs), a, m2, top, Tidy.run(4n+k, start, lim, o, us, fs, top, _, a, m2, hp, Nat.add(_, top), end1, next, h)))
  (spared.fill(ex, y, a, z, w, start, hp, top, o, ws, Sp.Tree.count(xs), Ro.all.count(xs, m, new, old, ks, ws, seex), m, Sp.Tree.count(C.Keep(x, xs, zs)), G.Most(h), Wr.fit.le(new, start, hp, fn), Ro.Cells(new, old, ks, w, start, hp, o, top, o, G.Most(h)), Cd.placed.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, given.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), hp, top, h, end1, up, order.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted)), spared),
    tidied.of(ex, k, y, fine, start, lim, o, z, gp, f0, ds, ks2, fs, us, Cd.Roots(x, xs, zs), a, top, m2, hp, end1, next, h, new, old, known, before, flat1, valid, (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max) : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k); much), spared.stopping(ex, y, a, z, w, start, hp, top, n, spared)))


# The words of ps stay in each case
# ----------------------------------

# the words ps of ex end before the old space o of the stop, or are behind the memory
def Lasting(ex: Lm.Aim, +o: Nat, +hi: Nat) -> Data:
  match ex:
    case Lm.Aim{_, +ps, True{}}:
      Sp.And(Sh.High(ps), W.Outside(ps, o, hi))
    case Lm.Aim{_, _, False{}}:
      Unit

def outside.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: W.Outside(ps, lo, hi), g: W.Outside(qs, lo, hi)) -> W.Outside(Kp.app(ps, qs), lo, hi):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{_, _}, rest} Tuple{e, t}:
      (e, outside.app(rest, qs, lo, hi, t, g))

def all.more(ys: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +js: Spots(), +ks: Spots(), +s: Sh.Sub(js, ks), ws: Words(), h: C.Sees.all(ys, m, new, old, js, ws)) -> C.Sees.all(ys, m, new, old, ks, ws):
  match ys ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, gs}:
      (Sh.widen(x, m, new, old, js, ks, s, Sp.At.word{w}, g), all.more(rest, m, new, old, js, ks, s, more, gs))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

# so the stop may count them among the shown cells
def halted.more(+ps: Spots(), +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, h: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +cp: Sh.Cells(ps), +hh: Sh.High(ps), +ap: Hp.Spots.apart(ps, w, Rl.Watch.back()), +op: W.Outside(ps, o, G.Most(g))) -> Halted(k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top):
  (asks, ((p1, (p2, ((ck, hk), (ak, out)))), (fits, ((pg, (ok, (sp, (lims, (marks, (seez, seex)))))), rest)))) = h
  +s = Sh.sub.left(ks, ks, ps, Sh.sub.refl(ks))
  (asks, ((p1, (p2, ((Sh.cells.app(ks, ps, ck, cp), Mr.high.app(ks, ps, hk, hh)), (W.apart.app(ks, ps, w, Rl.Watch.back(), ak, ap), outside.app(ks, ps, o, G.Most(g), out, op))))), (fits, ((pg, (ok, (sp, (lims, (marks, (Sh.widen(zs, m, new, old, ks, Kp.app(ks, ps), s, Sp.At.list{1n+w}, seez), all.more(xs, m, new, old, ks, Kp.app(ks, ps), s, ws, seex))))))), rest))))

# the other way: ps are among the cells that are said to stay
def Two(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +ws: Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Data:
  match ex:
    case Lm.Aim{+f, +ps, True{}}:
      Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h))
    case Lm.Aim{_, _, False{}}:
      Unit

def stays.right(+ks: Spots(), +ps: Spots(), +w: Nat, +m: Words(), +n: Words(), h: Sh.Stays(C.Marked(Kp.app(ks, ps), w), m, n)) -> Hp.Spots.same(ps, m, n):
  ((_, (_, s)), _) = h
  Kp.same.app(ks, ps, m, n, s)

def got.stays(+y: Rt.Layout, +q: R.Places, +f: Nt.Wd, +ks: Spots(), +ps: Spots(), +w: Nat, +m: Words(), +r: Nat, +g: Hp.Eng, +ys: Sp.Tree, +a: Nat, +b: Nat, +n: Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Spots(), h: Lm.Got.is(y, q, Hd.None(), f, False{}, C.Marked(Kp.app(ks, ps), w), Lm.Was{m, r, 0n}, g, ys, a, Rm.Got.goes{b, n, rg, h2, cs})) -> Hp.Spots.same(ps, m, n):
  (_, ((_, (st, _)), _)) = h
  stays.right(ks, ps, w, m, n, st)

def full.stays(+y: Rt.Layout, +q: R.Places, +f: Nt.Wd, +ks: Spots(), +ps: Spots(), +w: Nat, +m: Words(), +r: Nat, +g: Hp.Eng, +ys: Sp.Tree, +a: Nat, +n: Words(), +rg: Sp.Regs, +h2: Hp.Eng, h: Lm.Got.is(y, q, Hd.None(), f, False{}, C.Marked(Kp.app(ks, ps), w), Lm.Was{m, r, 0n}, g, ys, a, Rm.Got.full{n, rg, h2})) -> Hp.Spots.same(ps, m, n):
  (_, (_, (_, st))) = h
  stays.right(ks, ps, w, m, n, st)

def Res.mem(r: Nt.Res) -> Words():
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}:
      m
    case _:
      Nil{}

def then.on(+f: Bool, +ps: Spots(), +ks: Spots(), +w: Nat, +y: Rt.Layout, +q: R.Places, +g: Hp.Eng, +a: Nat, +m: Words(), +r: Nat, +us: Words(), +vs: Words(), +res: Nt.Res, e: Rm.Got, +hs: Words(), +run: {res == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res}, th: Cd.Then(Lm.Aim.off(Lm.Aim{f, ps, True{}}), Lm.Was{m, r, 0n}, e, us, vs, hs),
  e2: Rm.Got, +hs2: Words(), +f2: Nt.Wd, +ys2: Sp.Tree, +run2: {res == R.Res.wide(Rm.Got.res(e2), hs2) : Nt.Res}, got2: Lm.Got.is(y, q, Hd.None(), f2, False{}, C.Marked(Kp.app(ks, ps), w), Lm.Was{m, r, 0n}, g, ys2, a, e2)) -> Cd.Then(Lm.Aim{f, ps, True{}}, Lm.Was{m, r, 0n}, e, us, vs, hs):
  match e run th e2 run2 got2:
    case Rm.Got.full{+n1, +rg1, +h1} +ea Tuple{ev, _} Rm.Got.full{+n2, +rg2, +h2} +eb +got:
      +u = R.Res.wide(Rm.Got.res(Rm.Got.full{n1, rg1, h1}), hs)
      +v = R.Res.wide(Rm.Got.res(Rm.Got.full{n2, rg2, h2}), hs2)
      (ev, (%Equal.cong(Nt.Res, Words(), t => Res.mem(t), v, u, Equal.trans(Nt.Res, v, res, u, Equal.sym(Nt.Res, res, v, eb), ea)) : Hp.Spots.same(ps, m, _); full.stays(y, q, f2, ks, ps, w, m, r, g, ys2, a, n2, rg2, h2, got)))
    case Rm.Got.full{+n1, +rg1, +h1} +ea _ Rm.Got.goes{+b2, +n2, +rg2, +h2, +c2} +eb _:
      +u = R.Res.wide(Rm.Got.res(Rm.Got.full{n1, rg1, h1}), hs)
      +v = R.Res.wide(Rm.Got.res(Rm.Got.goes{b2, n2, rg2, h2, c2}), hs2)
      K.ft(Cd.Then(Lm.Aim{f, ps, True{}}, Lm.Was{m, r, 0n}, Rm.Got.full{n1, rg1, h1}, us, vs, hs), Equal.cong(Nt.Res, Bool, t => Res.adr(t), v, u, Equal.trans(Nt.Res, v, res, u, Equal.sym(Nt.Res, res, v, eb), ea)))
    case Rm.Got.goes{+b1, +n1, +rg1, +h1, +c1} +ea Tuple{ev, _} Rm.Got.goes{+b2, +n2, +rg2, +h2, +c2} +eb +got:
      +u = R.Res.wide(Rm.Got.res(Rm.Got.goes{b1, n1, rg1, h1, c1}), hs)
      +v = R.Res.wide(Rm.Got.res(Rm.Got.goes{b2, n2, rg2, h2, c2}), hs2)
      (ev, (%Equal.cong(Nt.Res, Words(), t => Res.mem(t), v, u, Equal.trans(Nt.Res, v, res, u, Equal.sym(Nt.Res, res, v, eb), ea)) : Hp.Spots.same(ps, m, _); got.stays(y, q, f2, ks, ps, w, m, r, g, ys2, a, b2, n2, rg2, h2, c2, got)))
    case Rm.Got.goes{+b1, +n1, +rg1, +h1, +c1} +ea _ Rm.Got.full{+n2, +rg2, +h2} +eb _:
      +u = R.Res.wide(Rm.Got.res(Rm.Got.goes{b1, n1, rg1, h1, c1}), hs)
      +v = R.Res.wide(Rm.Got.res(Rm.Got.full{n2, rg2, h2}), hs2)
      K.ft(Cd.Then(Lm.Aim{f, ps, True{}}, Lm.Was{m, r, 0n}, Rm.Got.goes{b1, n1, rg1, h1, c1}, us, vs, hs), Equal.cong(Nt.Res, Bool, t => Res.adr(t), u, v, Equal.trans(Nt.Res, u, res, v, Equal.sym(Nt.Res, res, u, ea), eb)))

def tidied.on(+f: Bool, +ps: Spots(), +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +ws: Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng, one: Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)), two: Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h))) -> Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)):
  (+e1, (+hs1, (+f1, (+y1, (+run1, (got1, (kept1, th1))))))) = one
  (+e2, (+hs2, (+f2, (+y2, (+run2, (got2, _)))))) = two
  (e1, (hs1, (f1, (y1, (run1, (got1, (kept1, then.on(f, ps, ks, w, y, R.Places{start, lim, z}, h, a, Cd.Filled(m, w, x, xs, zs, ws, top), top, us, Hd.After(us, z), Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h), e1, hs1, run1, th1, e2, hs2, f2, y2, run2, got2))))))))

def spared.off(ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, h: Spared(ex, y, a, z, w, start, hp, top)) -> Lm.Off(ex, w, Rl.Watch.back()):
  match ex h:
    case Lm.Aim{_, _, True{}} Tuple{_, Tuple{_, Tuple{_, ap}}}:
      ap
    case Lm.Aim{_, _, False{}} _:
      Unit{}

def tidied.up(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, off: Lm.Off(ex, w, Rl.Watch.back()), one: One(ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h), two: Two(ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h)) -> Cd.Tidied.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1):
  match ex off one two:
    case Lm.Aim{_, _, False{}} o1 Tuple{s, t} _:
      ((s, o1), t)
    case Lm.Aim{+f, +ps, True{}} o1 Tuple{s, t} t2:
      ((s, o1), tidied.on(f, ps, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h, t, t2))

def tidies.two(ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Spared(ex, y, a, z, w, start, hp, top), la: Lasting(ex, o, G.Most(g))) -> Two(ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h):
  match ex up spared la:
    case Lm.Aim{_, _, False{}} _ _ _:
      Unit{}
    case Lm.Aim{+f, +ps, True{}} +up0 +sp0 Tuple{+hh, +op}:
      +cp = L.fst(Sh.Cells(ps), Sp.And(Sm.Spots.out(ps, start, hp, top), Hp.Spots.apart(ps, w, Rl.Watch.back())), L.snd({f == Mr.Near(y, a, top, z) : Bool}, Sp.And(Sh.Cells(ps), Sp.And(Sm.Spots.out(ps, start, hp, top), Hp.Spots.apart(ps, w, Rl.Watch.back()))), sp0))
      +ht3 = {halted.more(ps, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, cp, hh, spared.off(Lm.Aim{f, ps, True{}}, y, a, z, w, start, hp, top, sp0), op) : Halted(k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)}
      +gi3 = {given.of(Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3) : Cd.Given(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws)}
      L.snd(Hp.Spots.same(ps, m, Cd.Filled(m, w, x, xs, zs, ws, top)), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)), tidies.one(Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3, h, end1, up0, sp0,
        Cd.rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, gi3, hp, top, h, Cd.placed.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, gi3, hp, top, h, end1, up0, order.of(Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3)))))

def tidies(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Spared(ex, y, a, z, w, start, hp, top), +la: Lasting(ex, o, G.Most(g)), +ro: Cd.Rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, top)) -> Cd.Tidied.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1):
  tidied.up(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, h, end1, spared.off(ex, y, a, z, w, start, hp, top, spared), tidies.one(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, ro), tidies.two(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, la))

def told.of(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat,
  halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +spared: Spared(ex, y, a, z, w, start, hp, top)) -> Hp.Spots.same(Lm.Aim.ps(ex), m, Cd.Told(m, w, x, xs, zs)):
  (_, ((_, ((+four, _), _)), _)) = halted
  spared.told(ex, y, a, z, w, start, hp, top, m, Nt.Wd.num{Sp.Tree.count(C.Keep(x, xs, zs))}, four, spared)

# k is a variable here: Bend would count its words
def halted.end(+ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +halted: Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +spared: Spared(ex, y, a, z, w, start, hp, top), +la: Lasting(ex, o, G.Most(g))) ->
  Cd.Finished(y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  Cd.reserved.end(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, given.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), f, steps, Rs.Pre{hp, top}, pre.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), reserved(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), order.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted),
    +h => +end1 => +up => +ro => tidies(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, la, ro), told.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, spared))

# LEMMA: a collection in a stop. All that the program needs comes to one old space, which starts at z, with the same trees and the same sharing, and with no gaps. Or there is no more
# memory. Then the old space, which ended at top, was so short that a words and the spare ones had no room behind the moved cells; or no old cell has moved, and the words ps are as they were:
# any words before top that are outside of the nursery and of the watched frames. on: ps end before the old space; then they stay in each case
def Aim(+y: Rt.Layout, +a: Nat, +z: Nat, +top: Nat, +ps: Spots(), +on: Bool) -> Lm.Aim:
  Lm.Aim{Mr.Near(y, a, top, z), ps, on}

def collect.stop(+ps: Spots(), +on: Bool, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Words(), +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn,
  +asks: C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a, zs), +place: Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), +fits: Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top), +state: C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs),
  +arrays: C.Arrays(m, g, xs, zs, ds), +cp: Sh.Cells(ps), +op: Sm.Spots.out(ps, start, hp, top), +ap: Hp.Spots.apart(ps, w, Rl.Watch.back()), +la: Lasting(Aim(y, a, z, top, ps, on), o, G.Most(g))) ->
  Cd.Finished(y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), Aim(y, a, z, top, ps, on), fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  halted.end(Aim(y, a, z, top, ps, on), Cl.Steps.of(g), y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, f, Cl.steps.of(g), (asks, (place, (fits, (state, (arrays, Cl.much.of(g)))))), ({==}, (cp, (op, ap))), la)
