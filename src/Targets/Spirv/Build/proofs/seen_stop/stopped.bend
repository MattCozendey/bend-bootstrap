# lane_stopped.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend)

import Base
import ../../../../../Compiler/Runtime/proofs/lane_stopped.bend as Me0
import ../seen_col/plain_lane_collected.bend as Cd0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/lane_halted.bend as Hd
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../seen_col/plain_lane_reserve.bend as Rv0
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../seen_col/plain_gc_spec.bend as Sp0
import ./halted.bend as Hd0
import ../seen_col/plain_gc_does.bend as D0
import ../seen_col/plain_lane_tidy.bend as Lt0
import ../../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../../Compiler/Runtime/proofs/lane_tidy.bend as Lt
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as Mr
import ../../../../../Compiler/Runtime/proofs/gc_olds.bend as Ol
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/lane_tidied.bend as Td
import ../seen_col/plain_arr_sweep.bend as Sa0
import ../../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ../seen_col/plain_lane_tidied.bend as Td0
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../seen_col/plain_lane_rooted.bend as Ro0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/lane_gathered.bend as Gd
import ../../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../../Compiler/Runtime/proofs/lane_majored.bend as J
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl

# the rule shuts no place. It starts at the watched frames, and their last word is the one that is not stored
def All(+own9: Gv9.Low, +w: Nat) -> Data:
  Sp.And({Nil{} == Gv9.Low.shut(own9) : List<&2, Sp.Spot>}, Sp.And(Sp.Le(Gv9.Lo(own9), w), {1n+Gv9.Low.cap(own9) == Nat.add(Rl.Watch.back(), w) : Nat}))

def low.of(+own9: Gv9.Low, +w: Nat, h: All(own9, w)) -> Sp.Le(Gv9.Lo(own9), w):
  (_, (le, _)) = h
  le

def no.of(+own9: Gv9.Low, +w: Nat, +o: Nat, +base: Sp.Le(Nat.add(Rl.Watch.back(), w), o), h: All(own9, w)) -> Hd0.No(own9, o):
  (e, (le, _)) = h
  (e, K.le.trans(Gv9.Lo(own9), w, o, le, K.le.trans(w, Nat.add(Rl.Watch.back(), w), o, L.le.up(Rl.Watch.back(), w), base)))

def side.of(+own9: Gv9.Low, +w: Nat, +ks: Me0.Spots(), +sn: Nat, +e: Nat, +o: Nat, h: All(own9, w)) -> Gv9.Side(own9, ks, Nat.add(Rl.Watch.back(), w), sn, e, o):
  (e0, (_, cap)) = h
  ((%e0 : Gv9.Kin(_, ks, Nat.add(Rl.Watch.back(), w), sn, e, o); Unit{}), cap)

def given.of(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +sk9: All(own9, w)) -> Cd0.Given(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), ((_, (+base, (+os, (_, +oz)))), (cells, (ak, out)))), (_, (state, (arrays, much))))) = halted
  (asks, (((placed, (Me0.placed.after(us, start, lim, o, z, placed), e11)), (Unit{}, ((low.of(own9, w, sk9), (K.le.trans(Nat.add(Rl.Watch.back(), w), o, start, base, os), (base, (K.le.trans(Nat.add(Rl.Watch.back(), w), o, z, base, oz), oz)))),
    (cells, (ak, (0n, W.outside.far(ks, o, G.Most(g), start, 0n, o, G.Most(g), out, os, K.le.refl(o), K.le.of_zero(G.Most(g)), K.le.refl(G.Most(g))))))))), (state, (arrays, much))))

def enter.if(+own9: Gv9.Low, +k: Nat, +us: Me0.Words(), +start: Nat, +lim: Nat, +o: Nat, +placed: R.Placed(us, R.Places{start, lim, o}), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rv.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +hp: Nat, +top: Nat,
  h: Sp.Alt(Sp.And({l == lim : Nat}, Sp.And({hp0 == hp : Nat}, {top0 == top : Nat})), Sp.And({Nat.is_eq(l, lim) == False{} : Bool}, Sp.And({start == hp : Nat}, {hp0 == top : Nat})))) ->
  {Rv0.Reserve(own9, 1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{hp, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}:
  match h:
    case Inl{(e, (eh, et))}:
      %eh : {Rv0.Reserve(own9, 1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{_, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      %et : {Rv0.Reserve(own9, 1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{hp0, _}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      Rv0.run.nursery(own9, k, us, R.Places{start, lim, o}, placed, fs, found, n, m, hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next, g, e)
    case Inr{(ne, (eh, et))}:
      %eh : {Rv0.Reserve(own9, 1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{_, top}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      %et : {Rv0.Reserve(own9, 1n+k, n, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(R.Places{start, lim, o}, Rs.Pre{start, _}, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}), g, us, fs) : Nt.Res}
      Rv0.run.room(own9, k, us, R.Places{start, lim, o}, placed, fs, found, n, m, hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next, g, ne)

def reserved(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)) ->
  Rv.Kept(y, R.Places{start, lim, o}, Hd.None(), Rs.Pre{hp, top}, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, Rv0.Reserve(own9, 2n+k, Cd.Count(x, xs, zs), Cd.Told(m, w, x, xs, zs), Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, us, fs)):
  ((+fine, (+wide, ((+lnew, _), ((+hn, (+hx, +few)), _)))), (((+placed, _), _), ((+start0, (_, ((_, (+ht, (_, +te))), _))), ((+pg, (+ok, _)), (_, +much))))) = halted
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Cd.Count(x, xs, zs)
  +m1 = Cd.Told(m, w, x, xs, zs)
  +rg = {Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Sp.Regs}
  +run = {enter.if(own9, 1n+k, us, start, lim, o, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, hp0, l, top0, end, next, g, hp, top, start0) : {Rv0.Reserve(own9, 2n+k, n, m1, rg, g, us, fs) == Rv0.From(own9, 1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs) : Nt.Res}}
  %Equal.sym(Nt.Res, Rv0.Reserve(own9, 2n+k, n, m1, rg, g, us, fs), Rv0.From(own9, 1n+k, n, m1, Rv.Pre.regs(q, Rs.Pre{hp, top}, rg), g, us, fs), run) : Rv.Kept(y, q, Hd.None(), Rs.Pre{hp, top}, n, m1, rg, g, us, _)
  Rv0.from.run(own9, k, y, fine, q, Hd.None(), Unit{}, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, Cd.few.le(Hd.None(), n, C.Kept.most(zs, x), few, Cd.count.kept(x, xs, zs, hn, hx)), m1, Rs.Pre{hp, top}, rg, g, new, old, pg, ok, Ti.enough.much(g, k, much), Unit{},
    Me0.pre.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), K.le.trans(hp, top, end, ht, te))

def Tidy.run(+own9: Gv9.Low, +k: Nat, +start: Nat, +lim: Nat, +o: Nat, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +m: Me0.Words(), +hp: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(R.Places{start, lim, o}, o, 0n, hp, top, 0n, end, next), g, us), fs)

def tidied.small(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +lnew: Sp.Funs.in(W.Funs(y), fs), +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +small: Ti.Small(fl, Lt.Pages()), h: Hd0.Gathered(own9, ex, False{}, k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 1n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (+e, (+hs, (+run, (got, th)))) = h
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +res = R.Res.wide(Rm.Got.res(e), hs)
  (e, (hs, (fl, (xs, (D0.fun.run(own9, Lt.Tidy.fun(), k, Ti.Words(r, n, a, 0n), Lm.St(m, G.Gather.regs(q, o, 0n, hp, Nat.add(n, r), 0n, end, next), g, us), fs, res, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt0.small.does(own9, q, us, k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, res, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), small, run), {==}), (got, ((ds, (flat, Ol.sims.refl(xs, ds, valid))), Me0.then.of(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs, th))))))))

def big.goes(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +t: Nt.State,
  +run: {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, t} : Nt.Res},
  sw: Td.Swept(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, Hd.After(us, z), g, xs, a, m, r, r2, Sa0.Sweep.run(own9, 3n+k, t, fs))) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  (+v, (+sr, kept)) = sw
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +res = {Nt.Res.ret{Nt.Wd.adr{r2}, v} : Nt.Res}
  +ran = {D0.fun.run(own9, Lt.Tidy.fun(), 3n+k, Ti.Words(r, n, a, 0n), Lt.Now(q, us, m, o, 0n, hp, Nat.add(n, r), 0n, end, next, g), fs, res, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt0.big.swept(own9, q, us, placed, 3n+k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, r2, t, v, run, sr), {==}) : {Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g) == res : Nt.Res}}
  %Equal.sym(Nt.Res, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g), res, ran) : Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, _)
  Me0.tidied.kept(ex, y, R.Places{start, lim, z}, Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), g, xs, a, m, r, r2, v, kept)

def big.full(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +m2: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +hs: Me0.Words(),
  +run: {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(m2, rg, h, hs)} : Nt.Res},
  got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, Rm.Got.full{m2, rg, h}), th: Hd.Then(ex, Lm.Was{m, r, 0n}, Rm.Got.full{m2, rg, h}, us, Hd.After(us, z), hs)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  +q = {R.Places{start, lim, o} : R.Places}
  +n = Sp.Tree.count(xs)
  +e = {Rm.Got.full{m2, rg, h} : Rm.Got}
  +t = Lm.St(m2, rg, h, hs)
  (e, (hs, (fl, (xs, (D0.fun.run(own9, Lt.Tidy.fun(), 3n+k, Ti.Words(r, n, a, 0n), Lt.Now(q, us, m, o, 0n, hp, Nat.add(n, r), 0n, end, next, g), fs, Nt.Res.ret{Nt.Wd.none{}, t}, Lt.found.tidy(y, fine, fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew), {==},
    Lt0.big.full(own9, q, us, placed, 3n+k, r, n, a, 0n, m, hp, o, 0n, Nat.add(n, r), 0n, end, next, g, fs, fl, hf, Td.pages.fit(), Ti.flat.eight(fl, ds, Hp.Eng.max(g), flat), ds, big, t, run), {==}), (got, ((ds, (flat, Ol.sims.refl(xs, ds, valid))), Me0.then.of(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs, th))))))))

def big.swept(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), +r2: Nat, +m2: Me0.Words(), +rg: Sp.Regs, +h: Hp.Eng, +cs: Me0.Spots(), +hs: Me0.Words(),
  +run: {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, Lm.St(m2, rg, h, hs)} : Nt.Res},
  +got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, Rm.Got.goes{r2, m2, rg, h, cs}), +eh: {hs == Hd.After(us, z) : Me0.Words()}, +sk9: Hd0.No(own9, o)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  +vs = Hd.After(us, z)
  big.goes(own9, ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, r2, Lm.St(m2, rg, h, vs), (%eh : {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == Nt.Res.ret{Nt.Wd.adr{r2}, Lm.St(m2, rg, h, _)} : Nt.Res}; run),
    Td0.swept.run(own9, y, fine, start, lim, z, Hd.None(), fl, ks, vs, Me0.placed.after(us, start, lim, o, z, placed), fs, Lm.Room.fun(y), Mr.Major.fun(y), lnew, m, r, g, xs, a, ds, k, much, flat, valid, Ti.big.zero(fl, Lt.Pages(), ds, big), ck, hk, Me0.outside.up(ks, o, z, G.Most(g), oz, out), K.le.trans(Gv9.Lo(own9), o, z, Hd0.fst.of(own9, o, sk9), oz), r2, m2, rg, h, cs, got, Hd0.kin.of(own9, o, ks, 0n, 0n, 0n, z, sk9)))

def tidied.big(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +big: Ti.Big(fl, Lt.Pages(), ds), e: Rm.Got, +hs: Me0.Words(),
  run: {Sp0.Fn.run(own9, 3n+k, Nt.Fn.rt{Rt.Rt.gather()}, Ga.Gather.words(r, Sp.Tree.count(xs), a, 0n), Lt.Now(R.Places{start, lim, o}, us, m, o, o, hp, Nat.add(Sp.Tree.count(xs), r), 0n, end, next, g), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  got: Lm.Got.is(y, R.Places{start, lim, z}, Hd.None(), fl, True{}, ks, Lm.Was{m, r, 0n}, g, xs, a, e), th: Hd.Then(ex, Lm.Was{m, r, 0n}, e, us, Hd.After(us, z), hs), +sk9: Hd0.No(own9, o)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  match e run got th:
    case Rm.Got.goes{+r2, +m2, +rg, +h, +cs} +run2 +got2 +eh:
      big.swept(own9, ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, r2, m2, rg, h, cs, hs, run2, got2, eh, sk9)
    case Rm.Got.full{+m2, +rg, +h} +run2 got2 t2:
      big.full(own9, ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, m2, rg, h, hs, run2, got2, t2)

def tidied.due(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +lnew: Sp.Funs.in(W.Funs(y), fs), +hf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd},
  one: Hd0.Gathered(own9, ex, False{}, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g), all: Hd0.Gathered(own9, ex, True{}, 3n+k, y, start, lim, o, z, fl, ks, fs, us, xs, a, r, m, hp, end, next, g), due: Sp.Alt(Ti.Small(fl, Lt.Pages()), Ti.Big(fl, Lt.Pages(), ds)), +sk9: Hd0.No(own9, o)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  match one all due:
    case h _ Inl{+small}:
      tidied.small(own9, ex, 3n+k, y, fine, start, lim, o, z, fl, ds, ks, fs, lnew, us, xs, a, r, m, hp, end, next, g, hf, flat, valid, small, h)
    case _ Tuple{+e, Tuple{+hs, Tuple{run, Tuple{got, th}}}} Inr{+big}:
      tidied.big(own9, ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, big, e, hs, run, got, th, sk9)

def tidied.of(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +fl: Nt.Wd, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +fs: List<&2, Nt.Fun>, +us: Me0.Words(), +xs: Sp.Tree, +a: Nat, +r: Nat, +m: Me0.Words(), +hp: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +known: Hd.Known(y, start, lim, o, z, gp, fs, us, ks, xs, a), +before: Hd.Before(k, y, start, lim, o, z, gp, fl, ks, xs, r, m, hp, end, g, new, old), +flat: A.Flat.is(fl, ds, Hp.Eng.max(g)), +valid: Ke.Valid(xs, ds), +much: Ti.Much(g, k), +pre: Hd.Stopping(ex, y, a, z, start, hp, r, Sp.Tree.count(xs)), +sk9: Hd0.No(own9, o)) ->
  Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(g), ds, ks, us, Hd.After(us, z), Lm.Aim.off(ex), g, xs, a, m, r, Tidy.run(own9, 4n+k, start, lim, o, us, fs, r, Sp.Tree.count(xs), a, m, hp, Nat.add(Sp.Tree.count(xs), r), end, next, g)):
  (_, (+lnew, (_, (+placed, (_, (_, (+ck, +hk))))))) = known
  (_, (((+four, _), (_, (+oz, _))), (_, (_, (_, (_, (+hf, +out))))))) = before
  tidied.due(own9, ex, k, y, fine, start, lim, o, z, gp, fl, ds, ks, fs, us, xs, a, r, m, hp, end, next, g, new, old, known, before, flat, valid, much, lnew, hf, Hd0.gather.stop(own9, ex, False{}, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre, sk9),
    Hd0.gather.stop(own9, ex, True{}, k, y, start, lim, o, z, gp, fl, ks, fs, us, xs, a, known, r, m, hp, end, next, g, new, old, before, pre, sk9), Ti.due(fl, Lt.Pages(), Fu.words.some(Rt.Sweep.pages(), {==}), ds, Hp.Eng.max(g), flat), sk9)

def spared.filled(+own9: Gv9.Low, ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +o: Nat, +ws: Me0.Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Me0.Words(), +j: Nat, +hi: Nat, +sh: Sp.Le(start, hp), nums: Ro0.Nums(own9, w, start, hp, o, top, n, j, hi), h: Me0.Spared(ex, y, a, z, w, start, hp, top)) ->
  Hp.Spots.same(Lm.Aim.ps(ex), m, Ro.Mem(ws, n, m, w, j, top)):
  match ex nums h:
    case Lm.Aim{_, +ps, _} Tuple{+four, Tuple{Tuple{+b1, +b2}, Tuple{+le, Tuple{+ot, +more}}}} Tuple{_, Tuple{_, Tuple{+op, +ap}}}:
      Me0.same.third(ps, m, Ro.Mem(ws, n, m, w, j, top), Ro0.rooted.same(own9, Nil{}, Nil{}, ps, ws, n, len, m, w, j, top, start, hp, top, top, hi, (four, ((b1, K.le.trans(Nat.add(Rl.Watch.back(), w), o, top, b2, ot)), (le, (K.le.refl(top), more)))),
        (sh, (({==}, K.le.refl(top)), (ap, (hp, Sm.far.of(ps, start, hp, top, hi, op)))))))

def spared.fill(+own9: Gv9.Low, +ex: Lm.Aim, +y: Rt.Layout, +a: Nat, +z: Nat, +w: Nat, +start: Nat, +hp: Nat, +top: Nat, +o: Nat, +ws: Me0.Words(), +n: Nat, +len: {Nv.Wds.length(ws) == n : Nat}, +m: Me0.Words(), +j: Nat, +hi: Nat, +sh: Sp.Le(start, hp), -c: Data, all: Sp.And(Ro0.Nums(own9, w, start, hp, o, top, n, j, hi), c), h: Me0.Spared(ex, y, a, z, w, start, hp, top)) ->
  Hp.Spots.same(Lm.Aim.ps(ex), m, Ro.Mem(ws, n, m, w, j, top)):
  (nums, _) = all
  spared.filled(own9, ex, y, a, z, w, start, hp, top, o, ws, n, len, m, j, hi, sh, nums, h)

def One(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Data:
  Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, Cd.Filled(m, w, x, xs, zs, ws, top)), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim.off(ex), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)))

def tidies.one(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Me0.Spared(ex, y, a, z, w, start, hp, top), +ro: Cd.Rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, top), +sk9: All(own9, w)) -> One(own9, ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h):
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
  %ec : Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, m2), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, ks2, us, Hd.After(us, z), Lm.Aim.off(ex), h, Cd.Roots(x, xs, zs), a, m2, top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, _, a, m2, hp, Nat.add(_, top), end1, next, h)))
  (spared.fill(own9, ex, y, a, z, w, start, hp, top, o, ws, Sp.Tree.count(xs), Ro.all.count(xs, m, new, old, ks, ws, seex), m, Sp.Tree.count(C.Keep(x, xs, zs)), G.Most(h), Wr.fit.le(new, start, hp, fn), Ro.Cells(new, old, ks, w, start, hp, o, top, o, G.Most(h)), Cd0.placed.all(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, given.of(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, sk9), hp, top, h, end1, up, Me0.order.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted)), spared),
    tidied.of(own9, ex, k, y, fine, start, lim, o, z, gp, f0, ds, ks2, fs, us, Cd.Roots(x, xs, zs), a, top, m2, hp, end1, next, h, new, old, known, before, flat1, valid, (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max) : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k); much), Me0.spared.stopping(ex, y, a, z, w, start, hp, top, n, spared), no.of(own9, w, o, base, sk9)))

def Two(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng) -> Data:
  match ex:
    case Lm.Aim{+f, +ps, True{}}:
      Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h))
    case Lm.Aim{_, _, False{}}:
      Unit

def tidied.on(+own9: Gv9.Low, +f: Bool, +ps: Me0.Spots(), +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +end1: Nat, +next: Nt.Wd, +h: Hp.Eng, one: Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)), two: Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h))) -> Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(ks, w), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)):
  (+e1, (+hs1, (+f1, (+y1, (+run1, (got1, (kept1, th1))))))) = one
  (+e2, (+hs2, (+f2, (+y2, (+run2, (got2, _)))))) = two
  (e1, (hs1, (f1, (y1, (run1, (got1, (kept1, Me0.then.on(f, ps, ks, w, y, R.Places{start, lim, z}, h, a, Cd.Filled(m, w, x, xs, zs, ws, top), top, us, Hd.After(us, z), Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h), e1, hs1, run1, th1, e2, hs2, f2, y2, run2, got2))))))))

def tidied.up(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, off: Lm.Off(ex, w, Rl.Watch.back()), one: One(own9, ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h), two: Two(own9, ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h)) -> Cd0.Tidied.up(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1):
  match ex off one two:
    case Lm.Aim{_, _, False{}} o1 Tuple{s, t} _:
      ((s, o1), t)
    case Lm.Aim{+f, +ps, True{}} o1 Tuple{s, t} t2:
      ((s, o1), tidied.on(own9, f, ps, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h, t, t2))

def tidies.two(+own9: Gv9.Low, ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Me0.Spared(ex, y, a, z, w, start, hp, top), la: Me0.Lasting(ex, o, G.Most(g)), +sk9: All(own9, w)) -> Two(own9, ex, k, y, start, lim, o, z, ks, us, fs, w, x, xs, zs, a, ds, m, ws, hp, top, end1, next, h):
  match ex up spared la:
    case Lm.Aim{_, _, False{}} _ _ _:
      Unit{}
    case Lm.Aim{+f, +ps, True{}} +up0 +sp0 Tuple{+hh, +op}:
      +cp = L.fst(Sh.Cells(ps), Sp.And(Sm.Spots.out(ps, start, hp, top), Hp.Spots.apart(ps, w, Rl.Watch.back())), L.snd({f == Mr.Near(y, a, top, z) : Bool}, Sp.And(Sh.Cells(ps), Sp.And(Sm.Spots.out(ps, start, hp, top), Hp.Spots.apart(ps, w, Rl.Watch.back()))), sp0))
      +ht3 = {Me0.halted.more(ps, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, cp, hh, Me0.spared.off(Lm.Aim{f, ps, True{}}, y, a, z, w, start, hp, top, sp0), op) : Me0.Halted(k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top)}
      +gi3 = {given.of(own9, Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3, sk9) : Cd0.Given(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws)}
      L.snd(Hp.Spots.same(ps, m, Cd.Filled(m, w, x, xs, zs, ws, top)), Cd.Tidied(y, R.Places{start, lim, z}, Hd.None(), Hp.Eng.max(h), ds, C.Marked(Kp.app(ks, ps), w), us, Hd.After(us, z), Lm.Aim.off(Lm.Aim{f, ps, True{}}), h, Cd.Roots(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), top, Tidy.run(own9, 4n+k, start, lim, o, us, fs, top, Cd.Count(x, xs, zs), a, Cd.Filled(m, w, x, xs, zs, ws, top), hp, Nat.add(Cd.Count(x, xs, zs), top), end1, next, h)), tidies.one(own9, Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3, h, end1, up0, sp0,
        Cd0.rooted.all(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, gi3, hp, top, h, Cd0.placed.all(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), Kp.app(ks, ps), us, Hd.After(us, z), Lm.Aim{f, ps, True{}}, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, gi3, hp, top, h, end1, up0, Me0.order.of(Lm.Aim{f, ps, True{}}, k, y, start, lim, o, z, gp, Kp.app(ks, ps), us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, ht3))), sk9))

def tidies(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +h: Hp.Eng, +end1: Nat, +up: Cd.Given.up(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1), +spared: Me0.Spared(ex, y, a, z, w, start, hp, top), +la: Me0.Lasting(ex, o, G.Most(g)), +ro: Cd.Rooted.all(k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, top), +sk9: All(own9, w)) -> Cd0.Tidied.up(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, hp, top, h, end1):
  tidied.up(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, h, end1, Me0.spared.off(ex, y, a, z, w, start, hp, top, spared), tidies.one(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, ro, sk9), tidies.two(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, la, sk9))

def halted.end(+own9: Gv9.Low, +ex: Lm.Aim, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +halted: Me0.Halted(k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top), +spared: Me0.Spared(ex, y, a, z, w, start, hp, top), +la: Me0.Lasting(ex, o, G.Most(g)), +sk9: All(own9, w)) ->
  Cd0.Finished(own9, y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  Cd0.reserved.end(own9, k, y, R.Places{start, lim, o}, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), ex, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, given.of(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, sk9), f, steps, Rs.Pre{hp, top}, Me0.pre.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), reserved(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted), Me0.order.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted),
    +h => +end1 => +up => +ro => tidies(own9, ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, h, end1, up, spared, la, ro, sk9), Me0.told.of(ex, k, y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, halted, spared), side.of(own9, w, ks, start, Nat.add(Rt.Layout.spare(y), lim), o, sk9))

def collect.stop(+own9: Gv9.Low, +ps: Me0.Spots(), +on: Bool, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gp: Nat, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +f: Nt.Fn,
  +asks: C.Asks(y, Hd.None(), fs, Sp.Tree.count(xs), x, a, zs), +place: Me0.Place(y, start, lim, o, z, gp, ks, us, w, G.Most(g)), +fits: Me0.Fits(y, start, lim, o, z, gp, hp0, l, top0, end, next, new, old, hp, top), +state: C.State(y, Hd.None(), ks, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, new, old, ws, xs, zs),
  +arrays: C.Arrays(m, g, xs, zs, ds), +cp: Sh.Cells(ps), +op: Sm.Spots.out(ps, start, hp, top), +ap: Hp.Spots.apart(ps, w, Rl.Watch.back()), +la: Me0.Lasting(Me0.Aim(y, a, z, top, ps, on), o, G.Most(g)), +sk9: All(own9, w)) ->
  Cd0.Finished(own9, y, R.Places{start, lim, z}, Hd.None(), ks, us, Hd.After(us, z), Me0.Aim(y, a, z, top, ps, on), fs, w, x, m, Sp.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, ws, xs, zs, a, f, ds):
  halted.end(own9, Me0.Aim(y, a, z, top, ps, on), Cl.Steps.of(g), y, start, lim, o, z, gp, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp0, l, top0, end, next, hp, top, f, Cl.steps.of(g), (asks, (place, (fits, (state, (arrays, Cl.much.of(g)))))), ({==}, (cp, (op, ap))), la, sk9)
