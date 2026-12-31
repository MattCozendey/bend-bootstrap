# collector of a lane: the scan
# =============================
#
# The cells ys move, own are the lane's own cells that stay, and ks the shown cells of all lanes, which stay too. A shown cell that no root
# needs may point anywhere, so the lists after the scan speak of js: shown cells that are enough for the roots, and that point to one another only. But all of
# ks have their words after it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_keep.bend as Kp
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_inv.bend as In
import ./gc_look.bend as Lk
import ./gc_scan.bend as Sc
import ./gc_done.bend as Dn
import ./gc_all.bend as Al
import ./lane_regs.bend as Lr
import ./lane_base.bend as Lb
import ./lane_shown.bend as Sh

def Spots() -> Data:
  List<&2, Sp.Spot>

# Places
# ------

# where the cell of n words at a is: Sm.Spots.far for one cell
def Far(+a: Nat, +n: Nat, +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat) -> Data:
  Sp.And(Sp.Alt(Sp.Le(Nat.add(n, a), lo), Sp.Le(hi, a)), Sp.Alt(Sp.Le(Nat.add(n, a), at), Sp.And(Sp.Le(1n, n), Sp.And(Sp.Le(ens, a), {Nt.Nat.fits(a) == True{} : Bool}))))

def far.has(ps: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +a: Nat, +n: Nat, h: Sm.Spots.far(ps, lo, hi, at, ens), g: Sp.Spots.has(ps, a, n)) -> Far(a, n, lo, hi, at, ens):
  match ps h g:
    case Nil{} _ g0:
      match g0:
    case Con{Sp.Spot{+c, +k}, _} Tuple{o, Tuple{p, _}} Inl{Tuple{e, f}}:
      %e : Far(_, n, lo, hi, at, ens)
      %f : Far(c, _, lo, hi, at, ens)
      (o, p)
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, Tuple{_, t}} Inr{g1}:
      far.has(rest, lo, hi, at, ens, a, n, t, g1)

def far.con(+a: Nat, +n: Nat, +rest: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Far(a, n, lo, hi, at, ens), t: Sm.Spots.far(rest, lo, hi, at, ens)) -> Sm.Spots.far(Con{Sp.Spot{a, n}, rest}, lo, hi, at, ens):
  (o, p) = h
  (o, (p, t))

def far.sub(js: Spots(), +ks: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +h: Sm.Spots.far(ks, lo, hi, at, ens), s: Sh.Sub(js, ks)) -> Sm.Spots.far(js, lo, hi, at, ens):
  match js s:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{g, t}:
      far.con(a, n, rest, lo, hi, at, ens, far.has(ks, lo, hi, at, ens, a, n, h, g), far.sub(rest, ks, lo, hi, at, ens, h, t))

def far.app(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, h: Sm.Spots.far(ps, lo, hi, at, ens), g: Sm.Spots.far(qs, lo, hi, at, ens)) -> Sm.Spots.far(Kp.app(ps, qs), lo, hi, at, ens):
  match ps h:
    case Nil{} _:
      g
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{o, Tuple{p, t}}:
      (o, (p, far.app(rest, qs, lo, hi, at, ens, t, g)))

def same.right(ps: Spots(), +qs: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, h: Hp.Spots.same(Kp.app(ps, qs), m, n)) -> Hp.Spots.same(qs, m, n):
  match ps h:
    case Nil{} g:
      g
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, t}:
      same.right(rest, qs, m, n, t)

def keeps.right(+ps: Spots(), +qs: Spots(), +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, k: Hp.Keeps(m, Nil{}, Kp.app(ps, qs), n, Nil{}, Kp.app(ps, qs))) -> Sh.Stays(qs, m, n):
  (_, (sm, (_, (_, bot)))) = k
  (same.right(ps, qs, m, n, sm), bot)

# The run
# -------

def Zone(+lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +old: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m: List<&2, Nt.Wd>) -> In.Zone:
  In.Zone{lo, hi, at, base, ens, ys, old, xs, fl, m}

def Res.mem(r: Nt.Res) -> List<&2, Nt.Wd>:
  match r:
    case Nt.Res.ret{_, s}:
      Sp.State.mem(s)
    case Nt.Res.trap{}:
      Nil{}
    case Nt.Res.wrong{}:
      Nil{}
    case Nt.Res.more{}:
      Nil{}

# the cells that stay are another list, but the run is one, so the memory after it is one
def mem.same(v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +old: Spots(), +old2: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +k: Nat, +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +top: Nat, +m3: List<&2, Nt.Wd>, +top3: Nat,
  a: {Sc.Scan(v, Zone(lo, hi, at, base, ens, ys, old, xs, fl, m), k, at, m, base) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, Zone(lo, hi, at, base, ens, ys, old, xs, fl, m), m2, top)} : Nt.Res},
  b: {Sc.Scan(v, Zone(lo, hi, at, base, ens, ys, old2, xs, fl, m), k, at, m, base) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, Zone(lo, hi, at, base, ens, ys, old2, xs, fl, m), m3, top3)} : Nt.Res}) -> {m3 == m2 : List<&2, Nt.Wd>}:
  match v:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, +end}:
      +v0 = {Lk.Env{hp, lim, full, en, next, g, fs, end} : Lk.Env}
      +z = Zone(lo, hi, at, base, ens, ys, old, xs, fl, m)
      +r = Sc.Scan(v0, z, k, at, m, base)
      Equal.trans(List<&2, Nt.Wd>, m3, Res.mem(r), m2, Equal.sym(List<&2, Nt.Wd>, Res.mem(r), m3, Equal.cong(Nt.Res, List<&2, Nt.Wd>, x => Res.mem(x), r, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v0, z, m3, top3)}, b)),
        Equal.cong(Nt.Res, List<&2, Nt.Wd>, x => Res.mem(x), r, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v0, z, m2, top)}, a))

def Lane.scan(+k: Nat, +v: Lk.Env, +z: In.Zone, +m: List<&2, Nt.Wd>, +top: Nat, +at: Nat, +us: List<&2, Nt.Wd>, +gs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{at}], Lr.State.wide(Lk.Env.state(v, z, m, top), us), gs)

# the run of the lane is that without its own registers us
def lane.run(v: Lk.Env, z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +at: Nat, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>, +base: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs)) ->
  {Lane.scan(k, v, z, m, top, at, us, gs) == Lr.Res.wide(Sc.Scan(v, z, k, at, m, top), us) : Nt.Res}:
  match v z:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _}:
      Lr.same(11n, k, [Nt.Wd.adr{at}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), {==}, y, q, us, placed, Lb.Base.funs(), fs, gs, base, {==})

# How it ends
# -----------

def Scanned(+k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +own: Spots(), +ks: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +gs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Spots(), js => Sp.And(Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m), Sh.Sub(js, ks))), Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top => Hp.Ex(Spots(), ns => Hp.Ex(Sp.Tree, zs =>
    Sp.And({Lane.scan(k, v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m), m, base, at, us, gs) == Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Lk.Env.state(v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m), m2, top), us)} : Nt.Res},
      Sp.And(Dn.Heap.new(Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m), m2, top, ns, zs), Sp.And(Sh.Stays(ks, m, m2), Sp.Le(top, Nat.add(Sp.Tree.words(xs), base)))))))))))

def scanned.of(+k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +own: Spots(), +ks: Spots(), +js: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +some: Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m), Sh.Sub(js, ks))), a: Al.All(v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m), k, m),
  b: Al.All(v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, ks), xs, fl, m), k, m)) -> Scanned(k, v, lo, hi, at, base, ens, ys, own, ks, xs, fl, m, us, gs):
  (+m2, (+top, (+ns, (+zs, (+run, (+new, le)))))) = a
  (+m3, (+top3, (_, (_, (run3, (new3, _)))))) = b
  (_, (_, (_, (_, (_, (_, (_, (keep, _)))))))) = new3
  +z = Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m)
  +e = mem.same(v, lo, hi, at, base, ens, ys, Kp.app(own, js), Kp.app(own, ks), xs, fl, k, m, m2, top, m3, top3, run, run3)
  (js, (some, (m2, (top, (ns, (zs, (Equal.trans(Nt.Res, Lane.scan(k, v, z, m, base, at, us, gs), Lr.Res.wide(Sc.Scan(v, z, k, at, m, base), us), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Lk.Env.state(v, z, m2, top), us)}, lane.run(v, z, k, m, base, at, y, q, us, placed, gs, funs),
      Equal.cong(Nt.Res, Nt.Res, r => Lr.Res.wide(r, us), Sc.Scan(v, z, k, at, m, base), Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top)}, run)),
    (new, ((%e : Sh.Stays(ks, m, _); keeps.right(own, ks, m, m3, keep) : Sh.Stays(ks, m, m2)), le)))))))))

def scan.go(+k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +own: Spots(), +ks: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +fv: Lk.Env.fine(v), +four: Sp.Le(4n, lo), +fit: Sp.Spots.fit(ys, lo, hi), +ha: Sp.Le(hi, at), +ab: Sp.Le(at, base), +fo: Sm.Spots.far(own, lo, hi, at, ens), +fk: Sm.Spots.far(ks, lo, hi, at, ens), +ck: Sh.Cells(ks),
  +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +eb: {Nat.add(Sp.Tree.count(xs), at) == base : Nat}, +hx: Sh.Sees.list(xs, m, ys, own, ks, at), +room: Sp.Le(Nat.add(Mk.Size(ys), base), ens), +fuel: Sp.And(Sp.Le(ens, Lk.Env.end(v)), Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, at))), r: Sh.Reached(xs, m, ys, own, ks, Sp.At.list{at})) ->
  Scanned(k, v, lo, hi, at, base, ens, ys, own, ks, xs, fl, m, us, gs):
  (+js, (+cj, (+cl, (+sj, +hj)))) = r
  scanned.of(k, v, lo, hi, at, base, ens, ys, own, ks, js, xs, fl, m, y, q, us, placed, gs, funs, (cj, (cl, sj)),
    Al.scan.all(k, v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, fl, m), m, fv, (four, (fit, ((ha, far.app(own, js, lo, hi, at, ens, fo, far.sub(js, ks, lo, hi, at, ens, fk, sj))), ab))), ((wf, {==}), (eb, (Sh.sees.gc(xs, m, ys, own, js, cj, Sp.At.list{at}, hj), room))), fuel),
    Al.scan.all(k, v, Zone(lo, hi, at, base, ens, ys, Kp.app(own, ks), xs, fl, m), m, fv, (four, (fit, ((ha, far.app(own, ks, lo, hi, at, ens, fo, fk)), ab))), ((wf, {==}), (eb, (Sh.sees.gc(xs, m, ys, own, ks, ck, Sp.At.list{at}, hx), room))), fuel))

# LEMMA: the scan of a lane
def scan.lane(+k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Spots(), +own: Spots(), +ks: Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +fv: Lk.Env.fine(v), +four: Sp.Le(4n, lo), +fit: Sp.Spots.fit(ys, lo, hi), +ha: Sp.Le(hi, at), +ab: Sp.Le(at, base), +fo: Sm.Spots.far(own, lo, hi, at, ens), +fk: Sm.Spots.far(ks, lo, hi, at, ens), +ck: Sh.Cells(ks),
  +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +eb: {Nat.add(Sp.Tree.count(xs), at) == base : Nat}, +hx: Sh.Sees.list(xs, m, ys, own, ks, at), +room: Sp.Le(Nat.add(Mk.Size(ys), base), ens), +fuel: Sp.And(Sp.Le(ens, Lk.Env.end(v)), Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, at)))) ->
  Scanned(k, v, lo, hi, at, base, ens, ys, own, ks, xs, fl, m, us, gs):
  scan.go(k, v, lo, hi, at, base, ens, ys, own, ks, xs, fl, m, y, q, us, placed, gs, funs, fv, four, fit, ha, ab, fo, fk, ck, wf, eb, hx, room, fuel, Sh.reach(xs, m, ys, own, ks, Sp.At.list{at}, hx))
