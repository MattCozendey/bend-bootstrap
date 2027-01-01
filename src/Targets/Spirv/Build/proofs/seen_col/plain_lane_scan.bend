# lane_scan.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_scan.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_inv.bend as In
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./plain_lane_regs.bend as Lr0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_base.bend as Lb
import ../../../../../Compiler/Runtime/proofs/gc_done.bend as Dn
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ./plain_gc_all.bend as Al0
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm

def mem.same(+own9: Gv9.Low, v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Me0.Spots(), +old: Me0.Spots(), +old2: Me0.Spots(), +xs: Sp.Tree, +k: Nat, +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +top: Nat, +m3: List<&2, Nt.Wd>, +top3: Nat,
  a: {Al0.Scan(own9, v, Me0.Zone(lo, hi, at, base, ens, ys, old, xs, m), k, at, m, base) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, Me0.Zone(lo, hi, at, base, ens, ys, old, xs, m), m2, top)} : Nt.Res},
  b: {Al0.Scan(own9, v, Me0.Zone(lo, hi, at, base, ens, ys, old2, xs, m), k, at, m, base) == Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, Me0.Zone(lo, hi, at, base, ens, ys, old2, xs, m), m3, top3)} : Nt.Res}) -> {m3 == m2 : List<&2, Nt.Wd>}:
  match v:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, +end}:
      +v0 = {Lk.Env{hp, lim, full, en, next, g, fs, end} : Lk.Env}
      +z = Me0.Zone(lo, hi, at, base, ens, ys, old, xs, m)
      +r = Al0.Scan(own9, v0, z, k, at, m, base)
      Equal.trans(List<&2, Nt.Wd>, m3, Me0.Res.mem(r), m2, Equal.sym(List<&2, Nt.Wd>, Me0.Res.mem(r), m3, Equal.cong(Nt.Res, List<&2, Nt.Wd>, x => Me0.Res.mem(x), r, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v0, z, m3, top3)}, b)),
        Equal.cong(Nt.Res, List<&2, Nt.Wd>, x => Me0.Res.mem(x), r, Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v0, z, m2, top)}, a))

def Lane.scan(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +z: In.Zone, +m: List<&2, Nt.Wd>, +top: Nat, +at: Nat, +us: List<&2, Nt.Wd>, +gs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{at}], Lr.State.wide(Lk.Env.state(v, z, m, top), us), gs)

def lane.run(+own9: Gv9.Low, v: Lk.Env, z: In.Zone, +k: Nat, +m: List<&2, Nt.Wd>, +top: Nat, +at: Nat, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>, +base: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs)) ->
  {Lane.scan(own9, k, v, z, m, top, at, us, gs) == Lr.Res.wide(Al0.Scan(own9, v, z, k, at, m, top), us) : Nt.Res}:
  match v z:
    case Lk.Env{+hp, +lim, +full, +en, +next, +g, +fs, +end} In.Zone{+lo, +hi, _, _, _, _, _, _, _, _}:
      Lr0.same(own9, 11n, k, [Nt.Wd.adr{at}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), {==}, y, q, us, placed, Lb.Base.funs(), fs, gs, base, {==})

def Scanned(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Me0.Spots(), +own: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +gs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Me0.Spots(), js => Sp.And(Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m), Sh.Sub(js, ks))), Hp.Ex(List<&2, Nt.Wd>, m2 => Hp.Ex(Nat, top => Hp.Ex(Me0.Spots(), ns => Hp.Ex(Sp.Tree, zs =>
    Sp.And({Lane.scan(own9, k, v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m), m, base, at, us, gs) == Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Lk.Env.state(v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m), m2, top), us)} : Nt.Res},
      Sp.And(Dn.Heap.new(Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m), m2, top, ns, zs), Sp.And(Sh.Stays(ks, m, m2), Sp.Le(top, Nat.add(Sp.Tree.words(xs), base)))))))))))

def scanned.of(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Me0.Spots(), +own: Me0.Spots(), +ks: Me0.Spots(), +js: Me0.Spots(), +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +some: Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m), Sh.Sub(js, ks))), a: Al0.All(own9, v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m), k, m),
  b: Al0.All(own9, v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, ks), xs, m), k, m)) -> Scanned(own9, k, v, lo, hi, at, base, ens, ys, own, ks, xs, m, us, gs):
  (+m2, (+top, (+ns, (+zs, (+run, (+new, le)))))) = a
  (+m3, (+top3, (_, (_, (run3, (new3, _)))))) = b
  (_, (_, (_, (_, (_, (_, (_, (keep, _)))))))) = new3
  +z = Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m)
  +e = mem.same(own9, v, lo, hi, at, base, ens, ys, Kp.app(own, js), Kp.app(own, ks), xs, k, m, m2, top, m3, top3, run, run3)
  (js, (some, (m2, (top, (ns, (zs, (Equal.trans(Nt.Res, Lane.scan(own9, k, v, z, m, base, at, us, gs), Lr.Res.wide(Al0.Scan(own9, v, z, k, at, m, base), us), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Lk.Env.state(v, z, m2, top), us)}, lane.run(own9, v, z, k, m, base, at, y, q, us, placed, gs, funs),
      Equal.cong(Nt.Res, Nt.Res, r => Lr.Res.wide(r, us), Al0.Scan(own9, v, z, k, at, m, base), Nt.Res.ret{Nt.Wd.num{0n}, Lk.Env.state(v, z, m2, top)}, run)),
    (new, ((%e : Sh.Stays(ks, m, _); Me0.keeps.right(own, ks, m, m3, keep) : Sh.Stays(ks, m, m2)), le)))))))))

def scan.go(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Me0.Spots(), +own: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +fv: Lk.Env.fine(v), +four: Sp.Le(Gv9.Lo(own9), lo), +fit: Sp.Spots.fit(ys, lo, hi), +ha: Sp.Le(hi, at), +ab: Sp.Le(at, base), +fo: Sm.Spots.far(own, lo, hi, at, ens), +fk: Sm.Spots.far(ks, lo, hi, at, ens), +ck: Sh.Cells(ks),
  +eb: {Nat.add(Sp.Tree.count(xs), at) == base : Nat}, +hx: Sh.Sees.list(xs, m, ys, own, ks, at), +room: Sp.Le(Nat.add(Mk.Size(ys), base), ens), +fuel: Sp.And(Sp.Le(ens, Lk.Env.end(v)), Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, at))), r: Sh.Reached(xs, m, ys, own, ks, Sp.At.list{at}), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, lo, hi, at)) ->
  Scanned(own9, k, v, lo, hi, at, base, ens, ys, own, ks, xs, m, us, gs):
  (+js, (+cj, (+cl, (+sj, +hj)))) = r
  scanned.of(own9, k, v, lo, hi, at, base, ens, ys, own, ks, js, xs, m, y, q, us, placed, gs, funs, (cj, (cl, sj)),
    Al0.scan.all(own9, k, v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, js), xs, m), m, fv, ((four, Gv9.two(own9, lo, four)), (fit, ((ha, Me0.far.app(own, js, lo, hi, at, ens, fo, Me0.far.sub(js, ks, lo, hi, at, ens, fk, sj))), ab))), ((Lws.refl(m, 2n, {==}), {==}), (eb, (Sh.sees.gc(xs, m, ys, own, js, cj, Sp.At.list{at}, hj), room))), fuel, Gv9.far.kin(Gv9.Low.shut(own9), ks, 0n, lo, hi, at, lo, hi, at, ens, K.le.refl(lo), K.le.refl(hi), K.le.refl(at), fk, sk9)),
    Al0.scan.all(own9, k, v, Me0.Zone(lo, hi, at, base, ens, ys, Kp.app(own, ks), xs, m), m, fv, ((four, Gv9.two(own9, lo, four)), (fit, ((ha, Me0.far.app(own, ks, lo, hi, at, ens, fo, fk)), ab))), ((Lws.refl(m, 2n, {==}), {==}), (eb, (Sh.sees.gc(xs, m, ys, own, ks, ck, Sp.At.list{at}, hx), room))), fuel, Gv9.far.kin(Gv9.Low.shut(own9), ks, 0n, lo, hi, at, lo, hi, at, ens, K.le.refl(lo), K.le.refl(hi), K.le.refl(at), fk, sk9)))

def scan.lane(+own9: Gv9.Low, +k: Nat, +v: Lk.Env, +lo: Nat, +hi: Nat, +at: Nat, +base: Nat, +ens: Nat, +ys: Me0.Spots(), +own: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +y: Rt.Layout, +q: Lr.Places, +us: List<&2, Nt.Wd>, +placed: Lr.Placed(us, q), +gs: List<&2, Nt.Fun>,
  +funs: Lr.Entries(Lb.Base.funs(), y, q, Lb.Base.funs(), Lk.Env.fs(v), gs), +fv: Lk.Env.fine(v), +four: Sp.Le(Gv9.Lo(own9), lo), +fit: Sp.Spots.fit(ys, lo, hi), +ha: Sp.Le(hi, at), +ab: Sp.Le(at, base), +fo: Sm.Spots.far(own, lo, hi, at, ens), +fk: Sm.Spots.far(ks, lo, hi, at, ens), +ck: Sh.Cells(ks),
  +eb: {Nat.add(Sp.Tree.count(xs), at) == base : Nat}, +hx: Sh.Sees.list(xs, m, ys, own, ks, at), +room: Sp.Le(Nat.add(Mk.Size(ys), base), ens), +fuel: Sp.And(Sp.Le(ens, Lk.Env.end(v)), Sp.Le(2n+Nat.add(hi, ens), Nat.add(k, at))), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, lo, hi, at)) ->
  Scanned(own9, k, v, lo, hi, at, base, ens, ys, own, ks, xs, m, us, gs):
  scan.go(own9, k, v, lo, hi, at, base, ens, ys, own, ks, xs, m, y, q, us, placed, gs, funs, fv, four, fit, ha, ab, fo, fk, ck, eb, hx, room, fuel, Sh.reach(xs, m, ys, own, ks, Sp.At.list{at}, hx), sk9)
