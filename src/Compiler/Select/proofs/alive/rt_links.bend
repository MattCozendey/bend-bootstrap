# rt_links.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../rt_links.bend as Me9
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Book/impl.bend as Bk
import ./sim_heap.bend as ShQ
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk
import ../../../Flow/spec.bend as Fs
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../../../Runtime/proofs/arr_alive.bend as Aa
import ../../../../Shared/proofs/nums.bend as Nu
import ../sim_heap.bend as Sh
import ../../../../Program/impl.bend as Pg
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ./rt_kit.bend as RkQ

def Linked(+x: Ss.Fix, +need: Nat, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc}:
      Gc.And(SsQ.Here.live(x, Ss.Here{mc, rc, gc, nc, oc}), Gc.And(Me9.Cells.after(Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}),
        Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), Gc.Le(Nat.add(need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))),
          Gc.And(Gc.And(Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), Ah.Holds(Re.Tree.of(v), mc, nc, oc, t)), Me9.Links(v, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc))))))

def Link.made(+x: Ss.Fix, +need: Nat, +h: Ss.Here, +c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, t2 => Hp.Ex(Ss.Here, c2 => Gc.And({Nt.State.cell(Ss.Here.state(c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, Ss.Here.state(c2)} : Nt.Made}, Linked(x, need, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, u, rest}, t2))))

def link.new(+y: Rt.Layout, +layout: Al.Fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +need: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Al.Alive(y, q, max, r, g, new, old),
  +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +keeps: Ah.Keeps(m, new, old, mc, nc, oc), +eg: {gc == g : Hp.Eng}, +b: Nat, +er: {rc == Hp.Regs.at(r, b) : Gc.Regs},
  +low: Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), +nd: Gc.Le(Nat.add(2n+need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)),
  +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hv: Ah.Holds(Re.Tree.of(u), mc, new, old, v), +wr: Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +links: Me9.Links(rest, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +tree: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  +fl: Ah.Flats(mc, max), made: Aa.Cell.made(y, q, max, mc, rc, gc, nc, oc, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) ->
  Link.made(Ss.Fix{y, q, max, st, ps}, need, Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, u, rest, v, t):
  (e, (live2, (keeps2, holds2))) = made
  +a = Gc.Regs.hp(rc)
  +ws = {[v, t] : List<&2, Nt.Wd>}
  +pq = {Nt.Cell.pair{Bk.Quan.Q1{}} : Nt.Cell}
  +d = Nt.Cell.is_data(pq, ws)
  +m2 = Nt.Mem.put(ws, mc, a)
  +small = Hp.Regs.is_small(y, rc)
  +n2 = Hp.New.add(small, Gc.Spot{a, 2n}, nc)
  +o2 = Hp.Old.add(small, Gc.Spot{a, 2n}, oc)
  +r2 = Hp.Regs.at(rc, 2n+a)
  +hp2 = Rk.at.hp(rc, 2n+a)
  +two = Me9.two.le(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd)
  +fit = Al.fit(y, q, max, r, g, new, old, live0)
  +ap = Al.apart.hp(y, Al.Top(g), layout, r, new, old, fit, a, 2n, low, K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room))
  +ap2 = L.snd(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap)
  +own = Ah.put(mc, new, old, ws, a, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap), L.fst(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n), ap2), L.snd(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n), ap2))
  +up = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(a, _); Me9.le.two(a)) : Gc.Le(a, Gc.Regs.hp(r2))}
  +high = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(2n+a, _); K.le.refl(2n+a)) : Gc.Le(2n+a, Gc.Regs.hp(r2))}
  (Nt.Wd.ptr{pq, d, a, True{}}, (Ss.Here{m2, r2, gc, n2, o2}, (e, (ShQ.made.live(y, q, max, st, ps, mc, rc, gc, nc, oc, ws, live2, Ah.flats.put(ws, mc, a, max, L.fst(Gc.Le(4n, a), Gc.And(Hp.Spots.apart(new, a, 2n), Hp.Spots.apart(old, a, 2n)), ap), fl)),
    ((Ah.keeps.trans(m, new, old, mc, nc, oc, m2, n2, o2, keeps, keeps2), (eg, (2n+a, ((%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), er) : {Hp.Regs.at(_, 2n+a) == Hp.Regs.at(r, 2n+a) : Gc.Regs}; Rk.at.twice(r, b, 2n+a) : {r2 == Hp.Regs.at(r, 2n+a) : Gc.Regs}), two)))),
      ((K.le.trans(Gc.Regs.hp(r), a, Gc.Regs.hp(r2), low, up), (%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(Nat.add(need, _), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))); Me9.two.need(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd))),
        ((Me9.wrote.more(m, mc, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, wr, low, high, up), (%tree : Ah.Holds(_, m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}); holds2 : Ah.Holds(Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}))),
          (d, (a, (v, (t, ({==}, (Hp.put.words(ws, mc, a), ((low, high),
            (Ah.keep(Re.Tree.of(u), mc, new, old, m2, new, old, own, v, hv), Me9.links.put(rest, t, mc, new, old, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, Inl{K.le.refl(a)}, up, own, links))))))))))))))))

def link.step(x: Ss.Fix, +fine: SsQ.Fix.fine(x), +need: Nat, h: Ss.Here, +live0: SsQ.Here.live(x, h), +room: Me9.Split.fits(x, h), c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +ln: Linked(x, 2n+need, h, c, rest, t), +hv: Me9.Old.holds(h, c, Re.Tree.of(u), v),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Link.made(x, need, h, c, u, rest, v, t):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+live, Tuple{Tuple{+keeps, Tuple{eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{low, +nd}, Tuple{Tuple{wr, +ht}, links}}}}:
      +hf = Ah.keep(Re.Tree.of(u), mc, new, old, mc, nc, oc, Me9.keeps.wide(m, new, old, mc, nc, oc, keeps), v, hv)
      +k = {Ss.Here{mc, rc, gc, nc, oc} : Ss.Here}
      link.new(y, layout, q, max, st, ps, need, m, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live0), mc, rc, gc, nc, oc, keeps, eg, b, er, low, nd, room, u, rest, v, t, hv, wr, links,
        Me9.pair.tree(u, rest, v, t, Me9.data.of(k, u, v, hf, t1, g1), Me9.data.of(k, rest, t, ht, t2, g2)),
        ShQ.live.flats(y, q, max, st, ps, mc, rc, gc, nc, oc, live), Aa.cell(y, layout, q, max, mc, rc, gc, nc, oc, ShQ.live.out(y, q, max, st, ps, mc, rc, gc, nc, oc, live), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), (hf, (ht, Unit{})), {==}, Me9.link.room(y, need, Gc.Regs.hp(r), rc, r, b, er, nd, room)))

def link.none(x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(x, h)) -> Linked(x, Fl.Split.room(), h, h, Fl.Val.lab{Pg.Program.name.unit()}, Nt.Wd.lab{Pg.Program.name.unit()}):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (live, ((Ah.keeps.refl(m, new, old), ({==}, (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.trans(Gc.Regs.hp(r), Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), K.le.refl(Gc.Regs.hp(r)), L.lin([Gc.Regs.hp(r)], L.V{0n}, L.P{L.C{Nu.n32()}, L.V{0n}}, Nil{}, Unit{}, {==})))))), ((K.le.refl(Gc.Regs.hp(r)), K.le.refl(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))), ((Me9.wrote.none(m, Gc.Regs.hp(r), Gc.Regs.hp(r)), Inl{({==}, {==})}), {==}))))
