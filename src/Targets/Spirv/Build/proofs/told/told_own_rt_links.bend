# rt_links.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/rt_links.bend as MeTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rt_links.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_heap.bend as OwTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh

def Linked(+own9: Ow.Own, +x: Ss.Fix, +need: Nat, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc}:
      Gc.And(SsQTz.Here.live(own9, x, Ss.Here{mc, rc, gc, nc, oc}), Gc.And(MeTz.Cells.after(own9, Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}),
        Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), Gc.Le(Nat.add(need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))),
          Gc.And(Gc.And(Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), Ow.Holds(own9, Re.Tree.of(v), mc, nc, oc, t)), MeTz.Links(own9, v, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc))))))

def Link.made(+own9: Ow.Own, +x: Ss.Fix, +need: Nat, +h: Ss.Here, +c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, t2 => Hp.Ex(Ss.Here, c2 => Gc.And({Nt.State.cell(SsQ.Here.state(own9, c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, SsQ.Here.state(own9, c2)} : Nt.Made}, Linked(own9, x, need, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, u, rest}, t2))))

def link.new(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +need: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: OwTz.Live(own9, y, q, max, r, g, new, old),
  +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +keeps: Ow.Keeps(own9, m, new, old, mc, nc, oc), +eg: {gc == g : Hp.Eng}, +b: Nat, +er: {rc == Hp.Regs.at(r, b) : Gc.Regs},
  +low: Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), +nd: Gc.Le(Nat.add(2n+need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)),
  +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hv: Ow.Holds(own9, Re.Tree.of(u), mc, new, old, v), +wr: Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +links: MeTz.Links(own9, rest, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +tree: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  +fl: Ow.Flats(own9, mc, max), made: OwTz.Cell.made(own9, y, q, max, mc, rc, gc, nc, oc, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) ->
  Link.made(own9, Ss.Fix{y, q, max, st, ps}, need, Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, u, rest, v, t):
  (e, (live2, (+keeps2, holds2))) = made
  +a = Gc.Regs.hp(rc)
  +ws = {[v, t] : List<&2, Nt.Wd>}
  +pq = {Nt.Cell.pair{Bk.Quan.Q1{}} : Nt.Cell}
  +d = Nt.Cell.is_data(pq, ws)
  +m2 = Nt.Mem.put(ws, mc, a)
  +small = Ow.small(own9, y, rc)
  +n2 = Hp.New.add(small, Gc.Spot{a, 2n}, nc)
  +o2 = Hp.Old.add(small, Gc.Spot{a, 2n}, oc)
  +r2 = Hp.Regs.at(rc, 2n+a)
  +hp2 = Rk.at.hp(rc, 2n+a)
  +two = Me9.two.le(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd)
  +pt = OwTz.put(own9, y, layout, q, max, r, g, new, old, live0, mc, ws, a, low, K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room))
  +low4 = L.fst(Gc.Le(4n, a), Ow.Keeps(own9, mc, new, old, m2, new, old), pt)
  +own = L.snd(Gc.Le(4n, a), Ow.Keeps(own9, mc, new, old, m2, new, old), pt)
  +up = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(a, _); Me9.le.two(a)) : Gc.Le(a, Gc.Regs.hp(r2))}
  +high = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(2n+a, _); K.le.refl(2n+a)) : Gc.Le(2n+a, Gc.Regs.hp(r2))}
  (Nt.Wd.ptr{pq, d, a, True{}}, (Ss.Here{m2, r2, gc, n2, o2}, (e, (ShQTz.made.live(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, ws, live2, Ow.flats.next(own9, mc, nc, oc, m2, n2, o2, max, keeps2, fl, Ah.flats.put(ws, mc, a, max, low4, Ow.flats.arr(own9, mc, max, fl)))),
    ((Ow.keeps.trans(own9, m, new, old, mc, nc, oc, m2, n2, o2, keeps, keeps2), (eg, (2n+a, ((%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), er) : {Hp.Regs.at(_, 2n+a) == Hp.Regs.at(r, 2n+a) : Gc.Regs}; Rk.at.twice(r, b, 2n+a) : {r2 == Hp.Regs.at(r, 2n+a) : Gc.Regs}), two)))),
      ((K.le.trans(Gc.Regs.hp(r), a, Gc.Regs.hp(r2), low, up), (%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(Nat.add(need, _), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))); Me9.two.need(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd))),
        ((Me9.wrote.more(m, mc, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, wr, low, high, up), (%tree : Ow.Holds(own9, _, m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}); holds2 : Ow.Holds(own9, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}))),
          (d, (a, (v, (t, ({==}, (Hp.put.words(ws, mc, a), ((low, high),
            (Ow.keep(own9, Re.Tree.of(u), mc, new, old, m2, new, old, own, v, hv), MeTz.links.put(own9, rest, t, mc, new, old, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, Inl{K.le.refl(a)}, up, own, links))))))))))))))))

def link.step(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +need: Nat, h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Me9.Split.fits(x, h), c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +ln: Linked(own9, x, 2n+need, h, c, rest, t), +hv: MeTz.Old.holds(own9, h, c, Re.Tree.of(u), v),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Link.made(own9, x, need, h, c, u, rest, v, t):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+live, Tuple{Tuple{+keeps, Tuple{eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{low, +nd}, Tuple{Tuple{wr, +ht}, links}}}}:
      +hf = Ow.keep(own9, Re.Tree.of(u), mc, new, old, mc, nc, oc, MeTz.keeps.wide(own9, m, new, old, mc, nc, oc, keeps), v, hv)
      +k = {Ss.Here{mc, rc, gc, nc, oc} : Ss.Here}
      link.new(own9, y, layout, q, max, st, ps, need, m, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live0), mc, rc, gc, nc, oc, keeps, eg, b, er, low, nd, room, u, rest, v, t, hv, wr, links,
        Me9.pair.tree(u, rest, v, t, MeTz.data.of(own9, k, u, v, hf, t1, g1), MeTz.data.of(own9, k, rest, t, ht, t2, g2)),
        ShQTz.live.flats(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, live), OwTz.cell(own9, y, layout, q, max, mc, rc, gc, nc, oc, ShQTz.live.out(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, live), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), (hf, (ht, Unit{})), Unit{}, {==}, Me9.link.room(y, need, Gc.Regs.hp(r), rc, r, b, er, nd, room)))

def link.none(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQTz.Here.live(own9, x, h)) -> Linked(own9, x, Fl.Split.room(), h, h, Fl.Val.lab{Pg.Program.name.unit()}, Nt.Wd.lab{Pg.Program.name.unit()}):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (live, ((Ow.keeps.refl(own9, m, new, old), ({==}, (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.trans(Gc.Regs.hp(r), Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), K.le.refl(Gc.Regs.hp(r)), L.lin([Gc.Regs.hp(r)], L.V{0n}, L.P{L.C{Nu.n32()}, L.V{0n}}, Nil{}, Unit{}, {==})))))), ((K.le.refl(Gc.Regs.hp(r)), K.le.refl(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))), ((Me9.wrote.none(m, Gc.Regs.hp(r), Gc.Regs.hp(r)), Ow.leaf.holds(own9, Nt.Wd.lab{Pg.Program.name.unit()}, m, new, old, {==})), {==}))))
