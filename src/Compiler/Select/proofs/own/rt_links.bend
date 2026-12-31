# rt_links.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../Book/impl.bend as Bk
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../../impl.bend as Sl
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../rt_links.bend as Me9
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ../sim_spec.bend as Ss
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ./sim_heap.bend as ShQ
import ../../../Flow/spec.bend as Fs
import ../rt_kit.bend as Rk
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Program/impl.bend as Pg
import ../sim_heap.bend as Sh
import ./sim_pt.bend as SpQ
import ./sim_atoms.bend as SaQ
import ./rt_kit.bend as RkQ

def Links(+own9: Ow.Own, v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat) -> Data:
  match v:
    case Fl.Val.tup{_, +a, +b}:
      Hp.Ex(Bool, d => Hp.Ex(Nat, j => Hp.Ex(Nt.Wd, wa => Hp.Ex(Nt.Wd, wb => Gc.And({t == Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, d, j, True{}} : Nt.Wd},
        Gc.And({Hp.Mem.words(2n, m, j) == [wa, wb] : List<&2, Nt.Wd>}, Gc.And(Gc.And(Gc.Le(lo, j), Gc.Le(2n+j, hi)), Gc.And(Ow.Holds(own9, Re.Tree.of(a), m, new, old, wa), Links(own9, b, wb, m, new, old, lo, hi)))))))))
    case v0:
      {t == Sl.Wd.of(v0) : Nt.Wd}

def links.put(+own9: Ow.Own, v: Fl.Val, +t: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +lo: Nat, +hi: Nat, +hi2: Nat, +vs: List<&2, Nt.Wd>, +a: Nat, +far: Me9.Far(vs, a, lo, hi), +up: Gc.Le(hi, hi2),
  +keeps: Ow.Keeps(own9, m, new, old, Nt.Mem.put(vs, m, a), new, old), h: Links(own9, v, t, m, new, old, lo, hi)) -> Links(own9, v, t, Nt.Mem.put(vs, m, a), new, old, lo, hi2):
  match v h:
    case Fl.Val.tup{_, +c, +b} Tuple{d, Tuple{+j, Tuple{+wa, Tuple{+wb, Tuple{e, Tuple{w, Tuple{+range, Tuple{+ha, more}}}}}}}}:
      +low = L.fst(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)
      +high = L.snd(Gc.Le(lo, j), Gc.Le(2n+j, hi), range)
      (d, (j, (wa, (wb, (e, (Equal.trans(List<&2, Nt.Wd>, Hp.Mem.words(2n, Nt.Mem.put(vs, m, a), j), Hp.Mem.words(2n, m, j), [wa, wb], Me9.far.words(vs, m, a, lo, hi, j, far, low, high), w),
        ((low, K.le.trans(2n+j, hi, hi2, high, up)), (Ow.keep(own9, Re.Tree.of(c), m, new, old, Nt.Mem.put(vs, m, a), new, old, keeps, wa, ha), links.put(own9, b, wb, m, new, old, lo, hi, hi2, vs, a, far, up, keeps, more)))))))))
    case Fl.Val.lab{_} g:
      g
    case Fl.Val.rfl{} g:
      g
    case Fl.Val.opq{} g:
      g
    case Fl.Val.ctor{_, _} g:
      g
    case Fl.Val.nat{_} g:
      g
    case Fl.Val.u32{_} g:
      g
    case Fl.Val.word{_, _} g:
      g
    case Fl.Val.odd{_} g:
      g
    case Fl.Val.fun{_, _} g:
      g
    case Fl.Val.exp{_, _} g:
      g
    case Fl.Val.nil{} g:
      g
    case Fl.Val.con{_, _} g:
      g

def keeps.narrow(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, h: Ow.Keeps(own9, m, new, old, n, new2, old2)) -> Ow.Keeps(own9, m, new, old, n, new, old):
  Ow.narrow(own9, m, new, old, n, new2, old2, h)

def keeps.wide(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, h: Ow.Keeps(own9, m, new, old, n, new2, old2)) -> Ow.Keeps(own9, n, new, old, n, new2, old2):
  Ow.wide(own9, m, new, old, n, new2, old2, h)

def Old.holds(+own9: Ow.Own, h: Ss.Here, c: Ss.Here, +z: Gc.Tree, +w: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{_, _, _, +new, +old} Ss.Here{+m, _, _, _, _}:
      Ow.Holds(own9, z, m, new, old, w)

def Cells.after(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      Gc.And(Ow.Keeps(own9, m, new, old, n, new2, old2), Gc.And({i == g : Hp.Eng}, Hp.Ex(Nat, b => Gc.And({s == Hp.Regs.at(r, b) : Gc.Regs}, Gc.Le(b, Nat.add(a, Gc.Regs.hp(r)))))))

def cells.after(+own9: Ow.Own, -a: Nat, h: Ss.Here, k: Ss.Here, c: Cells.after(own9, a, h, k)) -> SsQ.Here.after(own9, a, h, k):
  match h k c:
    case Ss.Here{_, _, +g, _, _} Ss.Here{_, _, +i, _, _} Tuple{keeps, Tuple{e, more}}:
      (keeps, ((%e : Ah.Asked(_, i); Ah.asked.refl(i)), more))

def Linked(+own9: Ow.Own, +x: Ss.Fix, +need: Nat, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd) -> Data:
  match h c:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc}:
      Gc.And(SsQ.Here.live(own9, x, Ss.Here{mc, rc, gc, nc, oc}), Gc.And(Cells.after(own9, Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}),
        Gc.And(Gc.And(Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), Gc.Le(Nat.add(need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))),
          Gc.And(Gc.And(Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), Ow.Holds(own9, Re.Tree.of(v), mc, nc, oc, t)), Links(own9, v, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc))))))

def Link.made(+own9: Ow.Own, +x: Ss.Fix, +need: Nat, +h: Ss.Here, +c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, t2 => Hp.Ex(Ss.Here, c2 => Gc.And({Nt.State.cell(SsQ.Here.state(own9, c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, SsQ.Here.state(own9, c2)} : Nt.Made}, Linked(own9, x, need, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, u, rest}, t2))))

def data.of(+own9: Ow.Own, +h: Ss.Here, +u: Fl.Val, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(u), w), +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{}))) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}:
  Me9.data.at(u, w, term, good, SvQ.tree.word(own9, Re.Tree.of(u), h, w, Sp.tree.value(u), holds))

def link.new(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +need: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old),
  +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +keeps: Ow.Keeps(own9, m, new, old, mc, nc, oc), +eg: {gc == g : Hp.Eng}, +b: Nat, +er: {rc == Hp.Regs.at(r, b) : Gc.Regs},
  +low: Gc.Le(Gc.Regs.hp(r), Gc.Regs.hp(rc)), +nd: Gc.Le(Nat.add(2n+need, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))), +room: Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)),
  +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hv: Ow.Holds(own9, Re.Tree.of(u), mc, new, old, v), +wr: Me9.Wrote(m, mc, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +links: Links(own9, rest, t, mc, new, old, Gc.Regs.hp(r), Gc.Regs.hp(rc)), +tree: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  +fl: Ow.Flats(own9, mc, max), made: Ow.Cell.made(own9, y, q, max, mc, rc, gc, nc, oc, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) ->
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
  +pt = Ow.put(own9, y, layout, q, max, r, g, new, old, live0, mc, ws, a, low, K.le.trans(2n+a, Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), two, room))
  +low4 = L.fst(Gc.Le(4n, a), Ow.Keeps(own9, mc, new, old, m2, new, old), pt)
  +own = L.snd(Gc.Le(4n, a), Ow.Keeps(own9, mc, new, old, m2, new, old), pt)
  +up = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(a, _); Me9.le.two(a)) : Gc.Le(a, Gc.Regs.hp(r2))}
  +high = {(%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(2n+a, _); K.le.refl(2n+a)) : Gc.Le(2n+a, Gc.Regs.hp(r2))}
  (Nt.Wd.ptr{pq, d, a, True{}}, (Ss.Here{m2, r2, gc, n2, o2}, (e, (ShQ.made.live(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, ws, live2, Ow.flats.next(own9, mc, nc, oc, m2, n2, o2, max, keeps2, fl, Ah.flats.put(ws, mc, a, max, low4, Ow.flats.arr(own9, mc, max, fl)))),
    ((Ow.keeps.trans(own9, m, new, old, mc, nc, oc, m2, n2, o2, keeps, keeps2), (eg, (2n+a, ((%Equal.sym(Gc.Regs, rc, Hp.Regs.at(r, b), er) : {Hp.Regs.at(_, 2n+a) == Hp.Regs.at(r, 2n+a) : Gc.Regs}; Rk.at.twice(r, b, 2n+a) : {r2 == Hp.Regs.at(r, 2n+a) : Gc.Regs}), two)))),
      ((K.le.trans(Gc.Regs.hp(r), a, Gc.Regs.hp(r2), low, up), (%Equal.sym(Nat, Gc.Regs.hp(r2), 2n+a, hp2) : Gc.Le(Nat.add(need, _), Nat.add(Fl.Split.room(), Gc.Regs.hp(r))); Me9.two.need(need, Fl.Split.room(), Gc.Regs.hp(r), a, nd))),
        ((Me9.wrote.more(m, mc, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, wr, low, high, up), (%tree : Ow.Holds(own9, _, m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}); holds2 : Ow.Holds(own9, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), m2, n2, o2, Nt.Wd.ptr{pq, d, a, True{}}))),
          (d, (a, (v, (t, ({==}, (Hp.put.words(ws, mc, a), ((low, high),
            (Ow.keep(own9, Re.Tree.of(u), mc, new, old, m2, new, old, own, v, hv), links.put(own9, rest, t, mc, new, old, Gc.Regs.hp(r), a, Gc.Regs.hp(r2), ws, a, Inl{K.le.refl(a)}, up, own, links))))))))))))))))

def link.step(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +need: Nat, h: Ss.Here, +live0: SsQ.Here.live(own9, x, h), +room: Me9.Split.fits(x, h), c: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +ln: Linked(own9, x, 2n+need, h, c, rest, t), +hv: Old.holds(own9, h, c, Re.Tree.of(u), v),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Link.made(own9, x, need, h, c, u, rest, v, t):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{+live, Tuple{Tuple{+keeps, Tuple{eg, Tuple{+b, Tuple{+er, _}}}}, Tuple{Tuple{low, +nd}, Tuple{Tuple{wr, +ht}, links}}}}:
      +hf = Ow.keep(own9, Re.Tree.of(u), mc, new, old, mc, nc, oc, keeps.wide(own9, m, new, old, mc, nc, oc, keeps), v, hv)
      +k = {Ss.Here{mc, rc, gc, nc, oc} : Ss.Here}
      link.new(own9, y, layout, q, max, st, ps, need, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live0), mc, rc, gc, nc, oc, keeps, eg, b, er, low, nd, room, u, rest, v, t, hv, wr, links,
        Me9.pair.tree(u, rest, v, t, data.of(own9, k, u, v, hf, t1, g1), data.of(own9, k, rest, t, ht, t2, g2)),
        ShQ.live.flats(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, live), Ow.cell(own9, y, layout, q, max, mc, rc, gc, nc, oc, ShQ.live.out(own9, y, q, max, st, ps, mc, rc, gc, nc, oc, live), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), (hf, (ht, Unit{})), {==}, Me9.link.room(y, need, Gc.Regs.hp(r), rc, r, b, er, nd, room)))

def link.none(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(own9, x, h)) -> Linked(own9, x, Fl.Split.room(), h, h, Fl.Val.lab{Pg.Program.name.unit()}, Nt.Wd.lab{Pg.Program.name.unit()}):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (live, ((Ow.keeps.refl(own9, m, new, old), ({==}, (Gc.Regs.hp(r), (Sh.regs.same(r), K.le.trans(Gc.Regs.hp(r), Gc.Regs.hp(r), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), K.le.refl(Gc.Regs.hp(r)), L.lin([Gc.Regs.hp(r)], L.V{0n}, L.P{L.C{Nu.n32()}, L.V{0n}}, Nil{}, Unit{}, {==})))))), ((K.le.refl(Gc.Regs.hp(r)), K.le.refl(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)))), ((Me9.wrote.none(m, Gc.Regs.hp(r), Gc.Regs.hp(r)), Ow.leaf.holds(own9, Nt.Wd.lab{Pg.Program.name.unit()}, m, new, old, {==})), {==}))))
