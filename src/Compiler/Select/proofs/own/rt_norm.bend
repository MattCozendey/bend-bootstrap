# rt_norm.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../../Shared/proofs/nums.bend as Nu
import ../rt_fields.bend as Rf
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_pt.bend as SpQ
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ./rt_fields.bend as RfQ
import ../../../Runtime/proofs/gc_size.bend as Gz
import ../../../Runtime/proofs/gc_layout.bend as Y
import ../../../Flow/proofs/view.bend as Fv
import ../rt_norm.bend as Me9
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ./rt_kit.bend as RkQ
import ../../../Runtime/proofs/gc_ops.bend as O
import ../rt_kit.bend as Rk
import ../sim_run.bend as Sr
import ./sim_val.bend as SvQ
import ../sim_pt.bend as Sp
import ../sim_val.bend as Sv
import ../../../../Book/impl.bend as Bk
import ../sim_heap.bend as Sh

def top.live(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16())) -> Ow.Live(own9, y, q, max, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old):
  Ow.up(own9, y, layout, q, max, r, g, new, old, live0, Nat.add(Nu.n16(), Gc.Regs.hp(r)), L.le.up(Nu.n16(), Gc.Regs.hp(r)), Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room)))

def flat.gives(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +flats: Ow.Flats(own9, m2, max), +keeps: Ow.Keeps(own9, m0, new, old, m2, new, old), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +w: Nt.Wd, +ew: {w == Sl.Wd.of(v) : Nt.Wd}, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{w, Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(v), r0):
  (w, (Ss.Here{m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, (e, (ShQ.live.in(own9, y, q, max, st, ps, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old, top.live(own9, y, layout, q, max, r, g, new, old, live0, room), flats), ((keeps, (Ah.asked.refl(g), (Nat.add(Nu.n16(), Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(Nu.n16(), Gc.Regs.hp(r))))))),
    (%Equal.sym(Nt.Wd, w, Sl.Wd.of(v), ew) : Ow.Holds(own9, Re.Tree.of(v), m2, new, old, _); SpQ.flat.holds(own9, v, Ss.Here{m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, flat)))))))

def cell.gives(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +flats: Ow.Flats(own9, m2, max), +keeps: Ow.Keeps(own9, m0, new, old, m2, new, old), +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(b), 15n),
  +hl: Ow.Holds.list(own9, Re.Val.tree(Fl.Val.con{a, b}, True{}), m2, new, old, Gc.Regs.hp(r)), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}) -> SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  +n = {1n+Fl.Val.length(b) : Nat}
  +ec = Rf.tree.count(Fl.Val.con{a, b}, good)
  +t = {Nt.Cell.ctor{k, n} : Nt.Cell}
  +d = Fl.Val.is_data.go(Fl.Val.con{a, b}, True{})
  +small = Ow.small(own9, y, r)
  +sp = {Gc.Spot{Gc.Regs.hp(r), Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{}))} : Gc.Spot}
  +some = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(1n, _); K.le.of_zero(Fl.Val.length(b))) : Gc.Le(1n, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})))}
  +past = {(%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : Gc.Le(Nat.add(_, Gc.Regs.hp(r)), Nat.add(Nu.n16(), Gc.Regs.hp(r))); Y.le.right(n, Nu.n16(), Gc.Regs.hp(r), K.le.succ(n, 15n, few))) : Gc.Le(Nat.add(Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), Gc.Regs.hp(r)), Nat.add(Nu.n16(), Gc.Regs.hp(r)))}
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), False{}}, (Ss.Here{m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old)}, (e,
    (ShQ.live.in(own9, y, q, max, st, ps, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old),
      Ow.up.cell(own9, y, layout, q, max, r, g, new, old, live0, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), some, Nat.add(Nu.n16(), Gc.Regs.hp(r)), past, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room))), flats),
      ((Ow.keeps.trans(own9, m0, new, old, m2, new, old, m2, Hp.New.add(small, sp, new), Hp.Old.add(small, sp, old), keeps, RfQ.add.keeps(own9, small, sp, new, old, m2)), (Ah.asked.refl(g), (Nat.add(Nu.n16(), Gc.Regs.hp(r)), ({==}, K.le.refl(Nat.add(Nu.n16(), Gc.Regs.hp(r))))))),
        Ow.up.holds(own9, y, layout, q, max, m2, r, g, new, old, live0, t, d, False{}, Re.Val.tree(Fl.Val.con{a, b}, True{}), hl, (%Equal.sym(Nat, Gc.Tree.count(Re.Val.tree(Fl.Val.con{a, b}, True{})), n, ec) : {Nt.Op.size.of(t, Nt.Mem.get(m2, Gc.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; Gz.size.ctor(k, n, Nt.Mem.get(m2, Gc.Regs.hp(r)))), some, Unit{}))))))

def con.gives(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, +a: Fl.Val, +b: Fl.Val, +p0: RfQ.Filled(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m2, e2, Fl.Val.con{a, b}), +good: Ss.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.fields{})), +few: Gc.Le(1n+Fl.Val.length(b), 15n), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.word(1n+Fl.Val.length(b), k, Fl.Val.is_data.go(Fl.Val.con{a, b}, True{}), Gc.Regs.hp(r)), Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.con{a, b}}), r0):
  (+l, (keeps, hl)) = p0
  cell.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, ShQ.live.flats(own9, y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, k, a, b, good, few, hl, r0, e)

def nil.gives(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, p0: RfQ.Filled(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m2, e2, Fl.Val.nil{}), +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Nt.Wd.ctor{k}, Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}) ->
  SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Val.ctor{k, Fl.Val.nil{}}), r0):
  (+l, (+keeps, _)) = p0
  flat.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, ShQ.live.flats(own9, y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, Fl.Val.ctor{k, Fl.Val.nil{}}, {==}, Nt.Wd.ctor{k}, {==}, r0, e)

def pack.some(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, v: Fl.Val, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.of(Some{v}, k, Gc.Regs.hp(r)), Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}, +p0: RfQ.Filled(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m2, e2, v), +good: Ss.T(Re.Val.is_good(v, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(v), 15n)) -> SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{v})), r0):
  Fv.val.list_elim(v, z => Re.Val.is_good(z, Re.Place.fields{}),
    z => @+e0: {r0 == Nt.Res.ret{Rf.Pack.of(Some{z}, k, Gc.Regs.hp(r)), Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res} -> @+f0: RfQ.Filled(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m2, e2, z) -> @+l0: Gc.Le(Fl.Val.length(z), 15n) -> SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{z})), r0),
    good, {==},
    _ => e0 => f0 => _ => nil.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, f0, r0, e0),
    a => b => g0 => e0 => f0 => l0 => con.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, a, b, f0, g0, l0, r0, e0))(e, p0, few)

def pack.un(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +m2: List<&2, Nt.Wd>, +e2: Nat, -G: Type,
  says: RfQ.Pack.says(own9, x, h, Some{v}, m2, e2),
  k: @+p0: RfQ.Filled(own9, x, h, m2, e2, v) -> @+good: Ss.T(Re.Val.is_good(v, Re.Place.fields{})) -> @+few: Gc.Le(Fl.Val.length(v), 15n) -> G) -> G:
  Me9.and.use(RfQ.Filled(own9, x, h, m2, e2, v), Gc.And(Ss.T(Re.Val.is_good(v, Re.Place.fields{})), Gc.Le(Fl.Val.length(v), 15n)), G, says,
    p0 => gf => Me9.and.use(Ss.T(Re.Val.is_good(v, Re.Place.fields{})), Gc.Le(Fl.Val.length(v), 15n), G, gf, good => few => k(p0, good, few)))

def pack.gives(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +m2: List<&2, Nt.Wd>, +e2: Nat, +k: List<&2, Word(8n)>, c: Maybe<&2, Fl.Val>, +r0: Nt.Res, +e: {r0 == Nt.Res.ret{Rf.Pack.of(c, k, Gc.Regs.hp(r)), Ow.state(own9, m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g)} : Nt.Res}, says: RfQ.Pack.says(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, c, m2, e2)) -> SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), r0):
  match c:
    case None{}:
      (+l, (+keeps, _)) = says
      flat.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, ShQ.live.flats(own9, y, q, max, st, ps, m2, Hp.Regs.at(r, e2), g, new, old, l), keeps, Fl.Val.odd{k}, {==}, Nt.Wd.odd{k}, {==}, r0, e)
    case Some{+v}:
      pack.un(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, v, m2, e2, SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Some{v})), r0), says,
        p0 => good => few => pack.some(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, v, r0, e, p0, good, few))

def hp.fits(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +a: Nat, +le: Gc.Le(a, Nat.add(Nu.n16(), Gc.Regs.hp(r)))) -> {Nt.Nat.fits(a) == True{} : Bool}:
  +end = Ow.Top(g)
  +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ow.top.of(own9, y, layout, q, max, r, g, new, old, live0))
  Ft.below(a, end, Ow.cap.of(g, end, Ow.engine(own9, y, q, max, r, g, new, old, live0), Ow.pages(g)),
    K.le.trans(a, Hp.Regs.most(y, r), end, K.le.trans(a, Nat.add(Nu.n16(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), le, Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, room))), top))

def hp.next(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: Nat, +m: List<&2, Nt.Wd>, +e: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), d}, ls, SsQ.Here.state(own9, Ss.Here{m, Hp.Regs.at(r, e), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) == Nt.Ins.run(n, d, ls, SsQ.Here.state(own9, Ss.Here{m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}:
  +c = {Ss.Here{m, Hp.Regs.at(r, e), g, new, old} : Ss.Here}
  +s2 = Nt.State.set(SsQ.Here.state(own9, c), Nt.Reg.hp(), Nt.Wd.adr{Nat.add(Nu.n16(), Gc.Regs.hp(r))})
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), d}, ls, SsQ.Here.state(own9, c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, d, ls, s2, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Nt.Ins.run(n, d, ls, SsQ.Here.state(own9, Ss.Here{m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})),
    Rk.run.set(n, Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), d, ls, SsQ.Here.state(own9, c), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}), Nt.Wd.adr{Nat.add(Nu.n16(), Gc.Regs.hp(r))},
      RkQ.exp.op(own9, c, Nt.Op.plus{}, Rt.L(2n), Rt.N(Nu.n24()), ls, Nt.Wd.adr{j}, Nt.Wd.num{Nu.n24()}, Some{Nt.Wd.adr{Nat.add(Nu.n16(), Gc.Regs.hp(r))}}, RkQ.exp.loc(own9, c, 2n, ls, Nt.Wd.adr{j}, has), RkQ.exp.imm(own9, c, Nt.Wd.num{Nu.n24()}, ls), (%Equal.sym(Nat, Gc.Regs.hp(r), 8n+j, ej) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{Nu.n24()}) == Some{Nt.Wd.adr{Nat.add(Nu.n16(), _)}} : Maybe<&2, Nt.Wd>}; O.plus(j, Nu.n24(), (%ej : {Nt.Nat.fits(Nat.add(Nu.n16(), _)) == True{} : Bool}; hp.fits(own9, y, layout, q, max, r, g, new, old, live0, room, Nat.add(Nu.n16(), Gc.Regs.hp(r)), K.le.refl(Nat.add(Nu.n16(), Gc.Regs.hp(r))))))))),
    Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, d, ls, s, Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), s2, SsQ.Here.state(own9, Ss.Here{m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}),
      Equal.trans(Nt.State, s2, Ow.state(own9, m, Hp.Regs.at(Hp.Regs.at(r, e), Nat.add(Nu.n16(), Gc.Regs.hp(r))), g), Ow.state(own9, m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g), Ow.set.hp(own9, m, Hp.Regs.at(r, e), g, Nat.add(Nu.n16(), Gc.Regs.hp(r))),
        Equal.cong(Gc.Regs, Nt.State, v => Ow.state(own9, m, v, g), Hp.Regs.at(Hp.Regs.at(r, e), Nat.add(Nu.n16(), Gc.Regs.hp(r))), Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), Rk.at.twice(r, e, Nat.add(Nu.n16(), Gc.Regs.hp(r)))))))

def norm.last(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +m2: List<&2, Nt.Wd>, +e2: Nat, says: RfQ.Pack.says(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, c, m2, e2)) ->
  SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(1n+n, Me9.Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, Gc.Regs.hp(r))], SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  +w = Rf.Pack.of(c, k, Gc.Regs.hp(r))
  +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, w] : List<&2, Nt.Wd>}
  +s2 = SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old})
  +fs = Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})
  pack.gives(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, m2, e2, k, c, Nt.Ins.run(1n+n, Me9.Norm.last(), ls, SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old}), fs),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+n, Me9.Norm.last(), ls, SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r, e2), g, new, old}), fs), Nt.Ins.run(1n+n, Nt.Ins.ret{Rt.L(3n)}, ls, s2, fs), Nt.Res.ret{w, s2}, hp.next(own9, y, layout, q, max, st, ps, r, g, new, old, live0, room, j, ej, 1n+n, m2, e2, Nt.Ins.ret{Rt.L(3n)}, ls, {==}),
      Sr.run.ret(1n+n, Rt.L(3n), ls, s2, fs, w, RkQ.exp.loc(own9, Ss.Here{m2, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, 3n, ls, w, {==}))), says)

def norm.over(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +h: Ss.Here, i: Ss.Here, over: RfQ.Over(own9, Ss.Fix{y, q, max, st, ps}, h, i), +j: Nat, +ej: {Rf.Here.hp(h) == 8n+j : Nat}, +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +m2: List<&2, Nt.Wd>, +e2: Nat, says: RfQ.Pack.says(own9, Ss.Fix{y, q, max, st, ps}, i, c, m2, e2)) ->
  SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), h, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(1n+n, Me9.Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, Rf.Here.hp(h))], SsQ.Here.state(own9, Rf.At(i, m2, e2)), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))):
  match i over:
    case Ss.Here{+m1, +r1, +g1, +new1, +old1} Tuple{+live, Tuple{+room, Tuple{after, eh0}}}:
      +eh = {eh0 : {Gc.Regs.hp(r1) == Rf.Here.hp(h) : Nat}}
      RkQ.gives.after(own9, Ss.Fix{y, q, max, st, ps}, 0n, Nu.n16(), h, Ss.Here{m1, r1, g1, new1, old1}, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(1n+n, Me9.Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, Rf.Here.hp(h))], SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r1, e2), g1, new1, old1}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), after,
        (%eh : SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m1, r1, g1, new1, old1}, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(1n+n, Me9.Norm.last(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}, Rf.Pack.of(c, k, _)], SsQ.Here.state(own9, Ss.Here{m2, Hp.Regs.at(r1, e2), g1, new1, old1}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})));
          norm.last(own9, y, layout, q, max, st, ps, m1, r1, g1, new1, old1, ShQ.live.out(own9, y, q, max, st, ps, m1, r1, g1, new1, old1, live), room, j, Equal.trans(Nat, Gc.Regs.hp(r1), Rf.Here.hp(h), 8n+j, eh, ej), n, k, t, c, m2, e2, says)))

def norm.after(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +n: Nat, +k: List<&2, Word(8n)>, +t: Nt.Wd, +c: Maybe<&2, Fl.Val>, +r1: Nt.Res, p: RfQ.Packed(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, c, Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, r1)) ->
  Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), 1n+n, Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], r1)), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], r1))):
  match p:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.more{}, e) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), 1n+n, Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)))
      Inl{({==}, lt)}
    case Inr{Tuple{+i, Tuple{over, Tuple{+m2, Tuple{+e2, Tuple{+e, says}}}}}}:
      %Equal.sym(Nt.Res, r1, Nt.Res.ret{Rf.Pack.of(c, k, Gc.Regs.hp(r)), SsQ.Here.state(own9, Rf.At(i, m2, e2))}, e) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), 1n+n, Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], _)))
      Inr{norm.over(own9, y, layout, q, max, st, ps, Ss.Here{m0, r, g, new, old}, i, over, j, ej, n, k, t, c, m2, e2, says)}

def call.eq(+own9: Ow.Own, +n1: Nat, +x: Ss.Fix, +c1: Ss.Here, +t: Nt.Wd, +k: List<&2, Word(8n)>, +j: Nat, +b: Nat, +t2: Nt.Wd, +el: {Nt.State.exp(SsQ.Here.state(own9, c1), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}]) == Some{t2} : Maybe<&2, Nt.Wd>}, +ea: {Nt.State.exp(SsQ.Here.state(own9, c1), Rt.Plus(Rt.L(2n), Rt.N(8n)), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}]) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+n1, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, c1), Ss.Fix.fs(x)) == Me9.After(x, 1n+n1, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], RfQ.Fields(own9, x, n1, t2, b, 0n, k, True{}, c1)) : Nt.Res}:
  +ls = {[t, Nt.Wd.lab{k}, Nt.Wd.adr{j}] : List<&2, Nt.Wd>}
  +a = {Nt.Wd.adr{b} : Nt.Wd}
  +e6 = RkQ.exps.con(own9, c1, Rt.N(0n), Nil{}, ls, Nt.Wd.num{0n}, Nil{}, RkQ.exp.imm(own9, c1, Nt.Wd.num{0n}, ls), RkQ.exps.nil(own9, c1, ls))
  +e5 = RkQ.exps.con(own9, c1, Rt.N(1n), [Rt.N(0n)], ls, Nt.Wd.num{1n}, [Nt.Wd.num{0n}], RkQ.exp.imm(own9, c1, Nt.Wd.num{1n}, ls), e6)
  +e4 = RkQ.exps.con(own9, c1, Rt.L(1n), [Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.lab{k}, [Nt.Wd.num{1n}, Nt.Wd.num{0n}], RkQ.exp.loc(own9, c1, 1n, ls, Nt.Wd.lab{k}, {==}), e5)
  +e3 = RkQ.exps.con(own9, c1, Rt.N(0n), [Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, Nt.Wd.num{0n}, [Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], RkQ.exp.imm(own9, c1, Nt.Wd.num{0n}, ls), e4)
  +e2 = RkQ.exps.con(own9, c1, Rt.Plus(Rt.L(2n), Rt.N(8n)), [Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, a, [Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], ea, e3)
  +e1 = RkQ.exps.con(own9, c1, Nt.Exp.load{Rt.L(0n), 1n}, [Rt.Plus(Rt.L(2n), Rt.N(8n)), Rt.N(0n), Rt.L(1n), Rt.N(1n), Rt.N(0n)], ls, t2, [a, Nt.Wd.num{0n}, Nt.Wd.lab{k}, Nt.Wd.num{1n}, Nt.Wd.num{0n}], el, e2)
  Sr.run.call(n1, Rt.Rt.fields(), Me9.Norm.words(), Me9.Norm.last(), ls, SsQ.Here.state(own9, c1), Ss.Fix.fs(x), Rf.Args(t2, b, 0n, k, True{}), RfQ.Fields(own9, x, n1, t2, b, 0n, k, True{}, c1), e1, {==})

def place.at(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +c: Ss.Here, +ls: List<&2, Nt.Wd>, has: {Nt.Wds.get(ls, 2n) == Some{Nt.Wd.adr{j}} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, c), Rt.Plus(Rt.L(2n), Rt.N(8n)), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  RkQ.exp.op(own9, c, Nt.Op.plus{}, Rt.L(2n), Rt.N(8n), ls, Nt.Wd.adr{j}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{Gc.Regs.hp(r)}}, RkQ.exp.loc(own9, c, 2n, ls, Nt.Wd.adr{j}, has), RkQ.exp.imm(own9, c, Nt.Wd.num{8n}, ls),
    (%Equal.sym(Nat, Gc.Regs.hp(r), 8n+j, ej) : {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{8n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}; O.plus(j, 8n, (%ej : {Nt.Nat.fits(_) == True{} : Bool}; hp.fits(own9, y, layout, q, max, r, g, new, old, live0, room, Gc.Regs.hp(r), L.le.up(Nu.n16(), Gc.Regs.hp(r)))))))

def call.run(+own9: Ow.Own, n: Nat, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Nu.n16()), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +k: List<&2, Word(8n)>, +t: Nt.Wd, +t2: Nt.Wd, +c: Maybe<&2, Fl.Val>, +el: {Nt.State.exp(SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}]) == Some{t2} : Maybe<&2, Nt.Wd>},
  p: @+q0: Nat -> RfQ.Packed(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, c, Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), q0, RfQ.Fields(own9, Ss.Fix{y, q, max, st, ps}, q0, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}))) -> Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  match n:
    case 0n:
      Inl{({==}, {==})}
    case 1n+(+n1):
      %Equal.sym(Nt.Res, Nt.Ins.run(1n+n1, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})), Me9.After(Ss.Fix{y, q, max, st, ps}, 1n+n1, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], RfQ.Fields(own9, Ss.Fix{y, q, max, st, ps}, n1, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old})),
        call.eq(own9, n1, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, t, k, j, Gc.Regs.hp(r), t2, el, place.at(own9, y, layout, q, max, r, g, new, old, live0, room, j, ej, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], {==}))) : Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), 1n+n1, _), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, c)), _))
      norm.after(own9, y, layout, q, max, st, ps, m0, r, g, new, old, j, ej, n1, k, t, c, RfQ.Fields(own9, Ss.Fix{y, q, max, st, ps}, n1, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), p(n1))

def reg.hp(+own9: Ow.Own, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Ow.state(own9, m, r, g), Rt.Reg(Nt.Reg.hp()), ls) == Some{Nt.Wd.adr{Gc.Regs.hp(r)}} : Maybe<&2, Nt.Wd>}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def lab.eq(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +t: Nt.Wd, +w0: Nt.Wd, +el: {Nt.State.exp(SsQ.Here.state(own9, c), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{w0} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Me9.Norm.lab(), [t], SsQ.Here.state(own9, c), Ss.Fix.fs(x)) == Nt.Ins.run(n, Me9.First.code(), [t, w0], SsQ.Here.state(own9, c), Ss.Fix.fs(x)) : Nt.Res}:
  Sr.run.let(n, Nt.Exp.load{Rt.L(0n), 0n}, Me9.First.code(), [t], SsQ.Here.state(own9, c), Ss.Fix.fs(x), w0, el)

def no.eq(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +t: Nt.Wd, +v: Nt.Wd, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(n, Me9.First.code(), [t, v], SsQ.Here.state(own9, c), Ss.Fix.fs(x)) == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, c)} : Nt.Res}:
  +ls = {[t, v] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.First.code(), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Ret(Nt.Wd.none{}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, c)},
    Sr.run.if(n, False{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Me9.Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x), RkQ.test.one(own9, c, Nt.Test.is_lab{}, Rt.L(1n), ls, v, False{}, RkQ.exp.loc(own9, c, 1n, ls, v, {==}), no)),
    Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x), Nt.Wd.none{}, RkQ.exp.imm(own9, c, Nt.Wd.none{}, ls)))

def is.eq(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +c: Ss.Here, +t: Nt.Wd, +k: List<&2, Word(8n)>, +a: Nt.Wd, +er: {Nt.State.exp(SsQ.Here.state(own9, c), Rt.Reg(Nt.Reg.hp()), [t, Nt.Wd.lab{k}]) == Some{a} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Me9.First.code(), [t, Nt.Wd.lab{k}], SsQ.Here.state(own9, c), Ss.Fix.fs(x)) == Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), Me9.Norm.call()}, [t, Nt.Wd.lab{k}, a], SsQ.Here.state(own9, c), Ss.Fix.fs(x)) : Nt.Res}:
  +ls = {[t, Nt.Wd.lab{k}] : List<&2, Nt.Wd>}
  Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.First.code(), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.open(), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), Me9.Norm.call()}, [t, Nt.Wd.lab{k}, a], SsQ.Here.state(own9, c), Ss.Fix.fs(x)),
    Sr.run.if(n, True{}, Nt.Test.is_lab{}, Rt.L(1n), Sl.Exp.any(), Me9.Norm.open(), Rt.Ret(Nt.Wd.none{}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x), RkQ.test.one(own9, c, Nt.Test.is_lab{}, Rt.L(1n), ls, Nt.Wd.lab{k}, True{}, RkQ.exp.loc(own9, c, 1n, ls, Nt.Wd.lab{k}, {==}), {==})),
    Sr.run.let(n, Rt.Reg(Nt.Reg.hp()), Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), Me9.Norm.call()}, ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x), a, er))

def rest.at(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n16()), +base: RfQ.Base(own9, x, h), +k: List<&2, Word(8n)>, +m: List<&2, Nt.Wd>, +fl: RfQ.Filled(own9, x, h, m, Rf.Here.top(h), Fl.Val.nil{}), +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t2: Nt.Wd, +h2: SsQ.Here.holds(own9, Rf.At(h, m, Rf.Here.top(h)), Re.Tree.of(b0), t2), +n: Nat) ->
  RfQ.Packed(own9, x, h, k, Fl.Val.fields(15n, b0), Rf.Bound(x, 15n), n, RfQ.Fields(own9, x, n, t2, Rf.Here.hp(h), 0n, k, True{}, Rf.At(h, m, Rf.Here.top(h)))):
  RfQ.by.word(own9, b0, t2, Rf.At(h, m, Rf.Here.top(h)), w => RfQ.Packed(own9, x, h, k, Fl.Val.fields(15n, b0), Rf.Bound(x, 15n), n, RfQ.Fields(own9, x, n, w, Rf.Here.hp(h), 0n, k, True{}, Rf.At(h, m, Rf.Here.top(h)))), SvQ.tree.word(own9, Re.Tree.of(b0), Rf.At(h, m, Rf.Here.top(h)), t2, Sp.tree.value(b0), h2), h2,
    +j => +hj => (%Me9.total.nil(Fl.Val.fields(15n, b0)) : RfQ.Packed(own9, x, h, k, _, Rf.Bound(x, 15n), n, RfQ.Fields(own9, x, n, Sv.Val.word(b0, j), Rf.Here.hp(h), 0n, k, True{}, Rf.At(h, m, Rf.Here.top(h))));
      RfQ.fields.at(own9, 15n, b0, j, n, x, fine, h, live, room, base, k, m, Fl.Val.nil{}, {==}, fl, {==}, tb, gb, hj)))

def fields.top(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +k: List<&2, Word(8n)>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>) ->
  {RfQ.Fields(own9, x, n, w, Rf.Here.hp(Ss.Here{m0, r, g, new, old}), 0n, k, True{}, Rf.At(Ss.Here{m0, r, g, new, old}, m, Rf.Here.top(Ss.Here{m0, r, g, new, old}))) == RfQ.Fields(own9, x, n, w, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}) : Nt.Res}:
  {==}

def rest.run(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +flats0: Ow.Flats(own9, m0, max), +room: Gc.Regs.room(r, Nu.n16()), +fine: SsQ.Fix.fine(own9, Ss.Fix{y, q, max, st, ps}), +base: RfQ.Base(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}), +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t2: Nt.Wd, +h2: Ow.Holds(own9, Re.Tree.of(b0), m0, new, old, t2), +n: Nat) -> RfQ.Packed(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, Fl.Val.fields(15n, b0), Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, RfQ.Fields(own9, Ss.Fix{y, q, max, st, ps}, n, t2, Gc.Regs.hp(r), 0n, k, True{}, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old})):
  +fl = {(ShQ.live.in(own9, y, q, max, st, ps, m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old, top.live(own9, y, layout, q, max, r, g, new, old, live0, room), flats0), (Ow.keeps.refl(own9, m0, new, old), Unit{})) : RfQ.Filled(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, m0, Rf.Here.top(Ss.Here{m0, r, g, new, old}), Fl.Val.nil{})}
  %fields.top(own9, Ss.Fix{y, q, max, st, ps}, n, t2, k, m0, r, g, new, old, m0) : RfQ.Packed(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}, k, Fl.Val.fields(15n, b0), Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, _)
  rest.at(own9, Ss.Fix{y, q, max, st, ps}, fine, Ss.Here{m0, r, g, new, old}, ShQ.live.in(own9, y, q, max, st, ps, m0, r, g, new, old, live0, flats0), room, base, k, m0, fl, b0, tb, gb, t2, h2, n)

def lab.open(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +flats0: Ow.Flats(own9, m0, max), +room: Gc.Regs.room(r, Nu.n16()), +j: Nat, +ej: {Gc.Regs.hp(r) == 8n+j : Nat}, +fine: SsQ.Fix.fine(own9, Ss.Fix{y, q, max, st, ps}), +base: RfQ.Base(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, r, g, new, old}), +n: Nat, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd,
  o: Hp.Ex(Nt.Wd, y1 => Gc.And({Nt.State.exp(SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Nt.Exp.load{Rt.L(0n), 1n}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}]) == Some{y1} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}, Re.Tree.of(b0), y1)))) -> Gc.Alt(Ss.Ends.more(1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps}))), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n16(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{j}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(r, Nat.add(Nu.n16(), Gc.Regs.hp(r))), g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})))):
  (+t2, (el, +h2)) = o
  call.run(own9, n, y, layout, q, max, st, ps, m0, r, g, new, old, live0, room, j, ej, k, t, t2, Fl.Val.fields(15n, b0), el, +q1 => rest.run(own9, y, layout, q, max, st, ps, m0, r, g, new, old, live0, flats0, room, fine, base, k, b0, tb, gb, t2, h2, q1))

def steps.most(+own9: Ow.Own, +x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, +n: Nat, -r: Nt.Res, g: Gc.Alt(Ss.Ends.more(1n+Rf.Bound(x, 15n), n, r), SsQ.Gives(own9, x, a, h, z, r))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), SsQ.Gives(own9, x, a, h, z, r)):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, 1n+Rf.Bound(x, 15n), Ss.Helper.steps(x), lt, Y.le.right(Nu.n33(), Nu.n64(), Ss.Far(x), {==})))}
    case Inr{o}:
      Inr{o}

def steps.up(+own9: Ow.Own, +x: Ss.Fix, -a: Nat, -h: Ss.Here, -z: Gc.Tree, +n: Nat, -r: Nt.Res, -r1: Nt.Res, e: {r == r1 : Nt.Res}, g: Gc.Alt(Ss.Ends.more(1n+Rf.Bound(x, 15n), n, r1), SsQ.Gives(own9, x, a, h, z, r1))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), SsQ.Gives(own9, x, a, h, z, r)):
  %Equal.sym(Nt.Res, r, r1, e) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), SsQ.Gives(own9, x, a, h, z, _))
  steps.most(own9, x, a, h, z, n, r1, g)

def first.no(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +n: Nat, +t: Nt.Wd, +v: Nt.Wd, way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.First.code(), [t, v], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}, no: {Nt.Test.run(Nt.Test.is_lab{}, v, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)):
  (SsQ.Here.state(own9, h), Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h), Nt.Ins.run(n, Me9.First.code(), [t, v], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}, way, no.eq(own9, x, n, h, t, v, no)))

def alt.after(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +z: Gc.Tree, +b: Nat, +n: Nat, +r: Nt.Res, after: SsQ.Here.after(own9, 8n, h, k), g: Gc.Alt(Ss.Ends.more(b, n, r), SsQ.Gives(own9, x, Nu.n16(), k, z, r))) -> Gc.Alt(Ss.Ends.more(b, n, r), SsQ.Gives(own9, x, Nu.n24(), h, z, r)):
  match g:
    case Inl{l}:
      Inl{l}
    case Inr{o}:
      Inr{RkQ.gives.after(own9, x, 8n, Nu.n16(), h, k, z, r, after, o)}

def lab.at(+own9: Ow.Own, +y: Rt.Layout, +layout: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m0: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live0: Ow.Live(own9, y, q, max, r, g, new, old), +flats0: Ow.Flats(own9, m0, max), +room: Gc.Regs.room(r, Nu.n24()), +fine: SsQ.Fix.fine(own9, Ss.Fix{y, q, max, st, ps}), +n: Nat, +q0: Bk.Quan, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: Ow.Holds(own9, Re.Tree.of(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), m0, new, old, t),
  way: {SsQ.Helper.run(own9, Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}) == Nt.Ins.run(n, Me9.First.code(), [t, Nt.Wd.lab{k}], SsQ.Here.state(own9, Ss.Here{m0, r, g, new, old}), Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(Ss.Fix{y, q, max, st, ps}), n, SsQ.Helper.run(own9, Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old})), SsQ.Gives(own9, Ss.Fix{y, q, max, st, ps}, Nu.n24(), Ss.Here{m0, r, g, new, old}, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), SsQ.Helper.run(own9, Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], Ss.Here{m0, r, g, new, old}))):
  +h = {Ss.Here{m0, r, g, new, old} : Ss.Here}
  +fs = Ss.Fix.fs(Ss.Fix{y, q, max, st, ps})
  +rb = Hp.Regs.at(r, 8n+Gc.Regs.hp(r))
  +back = Equal.trans(Gc.Regs, Hp.Regs.at(rb, Gc.Regs.hp(r)), Hp.Regs.at(r, Gc.Regs.hp(r)), r, Rk.at.twice(r, 8n+Gc.Regs.hp(r), Gc.Regs.hp(r)), Me9.at.self(r))
  +r16 = {Sh.room.less(h, Nu.n16(), 8n, room) : Gc.Regs.room(r, Nu.n16())}
  +after = {(Ow.keeps.refl(own9, m0, new, old), (Ah.asked.refl(g), (8n+Gc.Regs.hp(r), ({==}, K.le.refl(8n+Gc.Regs.hp(r)))))) : SsQ.Here.after(own9, 8n, h, Ss.Here{m0, rb, g, new, old})}
  +live1 = {Ow.up(own9, y, layout, q, max, r, g, new, old, live0, 8n+Gc.Regs.hp(r), L.le.up(8n, Gc.Regs.hp(r)), K.le.trans(8n+Gc.Regs.hp(r), Nat.add(Nu.n16(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Y.le.right(8n, Nu.n16(), Gc.Regs.hp(r), {==}), Rf.top.le(Gc.Regs.hp(r), Hp.Regs.lim(r), Rt.Layout.spare(y), Rf.room.of(r, r16)))) : Ow.Live(own9, y, q, max, rb, g, new, old)}
  +rm = {ShQ.room.after(own9, 8n, h, Ss.Here{m0, rb, g, new, old}, after, Nu.n16(), room) : Gc.Regs.room(rb, Nu.n16())}
  +ej = Rk.at.hp(r, 8n+Gc.Regs.hp(r))
  +base = {(Gc.Regs.hp(r), (ej, (%Equal.sym(Gc.Regs, Hp.Regs.at(rb, Gc.Regs.hp(r)), r, back) : Gc.And(SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, _, g, new, old}), Ss.Here.room(Ss.Here{m0, _, g, new, old}, Nu.n24())); (ShQ.live.in(own9, y, q, max, st, ps, m0, r, g, new, old, live0, flats0), room)))) : RfQ.Base(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m0, rb, g, new, old})}
  +z = Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0)))
  +t1 = top.live(own9, y, layout, q, max, rb, g, new, old, live1, rm)
  steps.up(own9, Ss.Fix{y, q, max, st, ps}, Nu.n24(), h, z, n, SsQ.Helper.run(own9, Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], h), Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}), fs),
    Equal.trans(Nt.Res, SsQ.Helper.run(own9, Ss.Fix{y, q, max, st, ps}, n, Sl.Rt.norm(), [t], h), Nt.Ins.run(n, Me9.First.code(), [t, Nt.Wd.lab{k}], SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}), fs), way,
      Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.First.code(), [t, Nt.Wd.lab{k}], SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), Me9.Norm.call()}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, h), fs), Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}), fs), is.eq(own9, Ss.Fix{y, q, max, st, ps}, n, h, t, k, Nt.Wd.adr{Gc.Regs.hp(r)}, reg.hp(own9, m0, r, g, [t, Nt.Wd.lab{k}])),
        (%back : {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Rt.Plus(Rt.L(2n), Rt.N(Nu.n24())), Me9.Norm.call()}, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, _, g, new, old}), fs) == Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}), fs) : Nt.Res};
          hp.next(own9, y, layout, q, max, st, ps, rb, g, new, old, live1, rm, Gc.Regs.hp(r), ej, n, m0, Gc.Regs.hp(r), Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], {==})))),
    alt.after(own9, Ss.Fix{y, q, max, st, ps}, h, Ss.Here{m0, rb, g, new, old}, z, 1n+Rf.Bound(Ss.Fix{y, q, max, st, ps}, 15n), n, Nt.Ins.run(n, Me9.Norm.call(), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], SsQ.Here.state(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}), fs), after,
      lab.open(own9, y, layout, q, max, st, ps, m0, rb, g, new, old, live1, flats0, rm, Gc.Regs.hp(r), ej, fine, base, n, k, b0, tb, gb, t,
        ShQ.load(own9, Ss.Fix{y, q, max, st, ps}, fine, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}, ShQ.live.in(own9, y, q, max, st, ps, m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old, t1, flats0), Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), Re.Pair.trees(Re.Tree.of(Fl.Val.lab{k}), Re.Tree.of(b0)), t, hw, 1n, Re.Tree.of(b0), {==}, Sp.tree.value(b0), Rt.L(0n), [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], RkQ.exp.loc(own9, Ss.Here{m0, Hp.Regs.at(rb, Nat.add(Nu.n16(), Gc.Regs.hp(rb))), g, new, old}, 0n, [t, Nt.Wd.lab{k}, Nt.Wd.adr{Gc.Regs.hp(r)}], t, {==})))))

def fine.layout(+own9: Ow.Own, -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, fine: SsQ.Fix.fine(own9, Ss.Fix{y, q, max, st, ps})) -> Gc.Layout.fine(y):
  (a, _) = fine
  a

def lab.go(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q0: Bk.Quan, +k: List<&2, Word(8n)>, +b0: Fl.Val, +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, Fl.Val.lab{k}, b0}), t),
  way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.First.code(), [t, Nt.Wd.lab{k}], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives(own9, x, Nu.n24(), h, Re.Tree.of(Fl.Norm.of(k, Fl.Val.fields(15n, b0))), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m0, +r, +g, +new, +old}:
      lab.at(own9, y, fine.layout(own9, y, q, max, st, ps, fine), q, max, st, ps, m0, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m0, r, g, new, old, live), ShQ.live.flats(own9, y, q, max, st, ps, m0, r, g, new, old, live), room, fine, n, q0, k, b0, tb, gb, t, hw, way)

def first.at(+own9: Ow.Own, a0: Fl.Val, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q0: Bk.Quan, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), +j: Sv.Ad,
  way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.First.code(), [t, Sv.Val.word(a0, j)], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Me9.First(a0, b0), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))):
  Fv.val.at.f(0n, Gc.And(Maybe<&2, Fl.Val>, Bool), a0, u => (Me9.First(u, b0), Sv.Is.label(u)), _ => (None{}, False{}),
    u => p => @+t0: Ss.T(Fl.Val.is_term(u)) -> @+h0: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, u, b0}), t) -> {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.First.code(), [t, Sv.Val.word(u, j)], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res} -> @+e0: {Sv.Is.label(u) == Sh.snd(Maybe<&2, Fl.Val>, Bool, p) : Bool} -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Sh.fst(Maybe<&2, Fl.Val>, Bool, p), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))),
    u => t0 => _ => w0 => e0 => Inr{first.no(own9, x, h, n, t, Sv.Val.word(u, j), w0, (%e0 : {Nt.Test.run(Nt.Test.is_lab{}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.label(u, j, Nt.Wd.none{}, t0)))}, {==},
    k => _ => h0 => w0 => _ => lab.go(own9, x, h, live, room, fine, n, q0, k, b0, tb, gb, t, h0, w0))(ta, hw, way, {==})

def none.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) -> Ss.Fails(SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h)):
  (SsQ.Here.state(own9, h), Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}, Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.norm.found(x), {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}, Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Me9.Norm.lab(), Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.one(own9, h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, False{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), t1)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Ret(Nt.Wd.none{}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, h)}, Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Me9.Norm.live(), Rt.Ret(Nt.Wd.none{}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.one(own9, h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [w], w, False{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), t2)), Sr.run.ret(n, Nt.Exp.imm{Nt.Wd.none{}}, [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Nt.Wd.none{}, RkQ.exp.imm(own9, h, Nt.Wd.none{}, [w]))))))

def one.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h) == Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.norm.found(x), {==}), Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Me9.Norm.lab(), Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.one(own9, h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, True{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), t1)))

def two.run(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +w: Nt.Wd, +h: Ss.Here, t1: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q1{}}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, t2: {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>}) -> {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h) == Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h), Nt.Ins.run(n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.norm()}, 1n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.norm.found(x), {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Norm.code(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Sr.run.if(n, False{}, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Sl.Exp.any(), Me9.Norm.lab(), Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.one(own9, h, Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), [w], w, False{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), t1)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Norm.two(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.live(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Norm.lab(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Sr.run.if(n, True{}, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Sl.Exp.any(), Me9.Norm.live(), Rt.Ret(Nt.Wd.none{}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.one(own9, h, Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), [w], w, True{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), t2)), Sr.run.if(n, True{}, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), Me9.Norm.lab(), Rt.Ret(Nt.Wd.none{}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), RkQ.test.two(own9, h, Nt.Test.eq{}, Rt.N(0n), Rt.N(0n), [w], Nt.Wd.num{0n}, Nt.Wd.num{0n}, Some{True{}}, RkQ.exp.imm(own9, h, Nt.Wd.num{0n}, [w]), RkQ.exp.imm(own9, h, Nt.Wd.num{0n}, [w]), {==})))))

def tup.word(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.Norm.lab(), [t], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res},
  +v0: Nt.Wd, +el: {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{v0} : Maybe<&2, Nt.Wd>}, +e: Hp.Ex(Sv.Ad, j => {v0 == Sv.Tree.word(Re.Tree.of(a0), j) : Nt.Wd})) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Me9.First(a0, b0), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))):
  (j, ev) = e
  +w0 = Sv.Val.word(a0, j)
  +el2 = {(%ev : {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{_} : Maybe<&2, Nt.Wd>}; el) : {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{w0} : Maybe<&2, Nt.Wd>}}
  first.at(own9, a0, x, h, live, room, fine, n, q0, b0, ta, tb, gb, t, hw, j, Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h), Nt.Ins.run(n, Me9.Norm.lab(), [t], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.First.code(), [t, w0], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), way,
    lab.eq(own9, x, n, h, t, w0, el2)))

def tup.open(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.Norm.lab(), [t], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res},
  o: Hp.Ex(Nt.Wd, v0 => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Rt.L(0n), 0n}, [t]) == Some{v0} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(a0), v0)))) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Me9.First(a0, b0), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))):
  (+v0, (el, hv)) = o
  tup.word(own9, x, h, live, room, fine, n, q0, a0, b0, ta, tb, gb, t, hw, way, v0, el, SvQ.tree.word(own9, Re.Tree.of(a0), h, v0, Sp.tree.value(a0), hv))

def tup.run(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q0: Bk.Quan, +a0: Fl.Val, +b0: Fl.Val, +ta: Ss.T(Fl.Val.is_term(a0)), +tb: Ss.T(Fl.Val.is_term(b0)), +gb: Ss.T(Re.Val.is_good(b0, Re.Place.value{})), +t: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.tup{q0, a0, b0}), t), way: {SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h) == Nt.Ins.run(n, Me9.Norm.lab(), [t], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) : Nt.Res}) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Me9.First(a0, b0), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [t], h))):
  tup.open(own9, x, h, live, room, fine, n, q0, a0, b0, ta, tb, gb, t, hw, way,
    ShQ.load(own9, x, fine, h, live, Nt.Cell.pair{q0}, {==}, Fl.Val.is_data(Fl.Val.tup{q0, a0, b0}), Re.Pair.trees(Re.Tree.of(a0), Re.Tree.of(b0)), t, hw, 0n, Re.Tree.of(a0), {==}, Sp.tree.value(a0), Rt.L(0n), [t], RkQ.exp.loc(own9, h, 0n, [t], t, {==})))

def norm.value(+own9: Ow.Own, v: Fl.Val, +a: Sv.Ad, +x: Ss.Fix, +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +fine: SsQ.Fix.fine(own9, x), +n: Nat, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a))) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(v), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h))):
  match v:
    case Fl.Val.tup{Bk.Quan.Q0{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}), None{}, Me9.norm.q0(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, _, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a)], h)))
      Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q0{}, c1, c2}, a), h, {==}, {==})}
    case Fl.Val.tup{Bk.Quan.Q1{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}), Me9.First(c1, c2), Me9.norm.q1(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, _, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a)], h)))
      tup.run(own9, x, h, live, room, fine, n, Bk.Quan.Q1{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a), hw, one.run(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q1{}, c1, c2}, a), h, {==}))
    case Fl.Val.tup{Bk.Quan.Q2{}, +c1, +c2}:
      %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.norm(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}), Me9.First(c1, c2), Me9.norm.q2(c1, c2)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, _, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a)], h)))
      tup.run(own9, x, h, live, room, fine, n, Bk.Quan.Q2{}, c1, c2, Rf.tup.a(c1, c2, good), Rf.tup.b(c1, c2, good), Rf.tup.gb(c1, c2, good), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a), hw, two.run(own9, x, n, Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, c1, c2}, a), h, {==}, {==}))
    case Fl.Val.lab{+k0}: Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.lab{k0}, a), h, Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.rfl{}: Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.rfl{}, a), h, Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.opq{}: Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.opq{}, a), h, Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.fun{+f0, +vs0}: Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), h, Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.fun{f0, vs0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.exp{+f0, +vs0}: Inr{none.run(own9, x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), h, Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q1{}, a, term, {==}), Rf.quan.no(Fl.Val.exp{f0, vs0}, Bk.Quan.Q2{}, a, term, {==}))}
    case Fl.Val.ctor{+k0, +vs0}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.ctor{k0, vs0}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.ctor{k0, vs0}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.ctor{k0, vs0}, a)], h))), other)
    case Fl.Val.nat{0n}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{0n}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.nat{0n}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{0n}, a)], h))), other)
    case Fl.Val.nat{1n+(+c1)}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{1n+c1}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.nat{1n+c1}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nat{1n+c1}, a)], h))), other)
    case Fl.Val.u32{U32{+c1}}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.u32{U32{c1}}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.u32{U32{c1}}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.u32{U32{c1}}, a)], h))), other)
    case Fl.Val.word{0n, +c1}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{0n, c1}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.word{0n, c1}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{0n, c1}, a)], h))), other)
    case Fl.Val.word{1n+(+c1), WCon{+c2, +c3}}: K.ft(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{1n+c1, WCon{c2, c3}}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.word{1n+c1, WCon{c2, c3}}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.word{1n+c1, WCon{c2, c3}}, a)], h))), other)
    case Fl.Val.odd{+k0}: K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.odd{k0}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.odd{k0}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.odd{k0}, a)], h))), term)
    case Fl.Val.nil{}: K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nil{}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.nil{}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.nil{}, a)], h))), term)
    case Fl.Val.con{+c1, +c2}: K.ff(Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.con{c1, c2}, a)], h)), SsQ.Gives.maybe(own9, x, Nu.n24(), h, Fl.Val.norm(Fl.Val.con{c1, c2}), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(Fl.Val.con{c1, c2}, a)], h))), term)

def norm.open(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Nu.n24()), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool},
  +hw: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a)), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h)), SsQ.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [Sv.Val.word(v, a)], h))):
  norm.value(own9, v, a, x, h, live, room, fine, n, term, good, other, hw)

def SsQ.norm(own9, x, fine, h, live, room, v, term, good, other, w, holds, n):
  RfQ.by.word(own9, v, w, h, w0 => Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w0], h)), SsQ.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), SsQ.Helper.run(own9, x, n, Sl.Rt.norm(), [w0], h))), SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds), holds,
    +a => +hw => norm.open(own9, x, fine, h, live, room, v, a, term, good, other, hw, n))
