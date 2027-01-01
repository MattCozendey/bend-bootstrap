# rt_split.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/rt_split.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./told_own_rt_links.bend as RlQTz
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/rt_links.bend as RlQ
import ../../../../../Compiler/Select/proofs/own/rt_split.bend as MeTz
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Select/proofs/rt_links.bend as Rl
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_layout.bend as Y
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../../../Program/impl.bend as Pg
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Prims/proofs/kit.bend as Nm
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./told_own_sim_node.bend as NdQTz
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ../../../../../Compiler/Select/proofs/sim_array.bend as Sy
import ./told_own_sim_array.bend as SyQTz
import ../../../../../Compiler/Select/proofs/sim_open.bend as Op
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Select/proofs/sim_seen.bend as Sk
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ

def load.fits(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +b: Nat, +v: Nt.Wd,
  e: {Nt.Mem.load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b) == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Nat.fits(b) == True{} : Bool}:
  +end = Nat.mul(Hp.Eng.pages(g), Nt.Page.words())
  Ft.below(b, end, Ow.cap.of(g, end, OwTz.engine(own9, y, q, max, r, g, new, old, live), {==}), K.le.trans(b, 1n+b, end, K.le.succ(b, b, K.le.refl(b)), K.lt.le(b, end, Me9.load.if(Nt.Mem.has(b, Hp.Eng.pages(g)), m, b, v, e))))

def Chained(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +b: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(b, n, r), Hp.Ex(Nt.Wd, t => Hp.Ex(Ss.Here, c => Gc.And({r == Nt.Res.ret{t, SsQ.Here.state(own9, c)} : Nt.Res}, RlQTz.Linked(own9, x, 0n, h, c, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t)))))

def chained.step(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, -b: Nat, -n: Nat, +r: Nt.Res, +q: Nt.Res, +e: {r == q : Nt.Res}, g: Chained(own9, x, h, k, vs, b, n, q)) -> Chained(own9, x, h, k, vs, 1n+b, 1n+n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(Equal.trans(Nt.Res, r, q, Nt.Res.more{}, e, m), lt)}
    case Inr{(t, (c, (m, l)))}:
      Inr{(t, (c, (Equal.trans(Nt.Res, r, q, Nt.Res.ret{t, SsQ.Here.state(own9, c)}, e, m), l)))}

def linked.old(+own9: Ow.Own, -x: Ss.Fix, -need: Nat, h: Ss.Here, c: Ss.Here, -v: Fl.Val, -t: Nt.Wd, +z: Gc.Tree, +w: Nt.Wd, +hw: SsQ.Here.holds(own9, h, z, w), ln: RlQTz.Linked(own9, x, need, h, c, v, t)) -> RlQ.Old.holds(own9, h, c, z, w):
  match h c ln:
    case Ss.Here{+m, _, _, +new, +old} Ss.Here{+mc, _, _, +nc, +oc} Tuple{_, Tuple{Tuple{+keeps, _}, _}}:
      Ow.keep(own9, z, m, new, old, mc, new, old, RlQ.keeps.narrow(own9, m, new, old, mc, nc, oc, keeps), w, hw)

def field.word(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +mc: List<&2, Nt.Wd>, +rc: Gc.Regs, +gc: Hp.Eng, +nc: List<&2, Gc.Spot>, +oc: List<&2, Gc.Spot>, +a: Nat,
  +live: OwTz.Live(own9, y, q, max, Hp.Regs.at(r, a), g, new, old), +eg: {gc == g : Hp.Eng}, +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +i: Nat, +u: Fl.Val,
  o: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Mem.load(mc, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}, Gc.Alt(Ow.Holds(own9, Re.Tree.of(u), mc, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {Re.Tree.of(u) == Gc.Tree.leaf{v} : Gc.Tree}))))) ->
  MeTz.Loaded(own9, Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, t, d, j, uj, i, u):
  (+v, (+e, a1)) = o
  (v, ((%Equal.sym(Hp.Eng, gc, g, eg) : {Nt.Mem.load(mc, Hp.Eng.pages(_), Nt.Wd.ptr{t, d, j, uj}, i) == Some{v} : Maybe<&2, Nt.Wd>}; e : {Nt.State.exp(SsQ.Here.state(own9, Ss.Here{mc, rc, gc, nc, oc}), Nt.Exp.load{Nt.Exp.imm{Nt.Wd.ptr{t, d, j, uj}}, i}, Nil{}) == Some{v} : Maybe<&2, Nt.Wd>}),
    (ShQ.load.holds(own9, Re.Tree.of(u), mc, new, old, v, t, Sp.tree.value(u), a1), load.fits(own9, y, q, max, mc, Hp.Regs.at(r, a), g, new, old, live, Nat.add(i, j), v, e))))

def field.load(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +need: Nat, h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), c: Ss.Here, -v: Fl.Val, -t0: Nt.Wd, +ln: RlQTz.Linked(own9, x, need, h, c, v, t0), +t: Nt.Cell, +d: Bool, +j: Nat, +uj: Bool, +zs: Gc.Tree,
  +hw: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, j, uj}), +i: Nat, +u: Fl.Val, +at: {Hp.Tree.at(zs, i) == Some{Re.Tree.of(u)} : Maybe<&2, Gc.Tree>}) -> MeTz.Loaded(own9, h, c, t, d, j, uj, i, u):
  match x fine h c ln:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{_, Tuple{Tuple{+keeps, Tuple{eg, _}}, Tuple{Tuple{low, nd}, _}}}:
      +a = Gc.Regs.hp(rc)
      +live = OwTz.up(own9, y, layout, q, max, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live0), a, low, Me9.up.room(need, Gc.Regs.hp(r), a, Fl.Split.room(), Hp.Regs.most(y, r), nd, room))
      field.word(own9, y, q, max, m, r, g, new, old, mc, rc, gc, nc, oc, a, live, eg, t, d, j, uj, i, u,
          OwTz.load(own9, y, layout, q, max, mc, Hp.Regs.at(r, a), g, new, old, live, t, d, zs, Nt.Wd.ptr{t, d, j, uj}, RkQ.ptr.cell(own9, t, d, zs, mc, new, old, j, uj, Ow.keep(own9, Gc.Tree.cell{t, d, zs}, m, new, old, mc, new, old, RlQ.keeps.narrow(own9, m, new, old, mc, nc, oc, keeps), Nt.Wd.ptr{t, d, j, uj}, hw)), i, Re.Tree.of(u), at))

def chain.go(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +t2: Nt.Wd, +c2: Ss.Here,
  +part: {Nt.State.exp(SsQ.Here.state(own9, c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  +e: {Nt.State.cell(SsQ.Here.state(own9, c), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{t2, SsQ.Here.state(own9, c2)} : Nt.Made}, ln: RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2) -> Chained(own9, x, h, k, vs, i, p, MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) ->
  Chained(own9, x, h, k, vs, 1n+i, n, MeTz.Chain(own9, x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  match n:
    case 0n:
      Inl{(MeTz.chain.next(own9, x, 0n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e), {==})}
    case 1n+(+p):
      +ls6 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2] : List<&2, Nt.Wd>}
      chained.step(own9, x, h, k, vs, i, p, MeTz.Chain(own9, x, 1n+p, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2),
        Equal.trans(Nt.Res, MeTz.Chain(own9, x, 1n+p, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c), Nt.Ins.run(1n+p, Rt.Go(Rt.Rt.chain(), [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)]), ls6, SsQ.Here.state(own9, c2), Ss.Fix.fs(x)), MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2),
          MeTz.chain.next(own9, x, 1n+p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c, v, t2, c2, some, part, e),
          Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.L(0n), Rt.L(4n), Rt.L(2n), Rt.L(5n)], ls6, SsQ.Here.state(own9, c2), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2], MeTz.jump.words(own9, c2, Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}, t2))),
        ih(p, c2, t2, ln))

def chain.made(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +v: Nt.Wd, +u: Fl.Val, +dr: {Me9.Drop(i, vs) == Fl.Val.con{u, Me9.Drop(1n+i, vs)} : Fl.Val},
  +part: {Nt.State.exp(SsQ.Here.state(own9, c), Nt.Exp.load{Rt.Plus(Rt.L(0n), Rt.L(4n)), 0n}, [Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: RlQTz.Link.made(own9, x, Me9.Cells(i), h, c, u, Fl.Val.chain(Me9.Drop(1n+i, vs)), v, t), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2) -> Chained(own9, x, h, k, vs, i, p, MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) -> Chained(own9, x, h, k, vs, 1n+i, n, MeTz.Chain(own9, x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+t2, (+c2, (e, ln))) = made
  chain.go(own9, n, x, h, k, m0, d, j, uj, vs, i, some, t, c, v, t2, c2, part, e, (%Equal.sym(Fl.Val, Me9.Drop(i, vs), Fl.Val.con{u, Me9.Drop(1n+i, vs)}, dr) : RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(_), t2); ln : RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2)), ih)

def chain.loaded(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +ln: RlQTz.Linked(own9, x, 2n+Me9.Cells(i), h, c, Fl.Val.chain(Me9.Drop(1n+i, vs)), t), +u: Fl.Val, +dr: {Me9.Drop(i, vs) == Fl.Val.con{u, Me9.Drop(1n+i, vs)} : Fl.Val},
  +tu: Ss.T(Fl.Val.is_term(u)), +gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), l: MeTz.Loaded(own9, h, c, Nt.Cell.ctor{k, m0}, d, j, uj, i, u), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2) -> Chained(own9, x, h, k, vs, i, p, MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) -> Chained(own9, x, h, k, vs, 1n+i, n, MeTz.Chain(own9, x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+v, (e, (hv, fits))) = l
  +ls5 = {[Nt.Wd.adr{j}, Nt.Wd.num{1n+i}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, Nt.Wd.num{i}] : List<&2, Nt.Wd>}
  chain.made(own9, n, x, h, k, m0, d, j, uj, vs, i, some, t, c, v, u, dr,
    MeTz.exp.part(own9, c, Nt.Cell.ctor{k, m0}, d, j, uj, i, ls5, v, RkQ.exp.loc(own9, c, 0n, ls5, Nt.Wd.adr{j}, {==}), RkQ.exp.loc(own9, c, 4n, ls5, Nt.Wd.num{i}, {==}), fits, MeTz.part.exp(own9, c, Nt.Cell.ctor{k, m0}, d, j, uj, i, ls5, v, e)),
    RlQTz.link.step(own9, x, fine, Me9.Cells(i), h, live0, room, c, u, Fl.Val.chain(Me9.Drop(1n+i, vs)), v, t, ln, hv, tu, gu, Sg.chain.term(Me9.Drop(1n+i, vs)), Sg.chain.good(Me9.Drop(1n+i, vs), Me9.drop.good(1n+i, vs, good))), ih)

def chain.field(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +hw: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +i: Nat, +some: Gc.Le(1n+i, 15n), +t: Nt.Wd, +c: Ss.Here, +ln: RlQTz.Linked(own9, x, 2n+Me9.Cells(i), h, c, Fl.Val.chain(Me9.Drop(1n+i, vs)), t), f: Me9.Field.is(vs, i), ih: @+p: Nat -> @+c2: Ss.Here -> @+t2: Nt.Wd -> RlQTz.Linked(own9, x, Me9.Cells(i), h, c2, Fl.Val.chain(Me9.Drop(i, vs)), t2) -> Chained(own9, x, h, k, vs, i, p, MeTz.Chain(own9, x, p, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t2, c2))) ->
  Chained(own9, x, h, k, vs, 1n+i, n, MeTz.Chain(own9, x, n, j, 1n+i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+u, (at, (dr, (tu, gu)))) = f
  chain.loaded(own9, n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, i, some, t, c, ln, u, dr, tu, gu,
    field.load(own9, x, fine, 2n+Me9.Cells(i), h, live0, room, c, Fl.Val.chain(Me9.Drop(1n+i, vs)), t, ln, Nt.Cell.ctor{k, m0}, d, j, uj, Re.Val.tree(vs, True{}), hw, i, u, Sm.tree.at(vs, i, u, at)), ih)

def chain.end(+own9: Ow.Own, +n: Nat, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +t: Nt.Wd, +c: Ss.Here, made: RlQTz.Link.made(own9, x, 0n, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t)) ->
  Chained(own9, x, h, k, vs, 0n, n, MeTz.Chain(own9, x, n, j, 0n, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  (+t2, (+c2, (e, ln))) = made
  Inr{(t2, (c2, (MeTz.chain.last(own9, x, n, j, uj, k, m0, d, t, c, t2, c2, e), ln)))}

def chain.run(+own9: Ow.Own, i: Nat, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +m0: Nat, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})),
  +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.ctor{k, m0}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}), +le: Gc.Le(i, Fl.Val.length(vs)), +t: Nt.Wd, +c: Ss.Here, +ln: RlQTz.Linked(own9, x, Me9.Cells(i), h, c, Fl.Val.chain(Me9.Drop(i, vs)), t)) ->
  Chained(own9, x, h, k, vs, i, n, MeTz.Chain(own9, x, n, j, i, Nt.Wd.ptr{Nt.Cell.ctor{k, m0}, d, j, uj}, t, c)):
  match i:
    case 0n:
      chain.end(own9, n, x, h, k, m0, d, j, uj, vs, t, c, RlQTz.link.step(own9, x, fine, 0n, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, MeTz.lab.old(own9, h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))
    case 1n+(+p):
      chain.field(own9, n, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, hw, p, K.le.trans(1n+p, Fl.Val.length(vs), 15n, le, few), t, c, ln, Me9.field.is(vs, p, good, K.le.lt(p, Fl.Val.length(vs), le)),
        +p2 => +c2 => +t2 => +ln2 => chain.run(own9, p, p2, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.trans(p, 1n+p, Fl.Val.length(vs), K.le.succ(p, p, K.le.refl(p)), le), t2, c2, ln2))

def linked.less(+own9: Ow.Own, +a: Nat, +b: Nat, +le: Gc.Le(b, a), x: Ss.Fix, h: Ss.Here, c: Ss.Here, +v: Fl.Val, +t: Nt.Wd, ln: RlQTz.Linked(own9, x, a, h, c, v, t)) -> RlQTz.Linked(own9, x, b, h, c, v, t):
  match h c ln:
    case Ss.Here{_, +r, _, _, _} Ss.Here{_, +rc, _, _, _} Tuple{live, Tuple{after, Tuple{Tuple{low, nd}, rest}}}:
      (live, (after, ((low, K.le.trans(Nat.add(b, Gc.Regs.hp(rc)), Nat.add(a, Gc.Regs.hp(rc)), Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Y.le.right(b, a, Gc.Regs.hp(rc), le), nd)), rest)))

def chained.more(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, +a: Nat, +b: Nat, +le: Gc.Le(a, b), +n: Nat, -r: Nt.Res, g: Chained(own9, x, h, k, vs, a, n, r)) -> Chained(own9, x, h, k, vs, b, n, r):
  match g:
    case Inl{(m, lt)}:
      Inl{(m, K.lt.le.lt(n, a, b, lt, le))}
    case Inr{o}:
      Inr{o}

def chained.eq(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: List<&2, Word(8n)>, -vs: Fl.Val, -b: Nat, -n: Nat, -r: Nt.Res, -q: Nt.Res, e: {r == q : Nt.Res}, g: Chained(own9, x, h, k, vs, b, n, q)) -> Chained(own9, x, h, k, vs, b, n, r):
  %Equal.sym(Nt.Res, r, q, e) : Chained(own9, x, h, k, vs, b, n, _)
  g

def label.made(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +b: Nat, +need: Nat, +h: Ss.Here, +c: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +e: Nt.Exp, +f: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.Wd, g1: {Nt.State.exp(SsQ.Here.state(own9, c), e, ls) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>},
  g2: {Nt.State.exp(SsQ.Here.state(own9, c), f, ls) == Some{t} : Maybe<&2, Nt.Wd>}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>}, made: RlQTz.Link.made(own9, x, need, h, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t)) ->
  Chained(own9, x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x))):
  (+t2, (+c2, (m, ln))) = made
  Inr{(t2, (c2, (Equal.trans(Nt.Res, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Nt.Exp.loc{i}}, Nt.Wds.snoc(ls, t2), SsQ.Here.state(own9, c2), Ss.Fix.fs(x)), Nt.Res.ret{t2, SsQ.Here.state(own9, c2)},
      MeTz.two.run(own9, x, n, e, f, Nt.Ins.ret{Nt.Exp.loc{i}}, ls, c, Nt.Wd.lab{k}, t, t2, c2, g1, g2, m),
      Sr.run.ret(n, Nt.Exp.loc{i}, Nt.Wds.snoc(ls, t2), SsQ.Here.state(own9, c2), Ss.Fix.fs(x), t2, RkQ.exp.loc(own9, c2, i, Nt.Wds.snoc(ls, t2), t2, get(t2)))),
    linked.less(own9, need, 0n, K.le.of_zero(need), x, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t2, ln))))}

def label.pair(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +need: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +c: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +e: Nt.Exp, +f: Nt.Exp, +i: Nat, +ls: List<&2, Nt.Wd>, +t: Nt.Wd,
  g1: {Nt.State.exp(SsQ.Here.state(own9, c), e, ls) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(SsQ.Here.state(own9, c), f, ls) == Some{t} : Maybe<&2, Nt.Wd>}, get: @+w: Nt.Wd -> {Nt.Wds.get(Nt.Wds.snoc(ls, w), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ln: RlQTz.Linked(own9, x, 2n+need, h, c, Fl.Val.chain(vs), t)) -> Chained(own9, x, h, k, vs, b, n, Nt.Ins.run(n, Rt.Two(e, f, Nt.Ins.ret{Nt.Exp.loc{i}}), ls, SsQ.Here.state(own9, c), Ss.Fix.fs(x))):
  label.made(own9, x, n, b, need, h, c, k, vs, e, f, i, ls, t, g1, g2, get, RlQTz.link.step(own9, x, fine, need, h, live0, room, c, Fl.Val.lab{k}, Fl.Val.chain(vs), Nt.Wd.lab{k}, t, ln, MeTz.lab.old(own9, h, c, k), {==}, {==}, Sg.chain.term(vs), Sg.chain.good(vs, good)))

def none.pairs(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, [w]) == Some{Nt.Wd.lab{k}} : Maybe<&2, Nt.Wd>}) ->
  Chained(own9, x, h, k, Fl.Val.nil{}, b, n, Nt.Ins.run(n, Rt.Two(e, Me9.Unit.exp(), Nt.Ins.ret{Rt.L(1n)}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  label.pair(own9, x, fine, n, b, Nu.n30(), h, live0, room, h, k, Fl.Val.nil{}, {==}, e, Me9.Unit.exp(), 1n, [w], Nt.Wd.lab{Me9.Unit.name()}, g, RkQ.exp.imm(own9, h, Nt.Wd.lab{Me9.Unit.name()}, [w]), +t => {==}, RlQTz.link.none(own9, x, h, live0))

def one.made(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), g: {Nt.State.exp(SsQ.Here.state(own9, h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: RlQTz.Link.made(own9, x, Nu.n30(), h, h, u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()})) -> Chained(own9, x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, Me9.One.code(k, e), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+t1, (+c1, (e1, ln1))) = made
  +i = Rt.Two(Rt.Lab(k), Rt.L(1n), Nt.Ins.ret{Rt.L(2n)})
  chained.eq(own9, x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, Me9.One.code(k, e), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, i, [w, t1], SsQ.Here.state(own9, c1), Ss.Fix.fs(x)),
    MeTz.two.run(own9, x, n, e, Me9.Unit.exp(), i, [w], h, v, Nt.Wd.lab{Me9.Unit.name()}, t1, c1, g, RkQ.exp.imm(own9, h, Nt.Wd.lab{Me9.Unit.name()}, [w]), e1),
    label.pair(own9, x, fine, n, b, Nu.n28(), h, live0, room, c1, k, Fl.Val.con{u, Fl.Val.nil{}}, good, Rt.Lab(k), Rt.L(1n), 2n, [w, t1], t1, RkQ.exp.imm(own9, c1, Nt.Wd.lab{k}, [w, t1]), RkQ.exp.loc(own9, c1, 1n, [w, t1], t1, {==}), +t => {==}, ln1))

def one.pairs(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.nil{}}, Re.Place.fields{})), g: {Nt.State.exp(SsQ.Here.state(own9, h), e, [w]) == Some{v} : Maybe<&2, Nt.Wd>},
  +hv: SsQ.Here.holds(own9, h, Re.Tree.of(u), v)) -> Chained(own9, x, h, k, Fl.Val.con{u, Fl.Val.nil{}}, b, n, Nt.Ins.run(n, Me9.One.code(k, e), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  one.made(own9, x, fine, n, b, h, live0, room, k, w, e, u, v, good, g,
    RlQTz.link.step(own9, x, fine, Nu.n30(), h, live0, room, h, u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()}, RlQTz.link.none(own9, x, h, live0), MeTz.old.self(own9, h, Re.Tree.of(u), v, hv), Rk.field.term(u, Fl.Val.nil{}, good), Rk.field.good(u, Fl.Val.nil{}, good), {==}, {==}))

def two.last(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), +t1: Nt.Wd, +c1: Ss.Here, +q: {Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)) == Nt.Ins.run(n, Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w, t1], SsQ.Here.state(own9, c1), Ss.Fix.fs(x)) : Nt.Res}, g: {Nt.State.exp(SsQ.Here.state(own9, c1), e, [w, t1]) == Some{v} : Maybe<&2, Nt.Wd>},
  made: RlQTz.Link.made(own9, x, Nu.n28(), h, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1)) -> Chained(own9, x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+t2, (+c2, (e2, ln2))) = made
  chained.eq(own9, x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], SsQ.Here.state(own9, c2), Ss.Fix.fs(x)),
    Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w, t1], SsQ.Here.state(own9, c1), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1, t2], SsQ.Here.state(own9, c2), Ss.Fix.fs(x)), q,
      MeTz.two.run(own9, x, n, e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}), [w, t1], c1, v, t1, t2, c2, g, RkQ.exp.loc(own9, c1, 1n, [w, t1], t1, {==}), e2)),
    label.pair(own9, x, fine, n, b, Nu.n26(), h, live0, room, c2, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, good, Rt.Lab(k), Rt.L(2n), 3n, [w, t1, t2], t2, RkQ.exp.imm(own9, c2, Nt.Wd.lab{k}, [w, t1, t2]), RkQ.exp.loc(own9, c2, 2n, [w, t1, t2], t2, {==}), +t => {==}, ln2))

def two.made(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), g1: @+c: Ss.Here -> @+t: Nt.Wd -> {Nt.State.exp(SsQ.Here.state(own9, c), e, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(SsQ.Here.state(own9, h), f, [w]) == Some{v2} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(own9, h, Re.Tree.of(u), v),
  made: RlQTz.Link.made(own9, x, Nu.n30(), h, h, u2, Fl.Val.lab{Me9.Unit.name()}, v2, Nt.Wd.lab{Me9.Unit.name()})) -> Chained(own9, x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  (+t1, (+c1, (e1, +ln1))) = made
  two.last(own9, x, fine, n, b, h, live0, room, k, w, e, f, u, u2, v, good, t1, c1, MeTz.two.run(own9, x, n, f, Me9.Unit.exp(), Rt.Two(e, Rt.L(1n), Rt.Two(Rt.Lab(k), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)})), [w], h, v2, Nt.Wd.lab{Me9.Unit.name()}, t1, c1, g2, RkQ.exp.imm(own9, h, Nt.Wd.lab{Me9.Unit.name()}, [w]), e1), g1(c1, t1),
    RlQTz.link.step(own9, x, fine, Nu.n28(), h, live0, room, c1, u, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), v, t1, ln1, linked.old(own9, x, Nu.n30(), h, c1, Fl.Val.chain(Fl.Val.con{u2, Fl.Val.nil{}}), t1, Re.Tree.of(u), v, hv, ln1),
      Rk.field.term(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Rk.field.good(u, Fl.Val.con{u2, Fl.Val.nil{}}, good), Sg.chain.term(Fl.Val.con{u2, Fl.Val.nil{}}), Sg.chain.good(Fl.Val.con{u2, Fl.Val.nil{}}, Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good))))

def two.pairs(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +w: Nt.Wd, +e: Nt.Exp, +f: Nt.Exp, +u: Fl.Val, +u2: Fl.Val, +v: Nt.Wd, +v2: Nt.Wd, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), g1: @+c: Ss.Here -> @+t: Nt.Wd -> {Nt.State.exp(SsQ.Here.state(own9, c), e, [w, t]) == Some{v} : Maybe<&2, Nt.Wd>}, g2: {Nt.State.exp(SsQ.Here.state(own9, h), f, [w]) == Some{v2} : Maybe<&2, Nt.Wd>}, +hv: SsQ.Here.holds(own9, h, Re.Tree.of(u), v),
  +hv2: SsQ.Here.holds(own9, h, Re.Tree.of(u2), v2)) -> Chained(own9, x, h, k, Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, b, n, Nt.Ins.run(n, Me9.Two.code(k, e, f), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x))):
  +more = Rk.field.rest(u, Fl.Val.con{u2, Fl.Val.nil{}}, good)
  two.made(own9, x, fine, n, b, h, live0, room, k, w, e, f, u, u2, v, v2, good, g1, g2, hv,
    RlQTz.link.step(own9, x, fine, Nu.n30(), h, live0, room, h, u2, Fl.Val.lab{Me9.Unit.name()}, v2, Nt.Wd.lab{Me9.Unit.name()}, RlQTz.link.none(own9, x, h, live0), MeTz.old.self(own9, h, Re.Tree.of(u2), v2, hv2), Rk.field.term(u2, Fl.Val.nil{}, more), Rk.field.good(u2, Fl.Val.nil{}, more), {==}, {==}))

def chain.start(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n)) -> RlQTz.Linked(own9, x, Me9.Cells(Fl.Val.length(vs)), h, h, Fl.Val.chain(Me9.Drop(Fl.Val.length(vs), vs)), Nt.Wd.lab{Me9.Unit.name()}):
  %Equal.sym(Fl.Val, Me9.Drop(Fl.Val.length(vs), vs), Fl.Val.nil{}, Me9.drop.all(vs, good)) : RlQTz.Linked(own9, x, Me9.Cells(Fl.Val.length(vs)), h, h, Fl.Val.chain(_), Nt.Wd.lab{Me9.Unit.name()})
  linked.less(own9, Fl.Split.room(), Me9.Cells(Fl.Val.length(vs)), Me9.cells.le(Fl.Val.length(vs), 15n, few), x, h, h, Fl.Val.lab{Me9.Unit.name()}, Nt.Wd.lab{Me9.Unit.name()}, RlQTz.link.none(own9, x, h, live0))

def cell.go(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +d: Bool, +j: Nat, +uj: Bool, +vs: Fl.Val, +good: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), +few: Gc.Le(Fl.Val.length(vs), 15n), +hw: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, Re.Val.tree(vs, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj}),
  +u: Fl.Val, l: MeTz.Loaded(own9, h, h, Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj, 0n, u)) -> Chained(own9, x, h, k, vs, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj}, h)):
  match n l:
    case 0n _:
      Inl{(MeTz.cell.run(own9, x, 0n, k, Fl.Val.length(vs), d, j, uj, h), {==})}
    case 1n+(+p) Tuple{+v, Tuple{e, Tuple{_, fits}}}:
      +m0 = Fl.Val.length(vs)
      +w = {Nt.Wd.ptr{Nt.Cell.ctor{k, Fl.Val.length(vs)}, d, j, uj} : Nt.Wd}
      chained.more(own9, x, h, k, vs, 1n+m0, Me9.Split.steps(x), K.le.trans(1n+m0, Nu.n16(), Me9.Split.steps(x), few, K.le.add(Nu.n16(), Ss.Far(x))), 1n+p, MeTz.Split(own9, x, 1n+p, w, h),
        chained.step(own9, x, h, k, vs, m0, p, MeTz.Split(own9, x, 1n+p, w, h), MeTz.Chain(own9, x, p, j, m0, w, Nt.Wd.lab{Me9.Unit.name()}, h),
          Equal.trans(Nt.Res, MeTz.Split(own9, x, 1n+p, w, h), Nt.Ins.run(1n+p, Me9.Split.cell(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.Chain(own9, x, p, j, m0, w, Nt.Wd.lab{Me9.Unit.name()}, h), MeTz.cell.run(own9, x, 1n+p, k, m0, d, j, uj, h),
            Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.chain()}, [Rt.Op1(Nt.Op.adr{}, Rt.L(0n)), Nt.Exp.op{Nt.Op.size{}, Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(0n)}, Rt.L(0n), Me9.Unit.exp()], [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), [Nt.Wd.adr{j}, Nt.Wd.num{m0}, w, Nt.Wd.lab{Me9.Unit.name()}], MeTz.cell.words(own9, h, k, m0, d, j, uj, v, few, fits, e))),
          chain.run(own9, m0, p, x, fine, h, live0, room, k, m0, d, j, uj, vs, good, few, hw, K.le.refl(m0), Nt.Wd.lab{Me9.Unit.name()}, h, chain.start(own9, x, h, live0, vs, good, few))))

def split.zero(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h)) -> Chained(own9, x, h, Nt.Name.zero(), Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.nat{0n}, h)):
  +w = {Nt.Wd.nat{0n} : Nt.Wd}
  chained.eq(own9, x, h, Nt.Name.zero(), Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, {==}), MeTz.if.run(own9, x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Me9.Split.wnil(), w, h, {==}))))),
    none.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Nt.Name.zero(), w, Rt.Lab(Nt.Name.zero()), RkQ.exp.imm(own9, h, Nt.Wd.lab{Nt.Name.zero()}, [w])))

def split.wnil(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h)) -> Chained(own9, x, h, Pg.Program.name.wnil(), Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.word{0n, WNil{}}, h)):
  +w = {Nt.Wd.word{0n, WNil{}} : Nt.Wd}
  chained.eq(own9, x, h, Pg.Program.name.wnil(), Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wnil(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Me9.Split.wnil(), w, h, {==}), MeTz.if.run(own9, x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Me9.Split.other(), w, h, {==})))))),
    none.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Pg.Program.name.wnil(), w, Rt.Lab(Pg.Program.name.wnil()), RkQ.exp.imm(own9, h, Nt.Wd.lab{Pg.Program.name.wnil()}, [w])))

def split.succ(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +m: Nat, +fits: Ss.T(Nt.Nat.fits(m))) -> Chained(own9, x, h, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{m}, Fl.Val.nil{}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.nat{1n+m}, h)):
  +w = {Nt.Wd.nat{1n+m} : Nt.Wd}
  chained.eq(own9, x, h, Nt.Name.succ(), Fl.Val.con{Fl.Val.nat{m}, Fl.Val.nil{}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), MeTz.if.run(own9, x, n, True{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, {==})),
    one.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Nt.Name.succ(), w, Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}, Fl.Val.nat{m}, Nt.Wd.nat{m}, Me9.fields.one(Fl.Val.nat{m}, {==}, fits), MeTz.field.exp(own9, h, Nt.Name.succ(), 0n, w, Nt.Wd.nat{m}, {==}, {==}, {==}, {==}), SpQ.flat.holds(own9, Fl.Val.nat{m}, h, fits)))

def split.u32(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +u: Word(Nu.n32())) -> Chained(own9, x, h, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{Nu.n32(), u}, Fl.Val.nil{}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.u32{u}, h)):
  +w = {Nt.Wd.u32{u} : Nt.Wd}
  chained.eq(own9, x, h, Nt.Name.u32(), Fl.Val.con{Fl.Val.word{Nu.n32(), u}, Fl.Val.nil{}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, {==}), MeTz.if.run(own9, x, n, True{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, {==})))),
    one.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Nt.Name.u32(), w, Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}, Fl.Val.word{Nu.n32(), u}, Nt.Wd.word{Nu.n32(), u}, Me9.fields.one(Fl.Val.word{Nu.n32(), u}, {==}, {==}), MeTz.field.exp(own9, h, Nt.Name.u32(), 0n, w, Nt.Wd.word{Nu.n32(), u}, {==}, {==}, {==}, {==}), SpQ.flat.holds(own9, Fl.Val.word{Nu.n32(), u}, h, {==})))

def split.wcon(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +m: Nat, +b: Bool, +u: Word(m), +fits: Ss.T(Nat.is_le(m, Nu.n32()))) -> Chained(own9, x, h, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.word{1n+m, WCon{b, u}}, h)):
  +w = {Nt.Wd.word{1n+m, WCon{b, u}} : Nt.Wd}
  chained.eq(own9, x, h, Pg.Program.name.wcon(), Fl.Val.con{Fl.Val.bool(b), Fl.Val.con{Fl.Val.word{m, u}, Fl.Val.nil{}}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, {==}), MeTz.if.run(own9, x, n, True{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, {==}))),
    two.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Pg.Program.name.wcon(), w, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}, Fl.Val.bool(b), Fl.Val.word{m, u}, Nt.Wd.ctor{Nt.Name.bool(b)}, Nt.Wd.word{m, u},
      Me9.fields.two(b, m, u, fits), +c => +t => MeTz.field.exp2(own9, c, Pg.Program.name.wcon(), 0n, w, t, Nt.Wd.ctor{Nt.Name.bool(b)}, {==}, {==}, {==}, {==}), MeTz.field.exp(own9, h, Pg.Program.name.wcon(), 1n, w, Nt.Wd.word{m, u}, {==}, {==}, {==}, {==}),
      MeTz.bool.holds(own9, b, h), SpQ.flat.holds(own9, Fl.Val.word{m, u}, h, fits)))

def name.zero(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == True{} : Bool}) -> Chained(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, Me9.label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, Me9.label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Nt.Name.zero()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, Me9.label.no(k, Nt.Name.u32(), 0n)), MeTz.if.run(own9, x, n, True{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Me9.Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), True{}, e1)))))),
        none.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, k, w, Rt.Lab(Nt.Name.zero()), MeTz.label.exp(own9, h, Nt.Name.zero(), k, w, Nm.name.eq(k, Nt.Name.zero(), e1))))

def name.wnil(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == True{} : Bool}) -> Chained(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, Me9.label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, Me9.label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, Me9.label.no(k, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wnil(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Rt.Two.label(Pg.Program.name.wnil()), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Me9.Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), False{}, e1)), MeTz.if.run(own9, x, n, True{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Me9.Split.other(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Pg.Program.name.wnil()), True{}, e2))))))),
        none.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, k, w, Rt.Lab(Pg.Program.name.wnil()), MeTz.label.exp(own9, h, Pg.Program.name.wnil(), k, w, Nm.name.eq(k, Pg.Program.name.wnil(), e2))))

def name.other(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool}) -> Chained(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.ctor{k}, h)):
  +w = {Nt.Wd.ctor{k} : Nt.Wd}
  chained.eq(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Equal.trans(Nt.Res, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.split.word(own9, x, n, w, h, {==}, {==}, {==}), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.succ(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.succ(), 1n}, Me9.One.code(Nt.Name.succ(), Nt.Exp.field{Nt.Name.succ(), Rt.L(0n), 0n}), Me9.Split.wcon(), w, h, Me9.label.no(k, Nt.Name.succ(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.wcon(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Pg.Program.name.wcon(), 2n}, Me9.Two.code(Pg.Program.name.wcon(), Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 0n}, Nt.Exp.field{Pg.Program.name.wcon(), Rt.L(0n), 1n}), Me9.Split.u32(), w, h, Me9.label.no(k, Pg.Program.name.wcon(), 1n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.u32(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.exact{Nt.Name.u32(), 1n}, Me9.One.code(Nt.Name.u32(), Nt.Exp.field{Nt.Name.u32(), Rt.L(0n), 0n}), Me9.Split.zero(), w, h, Me9.label.no(k, Nt.Name.u32(), 0n)), Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Split.zero(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.wnil(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Split.other(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.if.run(own9, x, n, False{}, Nt.Test.ctor{Nt.Name.zero()}, Rt.Two.label(Nt.Name.zero()), Me9.Split.wnil(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Nt.Name.zero()), False{}, e1)), MeTz.if.run(own9, x, n, False{}, Nt.Test.ctor{Pg.Program.name.wnil()}, Rt.Two.label(Pg.Program.name.wnil()), Me9.Split.other(), w, h, Equal.cong(Bool, Maybe<&2, Bool>, o => Some{o}, Sd.Name.is_eq(k, Pg.Program.name.wnil()), False{}, e2))))))),
    none.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, k, w, Rt.Op1(Nt.Op.label{}, Rt.L(0n)), RkQ.exp.op(own9, h, Nt.Op.label{}, Rt.L(0n), Sl.Exp.any(), [w], w, Nt.Wd.none{}, Some{Nt.Wd.lab{k}}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), RkQ.exp.imm(own9, h, Nt.Wd.none{}, [w]), {==})))

def name.if(+own9: Ow.Own, b1: Bool, b2: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +e1: {Sd.Name.is_eq(k, Nt.Name.zero()) == b1 : Bool}, +e2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == b2 : Bool}) ->
  Chained(own9, x, h, k, Fl.Val.nil{}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Nt.Wd.ctor{k}, h)):
  match b1 b2:
    case True{} _:
      name.zero(own9, x, fine, n, h, live0, room, k, e1)
    case False{} True{}:
      name.wnil(own9, x, fine, n, h, live0, room, k, e1, e2)
    case False{} False{}:
      name.other(own9, x, fine, n, h, live0, room, k, e1, e2)

def Ended(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Split.steps(x), n, r), SsQTz.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(Me9.Paired(k, vs)), r))

def Halved(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: List<&2, Word(8n)>, +vs: Fl.Val, +w: Nt.Wd, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Chained(own9, x, h, k, vs, Me9.Split.steps(x), n, r), Gc.And({Me9.Is.one(w) == True{} : Bool}, Ended(own9, x, h, k, vs, n, r)))

def Says(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, c: Maybe<&2, Fl.View>, +w: Nt.Wd, +n: Nat, +r: Nt.Res) -> Data:
  match c:
    case Some{Fl.View{+k, +vs}}:
      Halved(own9, x, h, k, vs, w, n, r)
    case None{}:
      Ss.Fails(r)

def cell.load(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k: List<&2, Word(8n)>, +d: Bool, +j: Nat, +uj: Bool, +c: Fl.Val, +e: Fl.Val, +hw: SsQ.Here.holds(own9, h, Gc.Tree.cell{Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, Re.Val.tree(Fl.Val.con{c, e}, True{})}, Nt.Wd.ptr{Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj})) ->
  MeTz.Loaded(own9, h, h, Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj, 0n, c):
  field.load(own9, x, fine, Fl.Split.room(), h, live0, room, h, Fl.Val.lab{Me9.Unit.name()}, Nt.Wd.lab{Me9.Unit.name()}, RlQTz.link.none(own9, x, h, live0), Nt.Cell.ctor{k, 1n+Fl.Val.length(e)}, d, j, uj, Re.Val.tree(Fl.Val.con{c, e}, True{}), hw, 0n, c, {==})

def node.says(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +u: Fl.Val, +u2: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Re.Place.fields{})), +a: Nat, +s: Nat, +uw: Bool, +p: Nat,
  one: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Op.run(Nt.Op.left{}, Me9.Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u), v))), two: Hp.Ex(Nt.Wd, v => Gc.And({Nt.Op.run(Nt.Op.right{}, Me9.Arr(a, s, 1n+p, uw), Nt.Wd.none{}) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, Re.Tree.of(u2), v)))) ->
  Chained(own9, x, h, Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 1n+p, uw), h)):
  (+v, (+e1, +h1)) = one
  (+v2, (+e2, +h2)) = two
  +w = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}
  +none = {Nt.Wd.none{} : Nt.Wd}
  chained.eq(own9, x, h, Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}}, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, w, h), Nt.Ins.run(n, Me9.Split.node(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), MeTz.arr.run(own9, x, n, a, s, uw, 1n+p, h),
    two.pairs(own9, x, fine, n, Me9.Split.steps(x), h, live0, room, Sl.Name.node(), w, Rt.Op1(Nt.Op.left{}, Rt.L(0n)), Rt.Op1(Nt.Op.right{}, Rt.L(0n)), u, u2, v, v2, good,
      +c => +t => RkQ.exp.op(own9, c, Nt.Op.left{}, Rt.L(0n), Sl.Exp.any(), [w, t], w, none, Some{v}, RkQ.exp.loc(own9, c, 0n, [w, t], w, {==}), RkQ.exp.imm(own9, c, none, [w, t]), e1),
      RkQ.exp.op(own9, h, Nt.Op.right{}, Rt.L(0n), Sl.Exp.any(), [w], w, none, Some{v2}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), RkQ.exp.imm(own9, h, none, [w]), e2), h1, h2))

def Pair.here(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(SsQ.Here.state(own9, h), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]) == Nt.Made{w, SsQ.Here.state(own9, k)} : Nt.Made},
    Gc.And(SsQTz.Here.live(own9, x, k), Gc.And(SsQ.Here.after(own9, 2n, h, k), SsQ.Here.holds(own9, k, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}), w))))))

def pair.tree(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +e: {Gc.Tree.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t]), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest))} == Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u, rest}) : Gc.Tree},
  m: ShQTz.Made.here(own9, x, h, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)))) -> Pair.here(own9, x, h, u, rest, v, t):
  (+w, (+k, (st, (live, (after, holds))))) = m
  (w, (k, (st, (live, (after, (%e : SsQ.Here.holds(own9, k, _, w); holds))))))

def pair.here(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +u: Fl.Val, +rest: Fl.Val, +v: Nt.Wd, +t: Nt.Wd, +hu: SsQ.Here.holds(own9, h, Re.Tree.of(u), v), +hr: SsQ.Here.holds(own9, h, Re.Tree.of(rest), t),
  +t1: Ss.T(Fl.Val.is_term(u)), +g1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +t2: Ss.T(Fl.Val.is_term(rest)), +g2: Ss.T(Re.Val.is_good(rest, Re.Place.value{}))) -> Pair.here(own9, x, h, u, rest, v, t):
  pair.tree(own9, x, h, u, rest, v, t, Rl.pair.tree(u, rest, v, t, RlQ.data.of(own9, h, u, v, hu, t1, g1), RlQ.data.of(own9, h, rest, t, hr, t2, g2)),
    ShQTz.cell(own9, x, fine, h, live, Nt.Cell.pair{Bk.Quan.Q1{}}, [v, t], Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(rest)), RkQ.all.two(own9, h, Re.Tree.of(u), Re.Tree.of(rest), v, t, hu, hr), Unit{}, {==}, room))

def leaf.done(+own9: Ow.Own, +x: Ss.Fix, +n: Nat, +h: Ss.Here, +k: Ss.Here, +after: SsQ.Here.after(own9, 8n, h, k), +w: Nt.Wd, +u: Fl.Val, +v: Nt.Wd, +t1: Nt.Wd, +k1: Ss.Here, +e1: {Nt.State.cell(SsQ.Here.state(own9, k), Nt.Cell.pair{Bk.Quan.Q1{}}, [v, Nt.Wd.lab{Me9.Unit.name()}]) == Nt.Made{t1, SsQ.Here.state(own9, k1)} : Nt.Made}, +a1: SsQ.Here.after(own9, 2n, k, k1),
  two: Pair.here(own9, x, k1, Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Me9.One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1)) -> SsQTz.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(Me9.Paired(Sl.Name.leaf(), Me9.One.of(u))), Nt.Ins.run(n, Me9.Leaf.rest(), [w, v], SsQ.Here.state(own9, k), Ss.Fix.fs(x))):
  (+t2, (+k2, (+e2, (live2, (+a2, holds2))))) = two
  (t2, (k2, (Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Leaf.rest(), [w, v], SsQ.Here.state(own9, k), Ss.Fix.fs(x)), Nt.Ins.run(n, Me9.Leaf.last(), [w, v, t1], SsQ.Here.state(own9, k1), Ss.Fix.fs(x)), Nt.Res.ret{t2, SsQ.Here.state(own9, k2)},
      MeTz.two.run(own9, x, n, Rt.L(1n), Me9.Unit.exp(), Me9.Leaf.last(), [w, v], k, v, Nt.Wd.lab{Me9.Unit.name()}, t1, k1, RkQ.exp.loc(own9, k, 1n, [w, v], v, {==}), RkQ.exp.imm(own9, k, Nt.Wd.lab{Me9.Unit.name()}, [w, v]), e1),
      Equal.trans(Nt.Res, Nt.Ins.run(n, Me9.Leaf.last(), [w, v, t1], SsQ.Here.state(own9, k1), Ss.Fix.fs(x)), Nt.Ins.run(n, Nt.Ins.ret{Rt.L(3n)}, [w, v, t1, t2], SsQ.Here.state(own9, k2), Ss.Fix.fs(x)), Nt.Res.ret{t2, SsQ.Here.state(own9, k2)},
        MeTz.two.run(own9, x, n, Rt.Lab(Sl.Name.leaf()), Rt.L(2n), Nt.Ins.ret{Rt.L(3n)}, [w, v, t1], k1, Nt.Wd.lab{Sl.Name.leaf()}, t1, t2, k2, RkQ.exp.imm(own9, k1, Nt.Wd.lab{Sl.Name.leaf()}, [w, v, t1]), RkQ.exp.loc(own9, k1, 2n, [w, v, t1], t1, {==}), e2),
        Sr.run.ret(n, Rt.L(3n), [w, v, t1, t2], SsQ.Here.state(own9, k2), Ss.Fix.fs(x), t2, RkQ.exp.loc(own9, k2, 3n, [w, v, t1, t2], t2, {==})))),
    (live2, (RkQ.after.join(own9, 12n, Nu.n20(), h, k2, k2, RkQ.after.join(own9, 10n, 2n, h, k1, k2, RkQ.after.join(own9, 8n, 2n, h, k, k1, after, a1), a2), RkQ.after.up(own9, Nu.n20(), k2, k2, ShQ.after.refl(own9, k2))), holds2)))))

def leaf.next(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +k: Ss.Here, +after: SsQ.Here.after(own9, 8n, h, k), +w: Nt.Wd, +u: Fl.Val, +v: Nt.Wd, +good: Ss.T(Re.Val.is_good(Me9.One.of(u), Re.Place.fields{})),
  one: Pair.here(own9, x, k, u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()})) -> SsQTz.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(Me9.Paired(Sl.Name.leaf(), Me9.One.of(u))), Nt.Ins.run(n, Me9.Leaf.rest(), [w, v], SsQ.Here.state(own9, k), Ss.Fix.fs(x))):
  (+t1, (+k1, (+e1, (+live1, (+a1, holds1))))) = one
  leaf.done(own9, x, n, h, k, after, w, u, v, t1, k1, e1, a1, pair.here(own9, x, fine, k1, live1, Sh.room.less(k1, 2n, Nu.n20(), ShQ.room.after(own9, 2n, k, k1, a1, Nu.n22(), ShQ.room.after(own9, 8n, h, k, after, Nu.n24(), room))), Fl.Val.lab{Sl.Name.leaf()}, Fl.Val.chain(Me9.One.of(u)), Nt.Wd.lab{Sl.Name.leaf()}, t1,
    MeTz.lab.holds(own9, k1, Sl.Name.leaf()), holds1, {==}, {==}, Sg.chain.term(Me9.One.of(u)), Sg.chain.good(Me9.One.of(u), good)))

def leaf.then(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +w: Nt.Wd, +u: Fl.Val, +good: Ss.T(Re.Val.is_good(Me9.One.of(u), Re.Place.fields{})), +r: Nt.Res, s: NdQTz.Taken(own9, x, h, Re.Tree.of(u), p, r)) ->
  Ended(own9, x, h, Sl.Name.leaf(), Me9.One.of(u), 1n+p, Me9.Leaf.then(x, p, w, r)):
  match s:
    case Inl{Tuple{e, lt}}:
      %Equal.sym(Nt.Res, r, Nt.Res.more{}, e) : Ended(own9, x, h, Sl.Name.leaf(), Me9.One.of(u), 1n+p, Me9.Leaf.then(x, p, w, _))
      Inl{({==}, K.lt.le.lt(1n+p, 1n+Nd.Leaf.steps(x), Me9.Split.steps(x), lt, Y.le.right(12n, Nu.n16(), Ss.Far(x), {==})))}
    case Inr{Tuple{+v, Tuple{+k, Tuple{e, Tuple{+live, Tuple{+after, hv}}}}}}:
      %Equal.sym(Nt.Res, r, Nt.Res.ret{v, SsQ.Here.state(own9, k)}, e) : Ended(own9, x, h, Sl.Name.leaf(), Me9.One.of(u), 1n+p, Me9.Leaf.then(x, p, w, _))
      Inr{leaf.next(own9, x, fine, 1n+p, h, room, k, after, w, u, v, good, pair.here(own9, x, fine, k, live, Sh.room.less(k, 2n, Nu.n22(), ShQ.room.after(own9, 8n, h, k, after, Nu.n24(), room)), u, Fl.Val.lab{Me9.Unit.name()}, v, Nt.Wd.lab{Me9.Unit.name()}, hv, MeTz.lab.holds(own9, k, Me9.Unit.name()), Rk.field.term(u, Fl.Val.nil{}, good), Rk.field.good(u, Fl.Val.nil{}, good), {==}, {==}))}

def leaf.says(+own9: Ow.Own, n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +room: Ss.Here.room(h, Fl.Split.room()), +u: Fl.Val, +good: Ss.T(Re.Val.is_good(Me9.One.of(u), Re.Place.fields{})), +a: Nat, +s: Nat, +uw: Bool,
  same: @+p: Nat -> NdQTz.Taken(own9, x, h, Re.Tree.of(u), p, SsQ.Helper.run(own9, x, p, Sl.Rt.leaf(), [Me9.Arr(a, s, 0n, uw)], h))) -> Ended(own9, x, h, Sl.Name.leaf(), Me9.One.of(u), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 0n, uw), h)):
  match n:
    case 0n:
      Inl{(MeTz.arr.run(own9, x, 0n, a, s, uw, 0n, h), {==})}
    case 1n+(+p):
      +w = {Nt.Wd.arr{a, s, 0n, uw} : Nt.Wd}
      +r = SsQ.Helper.run(own9, x, p, Sl.Rt.leaf(), [w], h)
      %Equal.sym(Nt.Res, MeTz.Split(own9, x, 1n+p, w, h), Me9.Leaf.then(x, p, w, r),
        Equal.trans(Nt.Res, MeTz.Split(own9, x, 1n+p, w, h), Nt.Ins.run(1n+p, Me9.Split.leaf(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Me9.Leaf.then(x, p, w, r), MeTz.arr.run(own9, x, 1n+p, a, s, uw, 0n, h),
          Sr.run.call(p, Sl.Rt.leaf(), [Rt.L(0n)], Me9.Leaf.rest(), [w], SsQ.Here.state(own9, h), Ss.Fix.fs(x), [w], r, RkQ.exps.con(own9, h, Rt.L(0n), Nil{}, [w], w, Nil{}, RkQ.exp.loc(own9, h, 0n, [w], w, {==}), RkQ.exps.nil(own9, h, [w])), {==}))) : Ended(own9, x, h, Sl.Name.leaf(), Me9.One.of(u), 1n+p, _)
      leaf.then(own9, x, fine, p, h, room, w, u, good, r, same(p))

def leaf.open(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +uw: Bool, +dir: Ah.Dir.of(Sy.Here.mem(h), ds),
  +ek: {k0 == Sl.Name.leaf() : List<&2, Word(8n)>}, +r: Me9.Fields.arr(ds, a, s, 0n, k0, us, d), f: Hp.Ex(Fl.Val, u => {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val})) -> Ended(own9, x, h, k0, us, n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 0n, uw), h)):
  (+u, e0) = f
  +e = {e0 : {us == Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}}
  +one = {Fl.Val.con{u, Fl.Val.nil{}} : Fl.Val}
  +g2 = {(%e : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(one, Re.Place.fields{}))}
  +r1 = {(%e : Me9.Fields.arr(ds, a, s, 0n, k0, _, d); r) : Me9.Fields.arr(ds, a, s, 0n, k0, one, d)}
  +r2 = {(%ek : Me9.Fields.arr(ds, a, s, 0n, _, one, d); r1) : Me9.Fields.arr(ds, a, s, 0n, Sl.Name.leaf(), one, d)}
  %Equal.sym(Fl.Val, us, one, e) : Ended(own9, x, h, k0, _, n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 0n, uw), h))
  %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.leaf(), ek) : Ended(own9, x, h, _, one, n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 0n, uw), h))
  +dir2 = {(%Me9.mem.same(h) : Ah.Dir.of(_, ds); dir) : Ah.Dir.of(Sf.Here.mem(h), ds)}
  leaf.says(own9, n, x, fine, h, room, u, g2, a, s, uw, +p => NdQTz.leaf(own9, x, fine, h, live0, Sh.room.less(h, 8n, Nu.n24(), room), d, Re.Tree.of(u), Nt.Wd.arr{a, s, 0n, uw}, (ds, (a, (s, (0n, (uw, ({==}, (dir2, r2))))))), p))

def node.open(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +uw: Bool, +p: Nat, +dir: Ah.Dir.of(Sy.Here.mem(h), ds),
  +ek: {k0 == Sl.Name.node() : List<&2, Word(8n)>}, +r: Me9.Fields.arr(ds, a, s, 1n+p, k0, us, d), f: Hp.Ex(Fl.Val, u => Hp.Ex(Fl.Val, v => {us == Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}} : Fl.Val}))) -> Chained(own9, x, h, k0, us, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 1n+p, uw), h)):
  (+u, (+u2, e0)) = f
  +e = {e0 : {us == Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}} : Fl.Val}}
  +two = {Fl.Val.con{u, Fl.Val.con{u2, Fl.Val.nil{}}} : Fl.Val}
  +zs = Re.Val.tree(two, True{})
  +w = {Nt.Wd.arr{a, s, 1n+p, uw} : Nt.Wd}
  +g2 = {(%e : Ss.T(Re.Val.is_good(_, Re.Place.fields{})); good) : Ss.T(Re.Val.is_good(two, Re.Place.fields{}))}
  +r1 = {(%e : Me9.Fields.arr(ds, a, s, 1n+p, k0, _, d); r) : Me9.Fields.arr(ds, a, s, 1n+p, k0, two, d)}
  +r2 = {(%ek : Me9.Fields.arr(ds, a, s, 1n+p, _, two, d); r1) : Me9.Fields.arr(ds, a, s, 1n+p, Sl.Name.node(), two, d)}
  +fl = {(ds, (a, (s, (1n+p, (uw, ({==}, (dir, r2))))))) : Ah.Flat(Gc.Tree.cell{Sy.Node(), d, zs}, Sy.Here.mem(h), w)}
  %Equal.sym(Fl.Val, us, two, e) : Chained(own9, x, h, k0, _, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 1n+p, uw), h))
  %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), ek) : Chained(own9, x, h, _, two, Me9.Split.steps(x), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 1n+p, uw), h))
  node.says(own9, x, fine, n, h, live0, room, u, u2, g2, a, s, uw, p, SyQTz.half.here(own9, x, h, live0, True{}, w, d, zs, Re.Tree.of(u), fl, {==}), SyQTz.half.here(own9, x, h, live0, False{}, w, d, zs, Re.Tree.of(u2), fl, {==}))

def flat.says(+own9: Ow.Own, k: Nat, +a: Nat, +s: Nat, +uw: Bool, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +us: Fl.Val, +good: Ss.T(Re.Val.is_good(us, Re.Place.fields{})), +d: Bool, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(Sy.Here.mem(h), ds), +r: Me9.Fields.arr(ds, a, s, k, k0, us, d), rr: Me9.Roomy(h, Me9.Arr(a, s, k, uw))) ->
  Halved(own9, x, h, k0, us, Me9.Arr(a, s, k, uw), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, k, uw), h)):
  match k rr:
    case 0n Inl{no}:
      K.ft(Halved(own9, x, h, k0, us, Me9.Arr(a, s, 0n, uw), n, MeTz.Split(own9, x, n, Me9.Arr(a, s, 0n, uw), h)), no)
    case 0n Inr{+full}:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 0n, t, d, Re.Val.tree(us, True{}), r)
      Inr{({==}, leaf.open(own9, x, fine, n, h, live0, full, k0, us, good, d, ds, a, s, uw, dir, Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Me9.Cell.label(y), t, Ah.Cell.flat(0n), e), r, Op.one.field(us, good, Equal.cong(Nt.Cell, Nat, y => Me9.Cell.count(y), t, Ah.Cell.flat(0n), e))))}
    case 1n+(+p) _:
      +t = {Nt.Cell.ctor{k0, Fl.Val.length(us)} : Nt.Cell}
      +e = Ah.arr.kind(ds, a, s, 1n+p, t, d, Re.Val.tree(us, True{}), r)
      Inl{node.open(own9, x, fine, n, h, live0, room, k0, us, good, d, ds, a, s, uw, p, dir, Equal.cong(Nt.Cell, List<&2, Word(8n)>, y => Me9.Cell.label(y), t, Ah.Cell.flat(1n+p), e), r, Op.two.fields(us, good, Equal.cong(Nt.Cell, Nat, y => Me9.Cell.count(y), t, Ah.Cell.flat(1n+p), e)))}

def con.says(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +k0: List<&2, Word(8n)>, +c0: Fl.Val, +d0: Fl.Val, +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, Re.Place.value{})), +w: Nt.Wd, +hw: SsQ.Here.holds(own9, h, Me9.Con.tree(k0, c0, d0), w),
  +rr: Me9.Roomy(h, w), o: Me9.Con.open(h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), w)) -> Halved(own9, x, h, k0, Fl.Val.con{c0, d0}, w, n, MeTz.Split(own9, x, n, w, h)):
  match o:
    case Inl{Tuple{+ds, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+uw, Tuple{+e, Tuple{dir, r}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, uw}, e) : Halved(own9, x, h, k0, Fl.Val.con{c0, d0}, _, n, MeTz.Split(own9, x, n, _, h))
      flat.says(own9, k, a, s, uw, x, fine, n, h, live0, room, k0, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), Nu.n16()), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), ds, dir, r, (%e : Me9.Roomy(h, _); rr))
    case Inr{Tuple{+j, Tuple{+uj, e0}}}:
      +t = {Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)} : Nt.Cell}
      +d = Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}})
      +e = {e0 : {w == Nt.Wd.ptr{t, d, j, uj} : Nt.Wd}}
      +hj = {(%e : SsQ.Here.holds(own9, h, Me9.Con.tree(k0, c0, d0), _); hw) : SsQ.Here.holds(own9, h, Me9.Con.tree(k0, c0, d0), Nt.Wd.ptr{t, d, j, uj})}
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, j, uj}, e) : Halved(own9, x, h, k0, Fl.Val.con{c0, d0}, _, n, MeTz.Split(own9, x, n, _, h))
      Inl{cell.go(own9, n, x, fine, h, live0, room, k0, d, j, uj, Fl.Val.con{c0, d0}, K.and.r(Nat.is_lt(1n+Fl.Val.length(d0), Nu.n16()), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good), K.lt.le(Fl.Val.length(d0), 15n, K.and.l(Nat.is_lt(1n+Fl.Val.length(d0), Nu.n16()), Re.Val.is_good(Fl.Val.con{c0, d0}, Re.Place.fields{}), good)), hj, c0,
        cell.load(own9, x, fine, h, live0, room, k0, d, j, uj, c0, d0, hj))}

def split.ctor(+own9: Ow.Own, +k0: List<&2, Word(8n)>, vs: Fl.Val, +a: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h),
  +good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), +hw: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{k0, vs}), Sv.Val.word(Fl.Val.ctor{k0, vs}, a)), +rr: Me9.Roomy(h, Sv.Val.word(Fl.Val.ctor{k0, vs}, a))) ->
  Says(own9, x, h, Fl.Val.view(Fl.Val.ctor{k0, vs}), Sv.Val.word(Fl.Val.ctor{k0, vs}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.ctor{k0, vs}, a), h)):
  Fv.val.list_elim(vs, z => Re.Val.is_good(Fl.Val.ctor{k0, z}, Re.Place.value{}),
    z => @+hw0: SsQ.Here.holds(own9, h, Re.Tree.of(Fl.Val.ctor{k0, z}), Sv.Val.word(Fl.Val.ctor{k0, z}, a)) -> @+rr0: Me9.Roomy(h, Sv.Val.word(Fl.Val.ctor{k0, z}, a)) -> Says(own9, x, h, Fl.Val.view(Fl.Val.ctor{k0, z}), Sv.Val.word(Fl.Val.ctor{k0, z}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.ctor{k0, z}, a), h)),
    good, {==},
    _ => _ => _ => Inl{name.if(own9, Sd.Name.is_eq(k0, Nt.Name.zero()), Sd.Name.is_eq(k0, Pg.Program.name.wnil()), x, fine, n, h, live0, room, k0, {==}, {==})},
    c0 => d0 => g => hw0 => rr0 => con.says(own9, x, fine, n, h, live0, room, k0, c0, d0, g, Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, a), hw0, rr0, MeTz.con.open(own9, h, Nt.Cell.ctor{k0, 1n+Fl.Val.length(d0)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}), Re.Val.tree(Fl.Val.con{c0, d0}, True{}), Sv.Val.word(Fl.Val.ctor{k0, Fl.Val.con{c0, d0}}, a), hw0)))(hw, rr)

def split.value(+own9: Ow.Own, v: Fl.Val, +a: Sv.Ad, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Rl.Split.fits(x, h), +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), other: {Ss.Is.pair(v) == False{} : Bool}, +hw: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a)), +rr: Me9.Roomy(h, Sv.Val.word(v, a))) -> Says(own9, x, h, Fl.Val.view(v), Sv.Val.word(v, a), n, MeTz.Split(own9, x, n, Sv.Val.word(v, a), h)):
  match v:
    case Fl.Val.lab{+k0}: MeTz.split.none(own9, x, n, Sv.Val.word(Fl.Val.lab{k0}, a), h, Sk.known(Fl.Val.lab{k0}, a, term), Sv.test.is_ctor(Fl.Val.lab{k0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.rfl{}: MeTz.split.none(own9, x, n, Sv.Val.word(Fl.Val.rfl{}, a), h, Sk.known(Fl.Val.rfl{}, a, term), Sv.test.is_ctor(Fl.Val.rfl{}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.opq{}: MeTz.split.none(own9, x, n, Sv.Val.word(Fl.Val.opq{}, a), h, Sk.known(Fl.Val.opq{}, a, term), Sv.test.is_ctor(Fl.Val.opq{}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.fun{+f0, +vs0}: MeTz.split.none(own9, x, n, Sv.Val.word(Fl.Val.fun{f0, vs0}, a), h, Sk.known(Fl.Val.fun{f0, vs0}, a, term), Sv.test.is_ctor(Fl.Val.fun{f0, vs0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.exp{+f0, +vs0}: MeTz.split.none(own9, x, n, Sv.Val.word(Fl.Val.exp{f0, vs0}, a), h, Sk.known(Fl.Val.exp{f0, vs0}, a, term), Sv.test.is_ctor(Fl.Val.exp{f0, vs0}, a, Nt.Wd.none{}, {==}))
    case Fl.Val.tup{+q0, +a0, +b0}: K.ft(Says(own9, x, h, Fl.Val.view(Fl.Val.tup{q0, a0, b0}), Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.tup{q0, a0, b0}, a), h)), other)
    case Fl.Val.odd{+k0}: K.ff(Says(own9, x, h, Fl.Val.view(Fl.Val.odd{k0}), Sv.Val.word(Fl.Val.odd{k0}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.odd{k0}, a), h)), term)
    case Fl.Val.nil{}: K.ff(Says(own9, x, h, Fl.Val.view(Fl.Val.nil{}), Sv.Val.word(Fl.Val.nil{}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.nil{}, a), h)), term)
    case Fl.Val.con{+a0, +b0}: K.ff(Says(own9, x, h, Fl.Val.view(Fl.Val.con{a0, b0}), Sv.Val.word(Fl.Val.con{a0, b0}, a), n, MeTz.Split(own9, x, n, Sv.Val.word(Fl.Val.con{a0, b0}, a), h)), term)
    case Fl.Val.nat{0n}: Inl{split.zero(own9, x, fine, n, h, live0, room)}
    case Fl.Val.nat{1n+(+m)}: Inl{split.succ(own9, x, fine, n, h, live0, room, m, Sg.fits.less(m, 1n+m, Sg.le.one(m), good))}
    case Fl.Val.u32{U32{+u}}: Inl{split.u32(own9, x, fine, n, h, live0, room, u)}
    case Fl.Val.word{0n, WNil{}}: Inl{split.wnil(own9, x, fine, n, h, live0, room)}
    case Fl.Val.word{1n+(+m), WCon{+b, +u}}: Inl{split.wcon(own9, x, fine, n, h, live0, room, m, b, u, K.le.trans(m, 1n+m, Nu.n32(), K.le.succ(m, m, K.le.refl(m)), good))}
    case Fl.Val.ctor{+k0, vs}: split.ctor(own9, k0, vs, a, x, fine, n, h, live0, room, good, hw, rr)

def linked.parts(+own9: Ow.Own, h: Ss.Here, c: Ss.Here, -x: Ss.Fix, -need: Nat, +v: Fl.Val, +t: Nt.Wd, -r: Nt.Res, e: {r == Nt.Res.ret{t, SsQ.Here.state(own9, c)} : Nt.Res}, ln: RlQTz.Linked(own9, x, need, h, c, v, t)) -> SsQTz.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(v), r):
  match h c ln:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+mc, +rc, +gc, +nc, +oc} Tuple{live, Tuple{after, Tuple{_, Tuple{Tuple{_, ht}, _}}}}:
      (t, (Ss.Here{mc, rc, gc, nc, oc}, (e, (live, (RlQ.cells.after(own9, Fl.Split.room(), Ss.Here{m, r, g, new, old}, Ss.Here{mc, rc, gc, nc, oc}, after), ht)))))

def linked.gives(+own9: Ow.Own, -x: Ss.Fix, -need: Nat, +h: Ss.Here, +c: Ss.Here, +v: Fl.Val, +t: Nt.Wd, -r: Nt.Res, e: {r == Nt.Res.ret{t, SsQ.Here.state(own9, c)} : Nt.Res}, ln: RlQTz.Linked(own9, x, need, h, c, v, t)) -> SsQTz.Gives(own9, x, Fl.Split.room(), h, Re.Tree.of(v), r):
  linked.parts(own9, h, c, x, need, v, t, r, e, ln)

def says.gives(+own9: Ow.Own, c: Maybe<&2, Fl.View>, +x: Ss.Fix, +h: Ss.Here, +w: Nt.Wd, +n: Nat, +r: Nt.Res, s: Says(own9, x, h, c, w, n, r)) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, r), SsQTz.Gives.maybe(own9, x, Fl.Split.room(), h, Ss.Two.val(Fl.View.two(c)), r)):
  match c s:
    case Some{Fl.View{+k, +vs}} Inl{Inl{Tuple{m, lt}}}:
      Inl{(m, K.lt.le.lt(n, Me9.Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(Nu.n16(), Nu.n64(), Ss.Far(x), {==})))}
    case Some{Fl.View{+k, +vs}} Inl{Inr{Tuple{+t, Tuple{+c2, Tuple{e, ln}}}}}:
      Inr{linked.gives(own9, x, 0n, h, c2, Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.lab{k}, Fl.Val.chain(vs)}, t, r, e, ln)}
    case Some{Fl.View{+k, +vs}} Inr{Tuple{_, Inl{Tuple{m, lt}}}}:
      Inl{(m, K.lt.le.lt(n, Me9.Split.steps(x), Ss.Helper.steps(x), lt, Y.le.right(Nu.n16(), Nu.n64(), Ss.Far(x), {==})))}
    case Some{Fl.View{+k, +vs}} Inr{Tuple{_, Inr{g}}}:
      Inr{g}
    case None{} f:
      Inr{f}

def split.law(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +h: Ss.Here, +live0: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Split.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Ss.Is.pair(v) == False{} : Bool}, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +e: Hp.Ex(Sv.Ad, a => {w == Sv.Tree.word(Re.Tree.of(v), a) : Nt.Wd})) ->
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, MeTz.Split(own9, x, n, w, h)), SsQTz.Gives.maybe(own9, x, Fl.Split.room(), h, Ss.Two.val(Fl.Val.two(v)), MeTz.Split(own9, x, n, w, h))):
  (a, ew) = e
  %Equal.sym(Maybe<&2, Fl.Two>, Fl.Val.two(v), Fl.View.two(Fl.Val.view(v)), Me9.two.view(v, other)) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, MeTz.Split(own9, x, n, w, h)), SsQTz.Gives.maybe(own9, x, Fl.Split.room(), h, Ss.Two.val(_), MeTz.Split(own9, x, n, w, h)))
  says.gives(own9, Fl.Val.view(v), x, h, w, n, MeTz.Split(own9, x, n, w, h), (%Equal.sym(Nt.Wd, w, Sv.Tree.word(Re.Tree.of(v), a), ew) : Says(own9, x, h, Fl.Val.view(v), _, n, MeTz.Split(own9, x, n, _, h));
    split.value(own9, v, a, x, fine, n, h, live0, Me9.room.fits(x, h, room), term, good, other, (%ew : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds), Inr{room}) : Says(own9, x, h, Fl.Val.view(v), w, n, MeTz.Split(own9, x, n, w, h))))

def SsQTz.split(own9, x, fine, h, live, room, v, term, good, other, w, holds, n):
  split.law(own9, x, fine, n, h, live, room, v, term, good, other, w, holds, SvQ.tree.word(own9, Re.Tree.of(v), h, w, Sp.tree.value(v), holds))
