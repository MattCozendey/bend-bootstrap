# walk_row.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Select/proofs/own/walk_row.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/walk_row.bend as Me9
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/arr_shape.bend as Ash
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_make.bend as Sm
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/arr_row.bend as Aw
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def open.of(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Ow.Sees(own9, Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  MeTz.open.row(own9, y, m, Ow.Top(g), t, d, k, n, e, a, ou, ds, xs, ys, rep, OwTz.row(own9, y, fine, q, max, r, g, new, old, live, m, t, d, k, n, e, ys, a, ou, h))

def open.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}), Ow.Cell(own9, t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}))) -> MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  match h:
    case Inl{Tuple{+ds, Tuple{+b, Tuple{+c, Tuple{+i, Tuple{+uq, Tuple{q, _}}}}}}}:
      Me9.ptr.arr(MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a), Nt.Cell.ctor{k, n}, e, a, ou, b, c, i, uq, q)
    case Inr{Inl{p}}:
      open.of(own9, y, fine, q, max, m, r, g, new, old, live, t, d, k, n, e, a, ou, Nil{}, xs, xs, Ah.rep.refl(Nil{}, xs), p)
    case Inr{Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{+rep, p}}}}}}:
      open.of(own9, y, fine, q, max, m, r, g, new, old, live, t, d, k, n, e, a, ou, ds, xs, ys, rep, p)

def open(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  open.cell(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, Ow.open(own9, t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, h))

def end.cap(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: OwTz.Live(own9, y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  Ow.cap(g, OwTz.engine(own9, y, q, max, r, g, new, old, live))

def inside.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat,
  +inner: Me9.Inner(Gc.Tree.cell{t, d, xs}), h: MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a)) -> Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a):
  (+et, (_, (+ds, (len, (+some, (+pl, says)))))) = h
  +two = {L.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(2n, a)}
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +ws = {(%et : Me9.Inner(Gc.Tree.cell{_, d, xs}); inner) : Me9.Wholes(xs)}
  (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.lin([n, a, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))), (len,
    ((two, Ft.below(a, end, cap, L.lin([n, a, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))),
      (MeTz.cells.in(own9, n, m, r, g, end, {==}, cap, a, le1), Me9.says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))

def inside.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Me9.Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash.Inside(Ow.state(own9, m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ h0:
      inside.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, in, open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0: MeTz.leaf.no(own9, Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), v, m, new, old, Nt.Cell.ctor{k, n}, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case Gc.Tree.con{+x, +ys} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case +z0 Nt.Cell.con{} _ _ _: Unit{}
    case +z0 Nt.Cell.pair{_} _ _ _: Unit{}
    case +z0 Nt.Cell.fun{} _ _ _: Unit{}
    case +z0 Nt.Cell.exp{} _ _ _: Unit{}
    case +z0 Nt.Cell.frame{} _ _ _: Unit{}

def known.ptr(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +v: Fl.Val, +t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, +data: {d == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Nt.Wd.ptr{t, d, a, o})) -> Ash.Known(SsQ.Here.state(own9, h), Nt.Wd.ptr{t, d, a, o}):
  match x fine h live d data holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(own9, y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, True{}, a, o, Me9.val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash.Known(SsQ.Here.state(own9, h0), Nt.Wd.ptr{t, False{}, a, o}), e)

def known.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Ash.Known(SsQ.Here.state(own9, h), w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Known(SsQ.Here.state(own9, h), _)
  known.ptr(own9, x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds))

def known(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Me9.Is.ptr(w))) -> Ash.Known(SsQ.Here.state(own9, h), w):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, e}}}}}:
      known.eq(own9, x, fine, h, live, v, w, data, holds, t, d, a, o, e)

def row.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  h: MeTz.Open(y, m, Ow.Top(g), t, d, xs, k, n, True{}, a)) -> {Gc.Tree.cell{t, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  (+lw, +sc) = row
  (et, (ed, (+ds, (+len, (_, (pl, says)))))) = h
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +us = {Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}
  +eq = {Me9.cells.same(Ow.state(own9, m, r, g), us, w, a, Equal.trans(Nat, Nv.Wds.length(us), n, Nv.Wds.length(w), len, Equal.sym(Nat, Nv.Wds.length(w), n, lw)), MeTz.cells.in(own9, n, m, r, g, end, {==}, cap, a, le1), cells) : {us == w : List<&2, Nt.Wd>}}
  %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z}, xs, A.Row.leaves(w), Me9.says.row(ds, xs, w, (%eq : Me9.Says.all(ds, xs, _); says), sc))

def row.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match z whole h:
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      row.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, a, w, cells, row, open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, True{}, a, ou, h0))
    case Gc.Tree.leaf{+v} _ h0:
      MeTz.leaf.no(own9, {Gc.Tree.leaf{v} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v, m, new, old, Nt.Cell.ctor{k, n}, True{}, a, ou, h0)
    case Gc.Tree.nil{} w0 _:
      K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)
    case Gc.Tree.con{+x, +ys} w0 _:
      K.ff({Gc.Tree.con{x, ys} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)

def many.of(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(SsQ.Here.state(own9, h), w, a), +row: A.Row.is(n, w), +holds: SsQ.Here.holds(own9, h, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match x fine h live cells holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} +cs hs:
      row.cell(own9, y, layout, q, max, m, r, g, new, old, lv, z, k, n, a, ou, w, cs, row, whole, hs)

def tree.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash.Elem(SsQ.Here.state(own9, h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{et, ew}}:
      MeTz.one.eq(own9, z, h, v, holds, t, w, row, et, ew)
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      many.of(own9, x, fine, h, live, z, whole, k, n, a, ou, w, cells, (%et : A.Row.is(A.Sh.r(_), w); row), (%ev : SsQ.Here.holds(own9, h, z, _); holds))
