# walk_row.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../walk_row.bend as Me9
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/arr_row.bend as Aw
import ../../../Runtime/proofs/gc_cells.bend as Ce
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_list.bend as Gl
import ../../../Runtime/proofs/gc_size.bend as Gs
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/arr_shape.bend as Ash
import ../sim_node.bend as Nd
import ../sim_spec.bend as Ss
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../sim_make.bend as Sm
import ./sim_node.bend as NdQ

def says(+own9: Ow.Own, +ds: List<&2, A.Blk>, +x: Gc.Tree, y: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, r: A.Rep(ds, x, y), h: Ow.Sees(own9, y, m, new, old, w)) -> Me9.Says(ds, x, w):
  match y r h:
    case Gc.Tree.leaf{+v} r0 h0:
      Me9.says.leaf(ds, x, v, w, r0, Ow.sees.leaf(own9, v, m, new, old, w, h0))
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      Me9.says.cell(ds, x, w, t, d, Ow.ptr.of(own9, t, d, xs, m, new, old, w, h0))
    case Gc.Tree.nil{} _ h0:
      Ow.list.not(own9, Me9.Says(ds, x, w), Gc.Tree.nil{}, m, new, old, w, {==}, h0)
    case Gc.Tree.con{+a, +b} _ h0:
      Ow.list.not(own9, Me9.Says(ds, x, w), Gc.Tree.con{a, b}, m, new, old, w, {==}, h0)

def says.list(+own9: Ow.Own, +ds: List<&2, A.Blk>, xs: Gc.Tree, ys: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, r: A.Rep(ds, xs, ys), h: Ow.Sees.list(own9, ys, m, new, old, a)) -> Me9.Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)):
  match xs ys r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _: Unit{}
    case Gc.Tree.con{+x, +xs1} Gc.Tree.con{+y, +ys1} Tuple{r1, r2} +h0:
      +p = {Ow.list.con(own9, y, ys1, m, new, old, a, h0) : Gc.And(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a))}
      (says(own9, ds, x, y, m, new, old, Nt.Mem.get(m, a), r1, L.fst(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a), p)),
        says.list(own9, ds, xs1, ys1, m, new, old, 1n+a, r2, L.snd(Ow.Sees(own9, y, m, new, old, Nt.Mem.get(m, a)), Ow.Sees.list(own9, ys1, m, new, old, 1n+a), p)))
    case +xs0 Gc.Tree.leaf{+u2} _ h0: Ow.word.not(own9, Me9.Says.all(ds, xs0, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), Gc.Tree.leaf{u2}, m, new, old, a, {==}, h0)
    case +xs0 Gc.Tree.cell{+u2, +v2, +z2} _ h0: Ow.word.not(own9, Me9.Says.all(ds, xs0, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), Gc.Tree.cell{u2, v2, z2}, m, new, old, a, {==}, h0)
    case Gc.Tree.nil{} Gc.Tree.con{+u2, +v2} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.nil{}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)
    case Gc.Tree.con{+u1, +v1} Gc.Tree.nil{} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.con{u1, v1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.leaf{+u1} Gc.Tree.nil{} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.leaf{+u1} Gc.Tree.con{+u2, +v2} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.nil{} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.con{+u2, +v2} r0 _: Empty.absurd(Me9.Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)

def cells.in(+own9: Ow.Own, n: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +le: Gc.Le(Nat.add(n, a), end)) -> Aw.Cells(Ow.state(own9, m, r, g), Hp.Mem.words(n, m, a), a):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +lt = {L.lin([a, p, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (le, Unit{}), {==}) : Gc.Le(1n+a, end)}
      ((Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, Unit{}), {==})),
        (%Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, Ce.has.end(a, end, Hp.Eng.pages(g), e, lt)) : {Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})),
        cells.in(own9, p, m, r, g, end, e, c, 1n+a, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, end); le)))

def Found(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +a: Nat) -> Data:
  Gc.And({Nv.Wds.length(Hp.Mem.words(n, m, a)) == n : Nat}, Gc.And(Gc.Le(1n, n), Gc.And(Me9.Placed(a, n, top), Me9.Says.all(ds, xs, Hp.Mem.words(n, m, a)))))

def Open(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat) -> Data:
  Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Hp.Ex(List<&2, A.Blk>, ds => Found(y, m, top, k, n, ds, xs, a))))

def open.row(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Ow.Row(own9, m, top, Nt.Cell.ctor{k, n}, ys, a)))) -> Open(y, m, top, t, d, xs, k, n, e, a):
  (e1, (e2, (sz, (+some, (+pl, (+n1, (+o1, l))))))) = h
  +en = Me9.num.inj(n, Gc.Tree.count(ys), (%Gs.size.ctor(k, n, Nt.Mem.get(m, a)) : {_ == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sz))
  (e1, (e2, (ds, (%Equal.sym(Nat, n, Gc.Tree.count(ys), en) : Found(y, m, top, k, _, ds, xs, a);
    (Gl.len.words(Gc.Tree.count(ys), m, a), (some, (pl, says.list(own9, ds, xs, ys, m, n1, o1, a, rep, l))))))))

def open.of(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Ow.Sees(own9, Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  open.row(own9, y, m, Ow.Top(g), t, d, k, n, e, a, ou, ds, xs, ys, rep, Ow.row(own9, y, fine, q, max, r, g, new, old, live, m, t, d, k, n, e, ys, a, ou, h))

def open.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}), Ow.Cell(own9, t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}))) -> Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  match h:
    case Inl{Tuple{+ds, Tuple{+b, Tuple{+c, Tuple{+i, Tuple{+uq, Tuple{q, _}}}}}}}:
      Me9.ptr.arr(Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a), Nt.Cell.ctor{k, n}, e, a, ou, b, c, i, uq, q)
    case Inr{Inl{p}}:
      open.of(own9, y, fine, q, max, m, r, g, new, old, live, t, d, k, n, e, a, ou, Nil{}, xs, xs, Ah.rep.refl(Nil{}, xs), p)
    case Inr{Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{+rep, p}}}}}}:
      open.of(own9, y, fine, q, max, m, r, g, new, old, live, t, d, k, n, e, a, ou, ds, xs, ys, rep, p)

def open(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a):
  open.cell(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, Ow.open(own9, t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, h))

def end.cap(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  Ow.cap(g, Ow.engine(own9, y, q, max, r, g, new, old, live))

def inside.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat,
  +inner: Me9.Inner(Gc.Tree.cell{t, d, xs}), h: Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a)) -> Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a):
  (+et, (_, (+ds, (len, (+some, (+pl, says)))))) = h
  +two = {L.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(2n, a)}
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +ws = {(%et : Me9.Inner(Gc.Tree.cell{_, d, xs}); inner) : Me9.Wholes(xs)}
  (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.lin([n, a, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))), (len,
    ((two, Ft.below(a, end, cap, L.lin([n, a, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))),
      (cells.in(own9, n, m, r, g, end, {==}, cap, a, le1), Me9.says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))

def leaf.no(+own9: Ow.Own, -G: Data, +v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool, h: Ow.Holds(own9, Gc.Tree.leaf{v}, m, new, old, Nt.Wd.ptr{t, e, a, ou})) -> G:
  Me9.leaf.sp(G, v, t, e, a, ou, Ow.leaf(own9, v, m, new, old, Nt.Wd.ptr{t, e, a, ou}, h))

def inside.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Me9.Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash.Inside(Ow.state(own9, m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ h0:
      inside.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, in, open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0: leaf.no(own9, Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), v, m, new, old, Nt.Cell.ctor{k, n}, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case Gc.Tree.con{+x, +ys} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case +z0 Nt.Cell.con{} _ _ _: Unit{}
    case +z0 Nt.Cell.pair{_} _ _ _: Unit{}
    case +z0 Nt.Cell.fun{} _ _ _: Unit{}
    case +z0 Nt.Cell.exp{} _ _ _: Unit{}
    case +z0 Nt.Cell.frame{} _ _ _: Unit{}

def known.ptr(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, +data: {d == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Nt.Wd.ptr{t, d, a, o})) -> Ash.Known(SsQ.Here.state(own9, h), Nt.Wd.ptr{t, d, a, o}):
  match x fine h live d data holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(own9, y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, True{}, a, o, Me9.val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash.Known(SsQ.Here.state(own9, h0), Nt.Wd.ptr{t, False{}, a, o}), e)

def known.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Ash.Known(SsQ.Here.state(own9, h), w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Known(SsQ.Here.state(own9, h), _)
  known.ptr(own9, x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds))

def known(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Me9.Is.ptr(w))) -> Ash.Known(SsQ.Here.state(own9, h), w):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, e}}}}}:
      known.eq(own9, x, fine, h, live, v, w, data, holds, t, d, a, o, e)

def holds.scalar(+own9: Ow.Own, +z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +s: {A.Wd.is_scalar(w) == True{} : Bool}, h: Ow.Holds(own9, z, m, new, old, w)) -> {z == Gc.Tree.leaf{w} : Gc.Tree}:
  match h:
    case Inl{p}:
      Me9.says.scalar(Nil{}, z, w, s, says(own9, Nil{}, z, z, m, new, old, w, Ah.rep.refl(Nil{}, z), p))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}:
      Me9.says.scalar(ds, z, w, s, says(own9, ds, z, y, m, new, old, w, r, p))

def row.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  h: Open(y, m, Ow.Top(g), t, d, xs, k, n, True{}, a)) -> {Gc.Tree.cell{t, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  (+lw, +sc) = row
  (et, (ed, (+ds, (+len, (_, (pl, says)))))) = h
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +us = {Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}
  +eq = {Me9.cells.same(Ow.state(own9, m, r, g), us, w, a, Equal.trans(Nat, Nv.Wds.length(us), n, Nv.Wds.length(w), len, Equal.sym(Nat, Nv.Wds.length(w), n, lw)), cells.in(own9, n, m, r, g, end, {==}, cap, a, le1), cells) : {us == w : List<&2, Nt.Wd>}}
  %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z}, xs, A.Row.leaves(w), Me9.says.row(ds, xs, w, (%eq : Me9.Says.all(ds, xs, _); says), sc))

def row.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match z whole h:
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      row.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, a, w, cells, row, open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, True{}, a, ou, h0))
    case Gc.Tree.leaf{+v} _ h0:
      leaf.no(own9, {Gc.Tree.leaf{v} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v, m, new, old, Nt.Cell.ctor{k, n}, True{}, a, ou, h0)
    case Gc.Tree.nil{} w0 _:
      K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)
    case Gc.Tree.con{+x, +ys} w0 _:
      K.ff({Gc.Tree.con{x, ys} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)

def one.of(+own9: Ow.Own, +z: Gc.Tree, h: Ss.Here, +v: Nt.Wd, holds: SsQ.Here.holds(own9, h, z, v), row: A.Row.is(1n, [v])) -> {z == Gc.Tree.leaf{v} : Gc.Tree}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      (_, (s, _)) = row
      holds.scalar(own9, z, m, new, old, v, s, holds)

def one.eq(+own9: Ow.Own, +z: Gc.Tree, +h: Ss.Here, +v: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), +et: {t == A.Sh.one() : A.Sh}, +ew: {w == [v] : List<&2, Nt.Wd>}) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  %Equal.sym(A.Sh, t, A.Sh.one(), et) : {z == A.Row.tree(_, w) : Gc.Tree}
  %Equal.sym(List<&2, Nt.Wd>, w, [v], ew) : {z == A.Row.tree(A.Sh.one(), _) : Gc.Tree}
  one.of(own9, z, h, v, holds, (%ew : A.Row.is(1n, _); (%et : A.Row.is(A.Sh.r(_), w); row)))

def many.of(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(SsQ.Here.state(own9, h), w, a), +row: A.Row.is(n, w), +holds: SsQ.Here.holds(own9, h, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match x fine h live cells holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} +cs hs:
      row.cell(own9, y, layout, q, max, m, r, g, new, old, lv, z, k, n, a, ou, w, cs, row, whole, hs)

def tree.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash.Elem(SsQ.Here.state(own9, h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{et, ew}}:
      one.eq(own9, z, h, v, holds, t, w, row, et, ew)
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      many.of(own9, x, fine, h, live, z, whole, k, n, a, ou, w, cells, (%et : A.Row.is(A.Sh.r(_), w); row), (%ev : SsQ.Here.holds(own9, h, z, _); holds))
