# walk_row.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/impl.bend as Rt
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../../../Runtime/proofs/gc_lin.bend as L
import ../walk_row.bend as Me9
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/proofs/gc_list.bend as Gl
import ../../../Runtime/proofs/gc_size.bend as Gs
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/arr_shape.bend as Ash
import ../sim_spec.bend as Ss
import ../sim_node.bend as Nd
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../sim_make.bend as Sm
import ../../../Runtime/proofs/arr_row.bend as Aw
import ./sim_node.bend as NdQ

def start.two(+y: Rt.Layout, +fine: Al.Fine(y), +a: Nat, h: Gc.Le(Rt.Layout.start(y), a)) -> Gc.Le(2n, a):
  K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, Rt.Layout.start(y), a, Al.start.four(y, fine), h))

def new.two(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +a: Nat, +k: Nat, +has: Gc.Spots.has(new, a, k)) -> Gc.Le(2n, a):
  start.two(y, fine, a, L.fst(Gc.Le(Rt.Layout.start(y), a), Gc.Le(Nat.add(k, a), top), Al.new.in(y, top, fine, r, new, old, fit, a, k, has)))

def old.start(+y: Rt.Layout, +top: Nat, +fine: Al.Fine(y), +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +a: Nat, +k: Nat, +some: Gc.Le(1n, k), +has: Gc.Spots.has(old, a, k)) -> Gc.Le(2n, a):
  start.two(y, fine, a, L.fst(Gc.Le(Rt.Layout.start(y), a), Gc.Le(Nat.add(k, a), top), Al.old.in(y, top, fine, r, new, old, fit, a, k, some, has)))

def Found(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +a: Nat) -> Data:
  Gc.And({Nv.Wds.length(Hp.Mem.words(n, m, a)) == n : Nat}, Gc.And(Gc.Le(1n, n), Gc.And(Me9.Placed(a, n, top), Me9.Says.all(ds, xs, Hp.Mem.words(n, m, a)))))

def found.of(+y: Rt.Layout, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +top: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +k: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +a: Nat, +rep: A.Rep(ds, xs, ys), +some: Gc.Le(1n, Gc.Tree.count(ys)),
  h: Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)),
    Gc.And({Nt.Cell.ctor{k, Gc.Tree.count(ys)} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a))))))) -> Found(y, m, top, k, Gc.Tree.count(ys), ds, xs, a):
  match h:
    case Inl{Tuple{+has, l}}:
      (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((new.two(y, top, fine, r, new, old, fit, a, Gc.Tree.count(ys), has), Al.new.end(y, top, fine, r, new, old, fit, a, Gc.Tree.count(ys), has)), Me9.says.list(ds, xs, ys, m, new, old, a, rep, l))))
    case Inr{Inl{Tuple{+has, l}}}:
      (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((old.start(y, top, fine, r, new, old, fit, a, Gc.Tree.count(ys), some, has), Al.old.end(y, top, fine, r, new, old, fit, a, Gc.Tree.count(ys), some, has)), Me9.says.list(ds, xs, ys, m, Nil{}, Gc.Spots.gen(old, a), a, rep, l))))
    case Inr{Inr{Tuple{e, _}}}:
      K.ff(Found(y, m, top, k, Gc.Tree.count(ys), ds, xs, a), Equal.cong(Nt.Cell, Bool, c => Me9.is_frame(c), Nt.Cell.ctor{k, Gc.Tree.count(ys)}, Nt.Cell.frame{}, e))

def Open(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat) -> Data:
  Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Hp.Ex(List<&2, A.Blk>, ds => Found(y, m, top, k, n, ds, xs, a))))

def open.of(+y: Rt.Layout, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +top: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Gc.Holds(Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, False{}})) -> Open(y, m, top, t, d, xs, k, n, e, a):
  (e1, (e2, (sz, (+some, cs)))) = h
  +en = Me9.num.inj(n, Gc.Tree.count(ys), (%Gs.size.ctor(k, n, Nt.Mem.get(m, a)) : {_ == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sz))
  (e1, (e2, (ds, (%Equal.sym(Nat, n, Gc.Tree.count(ys), en) : Found(y, m, top, k, _, ds, xs, a);
    found.of(y, fine, m, r, top, new, old, fit, k, ds, xs, ys, a, rep, some, (%en : Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)),
      Gc.And({Nt.Cell.ctor{k, _} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a)))))); cs))))))

def open.cell(+y: Rt.Layout, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +top: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}), Ah.Cell(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}))) -> Open(y, m, top, t, d, xs, k, n, e, a):
  match h:
    case Inl{Tuple{+ds, Tuple{+b, Tuple{+c, Tuple{+i, Tuple{+uq, Tuple{q, _}}}}}}}:
      Me9.ptr.arr(Open(y, m, top, t, d, xs, k, n, e, a), Nt.Cell.ctor{k, n}, e, a, ou, b, c, i, uq, q)
    case Inr{Inl{p}}:
      open.of(y, fine, m, r, top, new, old, fit, t, d, k, n, e, a, Nil{}, xs, xs, Ah.rep.refl(Nil{}, xs), p)
    case Inr{Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{+rep, p}}}}}}:
      open.of(y, fine, m, r, top, new, old, fit, t, d, k, n, e, a, ds, xs, ys, rep, p)

def open(+y: Rt.Layout, +fine: Al.Fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +top: Nat, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Al.Fit(y, top, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, top, t, d, xs, k, n, e, a):
  open.cell(y, fine, m, r, top, new, old, fit, t, d, xs, k, n, e, a, ou, Ah.open(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, h))

def end.cap(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  (_, ((le, h), _)) = live
  Ft.cap.of(Gc.Pages.most(), Hp.Eng.pages(g), L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), h)))

def inside.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat,
  +inner: Me9.Inner(Gc.Tree.cell{t, d, xs}), h: Open(y, m, Al.Top(g), t, d, xs, k, n, e, a)) -> Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a):
  (+et, (_, (+ds, (len, (+some, (+pl, says)))))) = h
  +two = {L.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Al.Top(g)), pl) : Gc.Le(2n, a)}
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Al.Top(g)), pl) : Gc.Le(Nat.add(n, a), Al.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +pg = Al.pages(y, q, max, r, g, new, old, live)
  +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +ws = {(%et : Me9.Inner(Gc.Tree.cell{_, d, xs}); inner) : Me9.Wholes(xs)}
  (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.lin([n, a, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))), (len,
    ((two, Ft.below(a, end, cap, L.lin([n, a, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))),
      (Me9.cells.in(n, m, r, g, end, {==}, cap, a, le1), Me9.says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))

def inside.cell(+y: Rt.Layout, +fine: Al.Fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Me9.Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ah.Holds(z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash.Inside(Hp.State.of(m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ h0:
      inside.of(y, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, in, open(y, fine, m, r, Al.Top(g), new, old, Al.fit(y, q, max, r, g, new, old, live), t, d, xs, k, n, e, a, ou, h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0: Me9.leaf.no(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), v, m, new, old, Nt.Cell.ctor{k, n}, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case Gc.Tree.con{+x, +ys} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case +z0 Nt.Cell.con{} _ _ _: Unit{}
    case +z0 Nt.Cell.pair{_} _ _ _: Unit{}
    case +z0 Nt.Cell.fun{} _ _ _: Unit{}
    case +z0 Nt.Cell.exp{} _ _ _: Unit{}
    case +z0 Nt.Cell.frame{} _ _ _: Unit{}

def known.ptr(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, +data: {d == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Nt.Wd.ptr{t, d, a, o})) -> Ash.Known(Ss.Here.state(h), Nt.Wd.ptr{t, d, a, o}):
  match x fine h live d data holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, True{}, a, o, Me9.val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash.Known(Ss.Here.state(h0), Nt.Wd.ptr{t, False{}, a, o}), e)

def known.eq(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Ash.Known(Ss.Here.state(h), w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Known(Ss.Here.state(h), _)
  known.ptr(x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds))

def known(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Me9.Is.ptr(w))) -> Ash.Known(Ss.Here.state(h), w):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, e}}}}}:
      known.eq(x, fine, h, live, v, w, data, holds, t, d, a, o, e)

def row.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Hp.State.of(m, r, g), w, a), +row: A.Row.is(n, w),
  h: Open(y, m, Al.Top(g), t, d, xs, k, n, True{}, a)) -> {Gc.Tree.cell{t, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  (+lw, +sc) = row
  (et, (ed, (+ds, (+len, (_, (pl, says)))))) = h
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Al.Top(g)), pl) : Gc.Le(Nat.add(n, a), Al.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +pg = Al.pages(y, q, max, r, g, new, old, live)
  +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +us = {Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}
  +eq = {Me9.cells.same(Hp.State.of(m, r, g), us, w, a, Equal.trans(Nat, Nv.Wds.length(us), n, Nv.Wds.length(w), len, Equal.sym(Nat, Nv.Wds.length(w), n, lw)), Me9.cells.in(n, m, r, g, end, {==}, cap, a, le1), cells) : {us == w : List<&2, Nt.Wd>}}
  %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z}, xs, A.Row.leaves(w), Me9.says.row(ds, xs, w, (%eq : Me9.Says.all(ds, xs, _); says), sc))

def row.cell(+y: Rt.Layout, +fine: Al.Fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Hp.State.of(m, r, g), w, a), +row: A.Row.is(n, w),
  +whole: Ss.T(Nd.Is.whole(z)), h: Ah.Holds(z, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match z whole h:
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      row.of(y, q, max, m, r, g, new, old, live, t, d, xs, k, n, a, w, cells, row, open(y, fine, m, r, Al.Top(g), new, old, Al.fit(y, q, max, r, g, new, old, live), t, d, xs, k, n, True{}, a, ou, h0))
    case Gc.Tree.leaf{+v} _ h0:
      Me9.leaf.no({Gc.Tree.leaf{v} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v, m, new, old, Nt.Cell.ctor{k, n}, True{}, a, ou, h0)
    case Gc.Tree.nil{} w0 _:
      K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)
    case Gc.Tree.con{+x, +ys} w0 _:
      K.ff({Gc.Tree.con{x, ys} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)

def many.of(x: Ss.Fix, +fine: SsQ.Fix.fine(x), h: Ss.Here, +live: SsQ.Here.live(x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ss.Here.state(h), w, a), +row: A.Row.is(n, w), +holds: Ss.Here.holds(h, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match x fine h live cells holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} +cs hs:
      row.cell(y, layout, q, max, m, r, g, new, old, lv, z, k, n, a, ou, w, cs, row, whole, hs)

def tree.row(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: Ss.Here.holds(h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash.Elem(Ss.Here.state(h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{et, ew}}:
      Me9.one.eq(z, h, v, holds, t, w, row, et, ew)
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      many.of(x, fine, h, live, z, whole, k, n, a, ou, w, cells, (%et : A.Row.is(A.Sh.r(_), w); row), (%ev : Ss.Here.holds(h, z, _); holds))
