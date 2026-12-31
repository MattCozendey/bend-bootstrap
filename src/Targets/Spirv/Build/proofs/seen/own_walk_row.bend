# walk_row.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as Rkit9
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/own/walk_row.bend as Me0
import ./plain_arr_shape.bend as Ash0
import ../../../../../Compiler/Select/proofs/walk_row.bend as Me9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_make.bend as Sm
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./plain_walk_row.bend as Me90

# the lane may load each of the n words from a on
def Seen.all(+own9: Ow.Own, n: Nat, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And({Gv9.Ok(own9, a) == True{} : Bool}, Seen.all(own9, p, 1n+a))

def says.count(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, h: Me9.Says.all(ds, xs, ws)) -> {Gc.Tree.count(xs) == Nv.Wds.length(ws) : Nat}:
  match xs ws h:
    case Gc.Tree.nil{} Nil{} _:
      {==}
    case Gc.Tree.con{_, +rest} Con{_, +more} Tuple{_, t}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(rest), Nv.Wds.length(more), says.count(ds, rest, more, t))
    case Gc.Tree.nil{} Con{+w, +more} h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.nil{}) == Nv.Wds.length(Con{w, more}) : Nat}, h0)
    case Gc.Tree.con{+x, +rest} Nil{} h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.con{x, rest}) == Nv.Wds.length(Nil{}) : Nat}, h0)
    case Gc.Tree.leaf{+v} +ws0 h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.leaf{v}) == Nv.Wds.length(ws0) : Nat}, h0)
    case Gc.Tree.cell{+t, +d, +zs} +ws0 h0:
      Empty.absurd({Gc.Tree.count(Gc.Tree.cell{t, d, zs}) == Nv.Wds.length(ws0) : Nat}, h0)

def seen.from(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +a: Nat, +ou: Bool,
  +c: Ow.Cell(own9, t, d, xs, m, new, old, Nt.Wd.ptr{t, d, a, ou}), n: Nat, +j: Nat, +e: {Nat.add(j, n) == Gc.Tree.count(xs) : Nat}) -> Seen.all(own9, n, Nat.add(j, a)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      +e2 = {Equal.trans(Nat, 1n+Nat.add(j, p), Nat.add(j, 1n+p), Gc.Tree.count(xs), Equal.sym(Nat, Nat.add(j, 1n+p), 1n+Nat.add(j, p), K.add.succ(j, p)), e) : {1n+Nat.add(j, p) == Gc.Tree.count(xs) : Nat}}
      (Gv9.ok(own9, y, q, max, m, r, g, new, old, live, t, d, xs, Nt.Wd.ptr{t, d, a, ou}, c, j, (%e2 : Gc.Le(1n+j, _); K.le.add(1n+j, p))), seen.from(own9, y, q, max, m, r, g, new, old, live, t, d, xs, a, ou, c, p, 1n+j, e2))

def seen.count(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +top: Nat, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, h: Me0.Open(y, m, top, t, d, xs, k, n, e, a)) -> {n == Gc.Tree.count(xs) : Nat}:
  (_, (_, (+ds, (len, (_, (_, says)))))) = h
  Equal.sym(Nat, Gc.Tree.count(xs), n, Equal.trans(Nat, Gc.Tree.count(xs), Nv.Wds.length(Hp.Mem.words(n, m, a)), n, says.count(ds, xs, Hp.Mem.words(n, m, a), says), len))

def seen.cell(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  +o: Me0.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a), +h: Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Seen.all(own9, n, a):
  (+et, (+ed, _)) = o
  +h2 = {(%Equal.sym(Bool, d, e, ed) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, _, a, ou}); %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{_, e, a, ou}); h) : Ow.Holds(own9, Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, d, a, ou})}
  seen.from(own9, y, q, max, m, r, g, new, old, live, t, d, xs, a, ou, Rkit9.ptr.cell(own9, t, d, xs, m, new, old, a, ou, h2), n, 0n, seen.count(y, m, Ow.Top(g), t, d, xs, k, n, e, a, o))

def cells.in(+own9: Ow.Own, n: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +le: Gc.Le(Nat.add(n, a), end), ks: Seen.all(own9, n, a)) -> Aw0.Cells(own9, Ow.state(own9, m, r, g), Hp.Mem.words(n, m, a), a):
  match n ks:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{+k0, kr}:
      +lt = {L.lin([a, p, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (le, Unit{}), {==}) : Gc.Le(1n+a, end)}
      ((Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, Unit{}), {==})),
        (%Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, Ce.has.end(a, end, Hp.Eng.pages(g), e, lt)) : {Bool.pick(Maybe<&2, Nt.Wd>, Gv9.Ok(own9, a), Nt.Mem.load.if(_, m, a), None{}) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; %Equal.sym(Bool, Gv9.Ok(own9, a), True{}, k0) : {Bool.pick(Maybe<&2, Nt.Wd>, _, Some{Nt.Mem.get(m, a)}, None{}) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})),
        cells.in(own9, p, m, r, g, end, e, c, 1n+a, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, end); le), kr))

def inside.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat,
  +inner: Me9.Inner(Gc.Tree.cell{t, d, xs}), h: Me0.Open(y, m, Ow.Top(g), t, d, xs, k, n, e, a), ks: Seen.all(own9, n, a)) -> Ash0.Inside(own9, Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a):
  (+et, (_, (+ds, (len, (+some, (+pl, says)))))) = h
  +two = {L.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(2n, a)}
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {Me0.end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +ws = {(%et : Me9.Inner(Gc.Tree.cell{_, d, xs}); inner) : Me9.Wholes(xs)}
  (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.lin([n, a, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))), (len,
    ((two, Ft.below(a, end, cap, L.lin([n, a, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))),
      (cells.in(own9, n, m, r, g, end, {==}, cap, a, le1, ks), Me9.says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))

def inside.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Me9.Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash0.Inside(own9, Ow.state(own9, m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ +h0:
      inside.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, in, Me0.open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, h0), seen.cell(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, Me0.open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, ou, h0), h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0: Me0.leaf.no(own9, Ash0.Inside(own9, Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), v, m, new, old, Nt.Cell.ctor{k, n}, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash0.Inside(own9, Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case Gc.Tree.con{+x, +ys} Nt.Cell.ctor{+k, +n} _ w0 _: K.ff(Ash0.Inside(own9, Ow.state(own9, m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case +z0 Nt.Cell.con{} _ _ _: Unit{}
    case +z0 Nt.Cell.pair{_} _ _ _: Unit{}
    case +z0 Nt.Cell.fun{} _ _ _: Unit{}
    case +z0 Nt.Cell.exp{} _ _ _: Unit{}
    case +z0 Nt.Cell.frame{} _ _ _: Unit{}

def known.ptr(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, +data: {d == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Nt.Wd.ptr{t, d, a, o})) -> Ash0.Known(own9, SsQ.Here.state(own9, h), Nt.Wd.ptr{t, d, a, o}):
  match x fine h live d data holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(own9, y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, True{}, a, o, Me9.val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash0.Known(own9, SsQ.Here.state(own9, h0), Nt.Wd.ptr{t, False{}, a, o}), e)

def known.eq(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Ash0.Known(own9, SsQ.Here.state(own9, h), w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash0.Known(own9, SsQ.Here.state(own9, h), _)
  known.ptr(own9, x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : SsQ.Here.holds(own9, h, Re.Tree.of(v), _); holds))

def known(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Me9.Is.ptr(w))) -> Ash0.Known(own9, SsQ.Here.state(own9, h), w):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, e}}}}}:
      known.eq(own9, x, fine, h, live, v, w, data, holds, t, d, a, o, e)

def row.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +w: List<&2, Nt.Wd>, +cells: Aw0.Cells(own9, Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  h: Me0.Open(y, m, Ow.Top(g), t, d, xs, k, n, True{}, a), ks: Seen.all(own9, n, a)) -> {Gc.Tree.cell{t, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  (+lw, +sc) = row
  (et, (ed, (+ds, (+len, (_, (pl, says)))))) = h
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Ow.Top(g)), pl) : Gc.Le(Nat.add(n, a), Ow.Top(g))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {Me0.end.cap(own9, y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +le1 = {(%Ow.pages(g) : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +us = {Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}
  +eq = {Me90.cells.same(own9, Ow.state(own9, m, r, g), us, w, a, Equal.trans(Nat, Nv.Wds.length(us), n, Nv.Wds.length(w), len, Equal.sym(Nat, Nv.Wds.length(w), n, lw)), cells.in(own9, n, m, r, g, end, {==}, cap, a, le1, ks), cells) : {us == w : List<&2, Nt.Wd>}}
  %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z}, xs, A.Row.leaves(w), Me9.says.row(ds, xs, w, (%eq : Me9.Says.all(ds, xs, _); says), sc))

def row.cell(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw0.Cells(own9, Ow.state(own9, m, r, g), w, a), +row: A.Row.is(n, w),
  +whole: Ss.T(Nd.Is.whole(z)), h: Ow.Holds(own9, z, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match z whole h:
    case Gc.Tree.cell{+t, +d, +xs} _ +h0:
      row.of(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, a, w, cells, row, Me0.open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, True{}, a, ou, h0), seen.cell(own9, y, q, max, m, r, g, new, old, live, t, d, xs, k, n, True{}, a, ou, Me0.open(own9, y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, True{}, a, ou, h0), h0))
    case Gc.Tree.leaf{+v} _ h0:
      Me0.leaf.no(own9, {Gc.Tree.leaf{v} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v, m, new, old, Nt.Cell.ctor{k, n}, True{}, a, ou, h0)
    case Gc.Tree.nil{} w0 _:
      K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)
    case Gc.Tree.con{+x, +ys} w0 _:
      K.ff({Gc.Tree.con{x, ys} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)

def many.of(+own9: Ow.Own, x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw0.Cells(own9, SsQ.Here.state(own9, h), w, a), +row: A.Row.is(n, w), +holds: SsQ.Here.holds(own9, h, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match x fine h live cells holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} +cs hs:
      row.cell(own9, y, layout, q, max, m, r, g, new, old, lv, z, k, n, a, ou, w, cs, row, whole, hs)

def tree.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash0.Elem(own9, SsQ.Here.state(own9, h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{et, ew}}:
      Me0.one.eq(own9, z, h, v, holds, t, w, row, et, ew)
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      many.of(own9, x, fine, h, live, z, whole, k, n, a, ou, w, cells, (%et : A.Row.is(A.Sh.r(_), w); row), (%ev : SsQ.Here.holds(own9, h, z, _); holds))
