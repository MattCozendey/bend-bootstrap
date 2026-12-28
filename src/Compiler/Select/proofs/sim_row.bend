# selection: a run that reads an element of a flat array
# =====================================================
#
# A scalar is its own word. The fields of a row get a new cell.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_cell.bend as Ace
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh

# Room
# ----

def le.right(+b: Nat, +a: Nat, +c: Nat, h: Gc.Le(b, a)) -> Gc.Le(Nat.add(b, c), Nat.add(a, c)):
  L.lin([b, a, c], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{2n}}, [L.F{L.V{0n}, L.V{1n}}], (h, Unit{}), {==})

def room.most(+y: Rt.Layout, r: Gc.Regs, room: Gc.Regs.room(r, Sl.Row.most())) -> Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  Sh.cell.most(y, r, Sl.Row.most(), room)

def heap.pages(-y: Rt.Layout, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, h: Gc.Heap(y, Hp.State.of(Nil{}, r, g), r, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  (_, (_, (_, (a, b)))) = h
  L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), a, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), b))

def live.pages(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  (h, _) = live
  heap.pages(y, r, g, new, old, h)

def roomy.regs(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, cap: Ft.Cap(Gc.Pages.most(), Ace.Words(Hp.Eng.pages(g))), lo: Gc.Le(2n, Gc.Regs.hp(r)), hi: Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)))) -> Ace.Roomy(Hp.State.of(m, r, g)):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (cap, (hp, ([Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==}, (lo, hi)))))

def cap.of(+n: Nat, h: Gc.Le(n, U32.to_nat(Gc.Pages.most()))) -> Ft.Cap(Gc.Pages.most(), Ace.Words(n)):
  +e = {{==} : {Nat.mul(n, Nt.Page.words()) == Ace.Words(n) : Nat}}
  %e : Ft.Cap(Gc.Pages.most(), _)
  Ft.cap.of(Gc.Pages.most(), n, h)

def end.of(+a: Nat, +e: Nat, +end: Nat, eq: {end == e : Nat}, h: Gc.Le(a, end)) -> Gc.Le(a, e):
  %eq : Gc.Le(a, _)
  h

def hi.of(+y: Rt.Layout, +r: Gc.Regs, +room: Gc.Regs.room(r, Sl.Row.most()), h: Gc.And(Gc.Le(4n, Gc.Regs.end(r)), Gc.Le(Hp.Regs.most(y, r), Gc.Regs.end(r)))) -> Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Gc.Regs.end(r)):
  (_, b) = h
  K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Gc.Regs.end(r), room.most(y, r, room), b)

def lo.of(+a: Nat, h: Gc.Le(4n, a)) -> Gc.Le(2n, a):
  K.le.trans(2n, 4n, a, {==}, h)

def roomy.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Sl.Row.most())) -> Ace.Roomy(Hp.State.of(m, r, g)):
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  roomy.regs(m, r, g, cap.of(Hp.Eng.pages(g), live.pages(y, q, max, r, g, new, old, live)), lo.of(Gc.Regs.hp(r), Ce.low.of(y, fine, r, new, old, fit)),
    end.of(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)), Gc.Regs.end(r), Ce.ended(y, q, max, r, g, new, old, live), hi.of(y, r, room, Ce.end.of(y, fine, r, new, old, fit))))

# a heap with room for a row has it for the cell of any row
def roomy(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace.Roomy(Ss.Here.state(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {{==} : {Hp.State.of(m, r, g) == Ss.Here.state(Ss.Here{m, r, g, new, old}) : Nt.State}}
      %e : Ace.Roomy(_)
      roomy.of(y, layout, q, max, m, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live), room)

# Words
# -----

def scalar.plain(+v: Nt.Wd, h: Ss.T(A.Wd.is_scalar(v))) -> Ss.T(Gc.Wd.is_plain(v)):
  K.and.l(Gc.Wd.is_plain(v), Bool.not(Gc.Wd.is_arr(v)), K.and.r(Nt.Wd.is_data(v), Gc.Wd.is_plain(v) && Bool.not(Gc.Wd.is_arr(v)), h))

def leaf.holds(h: Ss.Here, +v: Nt.Wd, plain: Ss.T(Gc.Wd.is_plain(v))) -> Ss.Here.holds(h, Gc.Tree.leaf{v}, v):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Inl{({==}, plain)}

def all.nil(h: Ss.Here) -> Ss.Here.all(h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def all.con(h: Ss.Here, -x: Gc.Tree, -xs: Gc.Tree, -v: Nt.Wd, -ws: List<&2, Nt.Wd>, a: Ss.Here.holds(h, x, v), b: Ss.Here.all(h, xs, ws)) -> Ss.Here.all(h, Gc.Tree.con{x, xs}, Con{v, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, b)

def row.all(+h: Ss.Here, v: List<&2, Nt.Wd>, fine: A.Row.fine(v)) -> Ss.Here.all(h, A.Row.leaves(v), v):
  match v fine:
    case Nil{} _:
      all.nil(h)
    case Con{+w, +rest} Tuple{one, more}:
      all.con(h, Gc.Tree.leaf{w}, A.Row.leaves(rest), w, rest, leaf.holds(h, w, scalar.plain(w, one)), row.all(h, rest, more))

def row.data(v: List<&2, Nt.Wd>, fine: A.Row.fine(v)) -> {Nt.Wd.all_data(v) == True{} : Bool}:
  match v fine:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{one, more}:
      K.and.i(Nt.Wd.is_data(w), Nt.Wd.all_data(rest), K.and.l(Nt.Wd.is_data(w), Gc.Wd.is_plain(w) && Bool.not(Gc.Wd.is_arr(w)), one), row.data(rest, more))

# The run
# -------

def made.word(m: Nt.Made) -> Nt.Wd:
  match m:
    case Nt.Made{w, _}:
      w
    case Nt.Made.wrong{}:
      Nt.Wd.none{}

def made.state(m: Nt.Made) -> Nt.State:
  match m:
    case Nt.Made{_, s}:
      s
    case Nt.Made.wrong{}:
      Nt.State{Nil{}, Nil{}, 0n, 0n, Nil{}}

def after.up(+a: Nat, h: Ss.Here, k: Ss.Here, +b: Nat, +le: Gc.Le(b, a), one: Ss.Here.after(b, h, k)) -> Ss.Here.after(a, h, k):
  match h k one:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{p, Tuple{c, Tuple{+d, Tuple{e, l}}}}:
      (p, (c, (d, (e, K.le.trans(d, Nat.add(b, Gc.Regs.hp(r)), Nat.add(a, Gc.Regs.hp(r)), l, le.right(b, a, Gc.Regs.hp(r), le))))))

def room.down(h: Ss.Here, +a: Nat, +b: Nat, +le: Gc.Le(b, a), room: Ss.Here.room(h, a)) -> Ss.Here.room(h, b):
  match h:
    case Ss.Here{_, Gc.Regs{+hp, +lim, _, _, _, _, _, _}, _, _, _}:
      K.le.trans(Nat.add(b, hp), Nat.add(a, hp), lim, le.right(b, a, hp, le), room)

def reads.cell(+x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +zs: Gc.Tree, +w: Nt.Wd, +u: Nt.State, +d: {Nt.Cell.is_data(t, v) == True{} : Bool}, +le: Gc.Le(List.length(&2, Nt.Wd, v), Sl.Row.most()),
  +c: {Nt.State.cell(Ss.Here.state(h), t, v) == Nt.Made{w, u} : Nt.Made}, m: Sh.Made.here(x, h, t, v, zs)) -> Ss.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{t, True{}, zs}, Nt.Res.ret{w, u}):
  (+b, (+i, (e, (live, (after, holds))))) = m
  +q = {Equal.trans(Nt.Made, Nt.Made{w, u}, Nt.State.cell(Ss.Here.state(h), t, v), Nt.Made{b, Ss.Here.state(i)}, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(h), t, v), Nt.Made{w, u}, c), e) : {Nt.Made{w, u} == Nt.Made{b, Ss.Here.state(i)} : Nt.Made}}
  (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{made.word(y), made.state(y)}, Nt.Made{w, u}, Nt.Made{b, Ss.Here.state(i)}, q), (live, (after.up(Sl.Row.most(), h, i, List.length(&2, Nt.Wd, v), le, after),
    (%d : Ss.Here.holds(i, Gc.Tree.cell{t, _, zs}, b); holds))))))

def row.make(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), row: A.Row.is(r, v)) ->
  Sh.Made.here(x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v)):
  (+lo, +hi) = sh
  (+len, +each) = row
  +e = {Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : {r == List.length(&2, Nt.Wd, v) : Nat}}
  +n = List.length(&2, Nt.Wd, v)
  +hi2 = {(%e : Gc.Le(_, Sl.Row.most()); hi) : Gc.Le(n, Sl.Row.most())}
  Sh.cell(x, fine, h, live, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), row.all(h, v, each), (e, ((%e : Gc.Le(1n, _); lo), K.le.trans(n, Sl.Row.most(), 15n, hi2, {==}))), room.down(h, Sl.Row.most(), n, hi2, room))

def reads.row(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, +sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), +row: A.Row.is(r, v), +o: Nt.Res, reads: Ace.Reads(A.Sh{k, r, True{}}, v, Ss.Here.state(h), o)) ->
  Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, r, True{}}, v), o):
  (_, +hi) = sh
  (+len, +each) = row
  (+w, (+u, (+c, er))) = reads
  %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : Ss.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{Nt.Cell.ctor{k, r}, True{}, A.Row.leaves(v)}, _)
  reads.cell(x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), w, u, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{k, r}, v), Nt.Wd.all_data(v), True{}, Ace.data.ctor(k, r, v), row.data(v, each)), (%Equal.sym(Nat, List.length(&2, Nt.Wd, v), r, len) : Gc.Le(_, Sl.Row.most()); hi), c,
    row.make(x, fine, h, live, room, k, r, v, sh, row))

def head.fine(+r: Nat, v: List<&2, Nt.Wd>, some: Gc.Le(1n, r), row: A.Row.is(r, v)) -> {A.Wd.is_scalar(A.Row.head(v)) == True{} : Bool}:
  match v row:
    case Nil{} Tuple{+len, _}:
      K.ff({False{} == True{} : Bool}, (%Equal.sym(Nat, 0n, r, len) : Gc.Le(1n, _); some))
    case Con{_, _} Tuple{_, Tuple{one, _}}:
      one

def one.some(+k: List<&2, Word(8n)>, +r: Nat, +d: Bool, fine: A.Sh.fine(A.Sh{k, r, d})) -> Gc.Le(1n, r):
  match fine:
    case Inl{e}:
      %Equal.sym(Nat, r, 1n, Equal.cong(A.Sh, Nat, y => A.Sh.r(y), A.Sh{k, r, d}, A.Sh.one(), e)) : Gc.Le(1n, _)
      {==}
    case Inr{Tuple{_, Tuple{lo, _}}}:
      lo

def row.shape(+k: List<&2, Word(8n)>, +r: Nat, fine: A.Sh.fine(A.Sh{k, r, True{}})) -> Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())):
  match fine:
    case Inl{e}:
      K.ff(Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), Equal.sym(Bool, True{}, False{}, Equal.cong(A.Sh, Bool, y => A.Sh.d(y), A.Sh{k, r, True{}}, A.Sh.one(), e)))
    case Inr{Tuple{_, p}}:
      p

# LAW: a run that reads the element v gives a word that holds its tree
def reads(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, Ss.Here.state(h), o)) -> Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (after.up(Sl.Row.most(), h, h, 0n, {==}, Sh.after.refl(h)), leaf.holds(h, w, scalar.plain(w, head.fine(n, v, one.some(k, n, False{}, sh), row))))))))
    case A.Sh{+k, +n, True{}}:
      reads.row(x, fine, h, live, room, k, n, v, row.shape(k, n, sh), row, o, r)
