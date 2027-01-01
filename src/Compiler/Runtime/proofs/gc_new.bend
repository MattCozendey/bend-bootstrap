# collector: State.cell, loads from cells, and the free words
# ===========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_size.bend as Z
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_fits.bend as Ft

# A new cell
# ----------

def Cell.test(+r: Sp.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>) -> Bool:
  +n = List.length(&2, Nt.Wd, ws)
  Bool.and(Bool.and(Nat.is_lt(Nt.Flat.at(), Sp.Regs.hp(r)), Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))), Nt.Cell.fits(t, n, ws))

def cell.run(+m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +h: {Cell.test(r, g, t, ws) == True{} : Bool}) ->
  {Nt.State.cell(Hp.State.of(m, r, g), t, ws) ==
    Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}, Hp.State.of(Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.Regs.at(r, Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r))), g)} : Nt.Made}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      %Equal.sym(Bool, Cell.test(Sp.Regs{hp, lim, from, to, top, full, end, next}, g, t, ws), True{}, h) :
        {Nt.State.cell.if(_, t, ws, hp, m, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) ==
          Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), hp, True{}}, Hp.State.of(Nt.Mem.put(ws, m, hp), Sp.Regs{Nat.add(List.length(&2, Nt.Wd, ws), hp), lim, from, to, top, full, end, next}, g)} : Nt.Made}
      {==}

# the first word that was written
def first.put(ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, some: Sp.Le(1n, Z.len(ws))) -> {Nt.Mem.get(Nt.Mem.put(ws, m, a), a) == Z.first(ws) : Nt.Wd}:
  match ws:
    case Nil{}:
      K.ff({Nt.Mem.get(m, a) == Nt.Wd.raw{Nil{}} : Nt.Wd}, some)
    case Con{+w, +rest}:
      Equal.cong(List<&2, Nt.Wd>, Nt.Wd, vs => Nt.Mem.get(vs, 0n), Hp.Mem.words(Z.len(Con{w, rest}), Nt.Mem.put(Con{w, rest}, m, a), a), Con{w, rest}, Hp.put.words(Con{w, rest}, m, a))

def hp.most(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} Inl{Tuple{e, Tuple{_, Tuple{le, _}}}}:
      %Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : Sp.Le(hp, Nat.add(Rt.Layout.spare(y), _))
      %Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), Rt.Layout.old(y), Wr.lim.eq(y, fine)) : Sp.Le(hp, _)
      le
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}:
      x

def cell.test(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) ->
  {Cell.test(r, g, t, ws) == True{} : Bool}:
  +n = List.length(&2, Nt.Wd, ws)
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +a = Nat.is_lt(Nt.Flat.at(), Sp.Regs.hp(r))
  +b = Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
  K.and.i(Bool.and(a, b), Nt.Cell.fits(t, n, ws),
    K.and.i(a, b, K.le.lt(Nt.Flat.at(), Sp.Regs.hp(r), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, Ce.low.of(y, fine, r, new, old, fit))),
      (%Ce.ended(y, q, max, r, g, new, old, live) : {Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), _) == True{} : Bool};
        K.le.trans(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r), Sp.Regs.end(r), room, K.p2.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)))
        : {b == True{} : Bool})),
    Z.shape.fits(t, ws, Z.all.flagged(xs, m, new, old, ws, holds), shape))

# the words of the new cell hold its trees
def cell.list(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +cnt: {List.length(&2, Nt.Wd, ws) == Sp.Tree.count(xs) : Nat},
  held: Sp.Holds.all(xs, Nt.Mem.put(ws, m, a), new, old, ws)) -> Sp.Holds.list(xs, Nt.Mem.put(ws, m, a), new, old, a):
  Hp.holds.words(xs, Nt.Mem.put(ws, m, a), new, old, a,
    (%cnt : Sp.Holds.all(xs, Nt.Mem.put(ws, m, a), new, old, Hp.Mem.words(_, Nt.Mem.put(ws, m, a), a));
     %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(List.length(&2, Nt.Wd, ws), Nt.Mem.put(ws, m, a), a), ws, Hp.put.words(ws, m, a)) : Sp.Holds.all(xs, Nt.Mem.put(ws, m, a), new, old, _);
     held : Sp.Holds.all(xs, Nt.Mem.put(ws, m, a), new, old, Hp.Mem.words(Sp.Tree.count(xs), Nt.Mem.put(ws, m, a), a))))

def cell.size(+t: Nt.Cell, +m: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +k: Nat, +a: Nat, cnt: {List.length(&2, Nt.Wd, ws) == k : Nat}, +some: Sp.Le(1n, Z.len(ws)),
  h: {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{Z.len(ws)}} : Maybe<&2, Nt.Wd>}) -> {Nt.Op.size.of(t, Nt.Mem.get(Nt.Mem.put(ws, m, a), a)) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(Nt.Mem.put(ws, m, a), a), Z.first(ws), first.put(ws, m, a, some)) : {Nt.Op.size.of(t, _) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}
  %cnt : {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  h

def cell.some(+k: Nat, -n: Nat, e: {n == k : Nat}, h: Sp.Le(1n, n)) -> Sp.Le(1n, k):
  %e : Sp.Le(1n, _)
  h

# the pointer to it
def cell.holds(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +held: Sp.Holds.all(xs, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old, ws), sized: Z.Sized(t, Z.len(ws), Z.first(ws)),
  +cnt: {List.length(&2, Nt.Wd, ws) == Sp.Tree.count(xs) : Nat}) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), True{}}):
  (+some, size) = sized
  +a = Sp.Regs.hp(r)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  %Equal.sym(Nat, List.length(&2, Nt.Wd, ws), Sp.Tree.count(xs), cnt) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, Hp.New.add(small, Sp.Spot{a, _}, new), Hp.Old.add(small, Sp.Spot{a, _}, old), Nt.Wd.ptr{t, d, a, True{}})
  Hp.up.holds(y, fine, q, max, m2, r, g, new, old, live, t, d, xs, cell.list(m, new, old, ws, xs, a, cnt, held), cell.size(t, m, ws, Sp.Tree.count(xs), a, cnt, some, size),
    cell.some(Sp.Tree.count(xs), List.length(&2, Nt.Wd, ws), cnt, some), True{})

def cell.keeps(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +ws: List<&2, Nt.Wd>,
  +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Keeps(m, new, old, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old):
  +a = Sp.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  +ap = Ce.hp.apart(y, fine, r, new, old, fit, a, n, K.le.refl(a), Inl{room})
  Hp.put(m, new, old, ws, a, Ce.low.of(y, fine, r, new, old, fit), K.p2.fst(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n), ap), K.p2.snd(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n), ap))

def Hp.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, holds, shape, room):
  +a = Sp.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  +p = {Sp.Spot{a, n} : Sp.Spot}
  +fit = Wr.live.fit(y, q, max, r, g, new, old, live)
  +k1 = cell.keeps(y, fine, m, r, new, old, fit, ws, room)
  +sized = Z.shape.size(t, ws, shape)
  +some = K.p2.fst(Sp.Le(1n, n), {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{Z.len(ws)}} : Maybe<&2, Nt.Wd>}, sized)
  (cell.run(m, r, g, t, ws, cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, holds, shape, room)),
    (Hp.up.cell(y, fine, q, max, r, g, new, old, live, n, some, Nat.add(n, a), K.le.refl(Nat.add(n, a)), room),
      (Hp.keeps.trans(m, new, old, m2, new, old, m2, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), k1, Ce.keeps.add(small, p, m2, new, old)),
        cell.holds(y, fine, q, max, m, r, g, new, old, live, t, Nt.Cell.is_data(t, ws), ws, xs, Hp.keep.all(xs, m, new, old, m2, new, old, k1, ws, holds), sized, Hp.holds.count(xs, m, new, old, ws, holds)))))

# Loads
# -----

def at.lt(xs: Sp.Tree, i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Sp.Le(1n+i, Sp.Tree.count(xs)):
  match xs i:
    case Sp.Tree.con{_, +rest} 0n:
      K.le.of_zero(Sp.Tree.count(rest))
    case Sp.Tree.con{_, rest} 1n+p:
      at.lt(rest, p, x, at)
    case Sp.Tree.nil{} +i0:
      K.none.some(Sp.Tree, Sp.Le(1n+i0, 0n), x, at)
    case Sp.Tree.leaf{_} +i0:
      K.none.some(Sp.Tree, Sp.Le(1n+i0, 0n), x, at)
    case Sp.Tree.cell{_, _, _} +i0:
      K.none.some(Sp.Tree, Sp.Le(1n+i0, 0n), x, at)

def is_none(ps: List<&2, Sp.Spot>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# a cell is below the end of the memory
def new.end(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  match r new fit:
    case Sp.Regs{+hp, _, +from, +to, +top, _, +end, _} +new0 Inl{in}:
      (_, (fn, (le, (fo, te)))) = in
      +old1 = Rt.Layout.old(y)
      K.le.trans(Nat.add(k, a), hp, end, Wr.has.end(new0, Rt.Layout.start(y), hp, a, k, fn, has), K.le.trans(hp, old1, end, le, K.le.trans(old1, top, end, Wr.old.le(from, to, old, old1, top, fo), te)))
    case Sp.Regs{_, _, _, _, _, _, _, _} Nil{} Inr{_}:
      match has:
    case Sp.Regs{_, _, _, _, _, _, +end, _} Con{+p, +rest} Inr{in}:
      (_, (e, _)) = in
      K.ff(Sp.Le(Nat.add(k, a), end), Equal.cong(List<&2, Sp.Spot>, Bool, ps => is_none(ps), Con{p, rest}, Nil{}, e))

def old.end(+y: Rt.Layout, r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  match r fit:
    case Sp.Regs{_, _, +from, +to, +top, _, +end, _} Inl{in}:
      (_, (_, (_, (fo, te)))) = in
      K.le.trans(Nat.add(k, a), top, end, Wr.old.has(from, to, old, Rt.Layout.old(y), top, fo, a, k, some, has), te)
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{in}:
      (_, (_, (fo, (x, te)))) = in
      K.le.trans(Nat.add(k, a), hp, end, Wr.old.has(from, to, old, Rt.Layout.old(y), hp, fo, a, k, some, has), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te))

# the word i of a cell of k words
def load.run(+m: List<&2, Nt.Wd>, +pages: Nat, +end: Nat, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +i: Nat, +k: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +lt: Sp.Le(1n+i, k), +le: Sp.Le(Nat.add(k, a), end)) ->
  {Nt.Mem.load(m, pages, Nt.Wd.ptr{t, d, a, o}, i) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Bool, Nt.Mem.has(Nat.add(i, a), pages), True{}, Ce.has.end(Nat.add(i, a), end, pages, e,
      L.le([i, a, k, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, (lt, (le, {==}))))) :
    {Nt.Mem.load.if(_, m, Nat.add(i, a)) == Some{Nt.Mem.get(m, Nat.add(i, a))} : Maybe<&2, Nt.Wd>}
  {==}

def leaves.at(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +a: Nat, i: Nat, +x: Sp.Tree, h: Sp.Holds.leaves(xs, m, a), at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  {x == Sp.Tree.leaf{Nt.Mem.get(m, Nat.add(i, a))} : Sp.Tree}:
  match xs i h:
    case Sp.Tree.con{Sp.Tree.leaf{+w}, _} 0n Tuple{e, _}:
      %K.some.inj(Sp.Tree, Sp.Tree.leaf{w}, x, at) : {_ == Sp.Tree.leaf{Nt.Mem.get(m, a)} : Sp.Tree}
      Equal.cong(Nt.Wd, Sp.Tree, v => Sp.Tree.leaf{v}, w, Nt.Mem.get(m, a), e)
    case Sp.Tree.con{Sp.Tree.leaf{_}, +rest} 1n+(+p) Tuple{_, Tuple{_, t}}:
      %K.add.succ(p, a) : {x == Sp.Tree.leaf{Nt.Mem.get(m, _)} : Sp.Tree}
      leaves.at(rest, m, 1n+a, p, x, t, at)
    case Sp.Tree.nil{} +i0 _:
      K.none.some(Sp.Tree, {x == Sp.Tree.leaf{Nt.Mem.get(m, Nat.add(i0, a))} : Sp.Tree}, x, at)
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} _ h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.nil{}, _} _ h0:
      match h0:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} _ h0:
      match h0:
    case Sp.Tree.leaf{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} _ h0:
      match h0:

def Loaded(+m: List<&2, Nt.Wd>, +pages: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +v: Nt.Wd) -> Data:
  Sp.And({Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))

def load.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +pages: Nat, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +end: {Sp.Regs.end(r) == Nat.mul(pages, Nt.Page.words()) : Nat},
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, old, a)))), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Sigma<Nt.Wd, v => Loaded(m, pages, new, old, t, w, i, x, v)>:
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          load.run(m, pages, Sp.Regs.end(r), t, d, a, o, i, k, end, at.lt(xs, i, x, at), new.end(y, fine, r, new, old, fit, a, k, has)) : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inl{Hp.load.at(xs, m, new, old, a, kids, i, x, at)}))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          load.run(m, pages, Sp.Regs.end(r), t, d, a, o, i, k, end, at.lt(xs, i, x, at), old.end(y, r, new, old, fit, a, k, some, has)) : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inl{Hp.keep(x, m, Nil{}, Sp.Spots.gen(old, a), m, new, old, (Unit{}, (Kp.same.refl(Sp.Spots.gen(old, a), m), (Kp.more.nil(new), (Kp.gen.more(old, a), {==})))), v, Hp.load.at(xs, m, Nil{}, Sp.Spots.gen(old, a), a, kids, i, x, at))}))
    case Inr{Inr{(f, (+g, (+n, lv)))}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          load.run(m, pages, Sp.Regs.end(r), t, d, a, o, i, k, end, at.lt(xs, i, x, at),
            (%Equal.sym(Nat, k, 2n, n) : Sp.Le(Nat.add(_, a), Sp.Regs.end(r)); %Equal.sym(Nat, a, Rt.Bottom.frame(), g) : Sp.Le(Nat.add(2n, _), Sp.Regs.end(r));
              K.p2.fst(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)) : Sp.Le(Nat.add(k, a), Sp.Regs.end(r))))
          : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inr{(f, leaves.at(xs, m, a, i, x, lv, at))}))

def Hp.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, holds, i, x, at):
  load.of(y, fine, m, r, Hp.Eng.pages(g), new, old, Wr.live.fit(y, q, max, r, g, new, old, live), Ce.ended(y, q, max, r, g, new, old, live), t, d, xs, w, Kp.cell.inv(t, d, xs, m, new, old, w, holds), i, x, at)
