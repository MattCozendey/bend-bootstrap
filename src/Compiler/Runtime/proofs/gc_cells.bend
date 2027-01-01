# collector: new cells, loads and stores
# ======================================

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

# Bounds
# ------

# the bottom frame, the room for cells and all cells are below the end of the memory
def Below(+y: Rt.Layout, +r: Sp.Regs) -> Data:
  Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))))

def start.four(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(4n, Rt.Layout.start(y)):
  (a, _) = fine
  K.le.trans(4n, 32n, Rt.Layout.start(y), {==}, a)

def below(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +h: Sp.Regs.fit(y, r, new, old)) -> Below(y, r):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{e, Tuple{fn, Tuple{_, Tuple{fo, te}}}}}:
      +start = Rt.Layout.start(y)
      +old1 = Rt.Layout.old(y)
      +o = Wr.old.le(from, to, old, old1, top, fo)
      (K.le.trans(4n, start, hp, start.four(y, fine), Wr.fit.le(new, start, hp, fn)),
        (K.le.trans(4n, start, end, start.four(y, fine), K.le.trans(start, old1, end, K.le.add(start, Rt.Layout.nursery(y)), K.le.trans(old1, top, end, o, te))),
          (%Equal.sym(Nat, lim, Rt.Layout.lim(y), e) : Sp.Le(Nat.add(Rt.Layout.spare(y), _), end); %Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Rt.Layout.lim(y)), old1, Wr.lim.eq(y, fine)) : Sp.Le(_, end);
            K.le.trans(old1, top, end, o, te) : Sp.Le(Nat.add(Rt.Layout.spare(y), lim), end))))
    case Sp.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{fo, Tuple{x, te}}}}}:
      +start = Rt.Layout.start(y)
      +old1 = Rt.Layout.old(y)
      +o = Wr.old.le(from, to, old, old1, hp, fo)
      +b = K.le.trans(4n, start, hp, start.four(y, fine), K.le.trans(start, old1, hp, K.le.add(start, Rt.Layout.nursery(y)), o))
      (b, (K.le.trans(4n, hp, end, b, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te)), te))

def ended(+y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) ->
  {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  ((_, (_, (e, _))), _) = live
  e

# a word below the end is in the memory
def has.end(+a: Nat, -end: Nat, +pages: Nat, e: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end)) -> {Nt.Mem.has(a, pages) == True{} : Bool}:
  K.le.lt(a, Nat.mul(pages, Nt.Page.words()), (%e : Sp.Le(1n+a, _); h : Sp.Le(1n+a, Nat.mul(pages, Nt.Page.words()))))

# Where words are in no cell
# --------------------------

# the old space, when new cells go to the nursery
def old.apart(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +n: Nat, +top: Nat, small: {Hp.Regs.is_small(y, r) == True{} : Bool},
  e: {Hp.Regs.lim(r) == Rt.Layout.lim(y) : Nat}, +from: Nt.Wd, +to: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top),
  room: Sp.Alt(Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r)), {Hp.Regs.is_small(y, r) == False{} : Bool})) -> Hp.Spots.apart(old, a, n):
  match room:
    case Inl{g}:
      Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, a, n,
        (%Wr.lim.eq(y, fine) : Sp.Le(Nat.add(n, a), _); %e : Sp.Le(Nat.add(n, a), Nat.add(Rt.Layout.spare(y), _)); g : Sp.Le(Nat.add(n, a), Rt.Layout.old(y))))
    case Inr{g}:
      K.ff(Hp.Spots.apart(old, a, n), Equal.trans(Bool, False{}, Hp.Regs.is_small(y, r), True{}, Equal.sym(Bool, Hp.Regs.is_small(y, r), False{}, g), small))

def low.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  K.p2.fst(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))), below(y, fine, r, new, old, fit))

def end.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old)) ->
  Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))):
  K.p2.snd(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))), below(y, fine, r, new, old, fit))

def hp.apart(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a),
  +room: Sp.Alt(Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r)), {Hp.Regs.is_small(y, r) == False{} : Bool})) -> Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n)):
  match r fit:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (e, (fn, (_, (fo, _)))) = in
      (Hp.apart.above(new, Rt.Layout.start(y), hp, fn, a, n, past), old.apart(y, fine, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, a, n, top,
        Wr.small.yes(y, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, in), e, from, to, fo, room))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{in}:
      (_, (e, (fo, _))) = in
      ((%Equal.sym(List<&2, Sp.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, a, n); Unit{} : Hp.Spots.apart(new, a, n)), Wr.old.above(from, to, old, Rt.Layout.old(y), hp, fo, a, n, past))

def Hp.apart.hp(y, fine, r, new, old, fit, a, n, past, room):
  (K.le.trans(4n, Sp.Regs.hp(r), a, low.of(y, fine, r, new, old, fit), past), hp.apart(y, fine, r, new, old, fit, a, n, past, room))

# Cells
# -----

# the lists of cells only grow
def keeps.add(small: Bool, +p: Sp.Spot, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Hp.Keeps(m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old)):
  match small:
    case True{}:
      (Kp.same.refl(new, m), (Kp.same.refl(old, m), (Kp.more.con(p, new), (Kp.more.refl(old), {==}))))
    case False{}:
      (Kp.same.refl(new, m), (Kp.same.refl(old, m), (Kp.more.refl(new), (Kp.more.con(p, old), {==}))))

# no cell is in the nursery when new ones go to a room
def room.new(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, h: Sp.Regs.in_room(y, r, new, old)) -> {new == Nil{} : List<&2, Sp.Spot>}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      (_, (e, _)) = h
      e

# a cell at hp in a room may point to all cells
def room.gen(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +k: Nat, some: Sp.Le(1n, k), h: Sp.Regs.in_room(y, r, new, old)) ->
  {Sp.Spots.gen(Con{Sp.Spot{Sp.Regs.hp(r), k}, old}, Sp.Regs.hp(r)) == Con{Sp.Spot{Sp.Regs.hp(r), k}, old} : List<&2, Sp.Spot>}:
  match r h:
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Tuple{_, Tuple{_, Tuple{fo, _}}}:
      Wr.gen.new(from, to, old, Rt.Layout.old(y), hp, k, some, fo)

# where the new cell is
def add.where(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +fit: Sp.Regs.fit(y, r, new, old), +t: Nt.Cell, +xs: Sp.Tree, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  small: Bool, +e: {Hp.Regs.is_small(y, r) == small : Bool},
  +h: Sp.Holds.list(xs, m, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Sp.Regs.hp(r))) ->
  Kp.Where(t, xs, m, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Sp.Regs.hp(r)):
  match fit small:
    case _ True{}:
      Inl{(Inl{({==}, {==})}, h)}
    case Inl{in} False{}:
      K.ff(Kp.Where(t, xs, m, new, Con{Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old}, Sp.Regs.hp(r)), Equal.trans(Bool, False{}, Hp.Regs.is_small(y, r), True{}, Equal.sym(Bool, Hp.Regs.is_small(y, r), False{}, e), Wr.small.yes(y, r, new, old, in)))
    case Inr{+in} False{}:
      +a = Sp.Regs.hp(r)
      +ps = {Con{Sp.Spot{a, Sp.Tree.count(xs)}, old} : List<&2, Sp.Spot>}
      Inr{Inl{(Inl{({==}, {==})}, (%Equal.sym(List<&2, Sp.Spot>, Sp.Spots.gen(ps, a), ps, room.gen(y, r, new, old, Sp.Tree.count(xs), some, in)) : Sp.Holds.list(xs, m, Nil{}, _, a);
        %room.new(y, r, new, old, in) : Sp.Holds.list(xs, m, _, ps, a); h : Sp.Holds.list(xs, m, Nil{}, Sp.Spots.gen(ps, a), a)))}}

def Hp.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, xs, holds, size, some, u):
  +a = Sp.Regs.hp(r)
  +p = {Sp.Spot{a, Sp.Tree.count(xs)} : Sp.Spot}
  +small = Hp.Regs.is_small(y, r)
  Kp.cell.out(t, d, xs, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), a, u, (size, (some,
    add.where(y, fine, r, m, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), t, xs, some, small, {==},
      Hp.keep.list(xs, m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), keeps.add(small, p, m, new, old), a, {==}, holds)))))

# Stores and states
# -----------------

def Hp.store(y, q, max, m, r, g, new, old, live, a, w, le, no):
  %Equal.sym(Bool, Bool.and(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at()))), True{},
    K.and.i(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at())), has.end(a, Sp.Regs.end(r), Hp.Eng.pages(g), ended(y, q, max, r, g, new, old, live), K.lt.le(a, Sp.Regs.end(r), le)),
      (%Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, no) : {Bool.not(_) == True{} : Bool}; {==} : {Bool.not(Nat.is_eq(a, Nt.Flat.at())) == True{} : Bool}))) :
    {Nt.State.store.if(_, a, w, m, Sp.Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Hp.State.of(Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  {==}

def Hp.state(y, q, s, r, new, old, heap, fits):
  match s heap fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} Tuple{+e, Tuple{f, Tuple{end, Tuple{p, x}}}} Tuple{b, c}:
      (Hp.Eng{pages, max, oks}, ((%Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : {Nt.State{m, _, pages, max, oks} == Hp.State.of(m, r, Hp.Eng{pages, max, oks}) : Nt.State}; {==}
        : {Nt.State{m, gs, pages, max, oks} == Hp.State.of(m, r, Hp.Eng{pages, max, oks}) : Nt.State}),
        (({==}, (f, (end, (p, x)))), ((b, c), {==}))))
