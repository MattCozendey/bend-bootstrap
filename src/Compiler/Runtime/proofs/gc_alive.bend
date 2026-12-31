# The heap of a block that runs: the bounds of a layout, or only what a block needs
# ==================================================================================
#
# Live of gc_heap.bend asks for the bounds of a layout (Regs.fit): the nursery, then the old space, and no cell anywhere else. The collector needs them. A block does not: it
# makes cells between Reg.hp and the end of the room, and reads cells. So its lemmas hold for a lane too, which has places of its own and reads cells that other lanes showed.
# Loose says what they need. Alive is Live with Fit in place of Regs.fit, that is, with these bounds or with Loose.
#
# Loose goes with a layout whose grow is 0, and the bounds with one whose grow is more, as Layout.fine asks. So with a fine layout Alive is Live (alive, strict).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/nums.bend as Nu
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Flow/impl.bend as Fl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_size.bend as Z
import ./gc_write.bend as Wr
import ./gc_cells.bend as Ce
import ./gc_new.bend as Gn
import ./gc_grow.bend as Gr
import ./gc_ops.bend as O
import ./gc_mem.bend as M
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# The bounds
# ----------

# what a block needs of a layout: room below the cells for the fields of Rt.strict, and spare words for a split
def Low(+y: Rt.Layout) -> Data:
  Sp.And({Rt.Layout.grow(y) == 0n : Nat}, Sp.And(Sp.Le(Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y)), Sp.Le(Fl.Split.room(), Rt.Layout.spare(y))))

def Fine(+y: Rt.Layout) -> Data:
  Sp.Alt(Sp.Layout.fine(y), Low(y))

# each cell is between lo and hi
def Inside(ps: Spots(), +lo: Nat, +hi: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Sp.Spot{+a, +n}, rest}:
      Sp.And(Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(n, a), hi)), Inside(rest, lo, hi))

# the free words of r
def Free(+y: Rt.Layout, +r: Sp.Regs) -> Nat:
  Nat.sub(Hp.Regs.most(y, r), Sp.Regs.hp(r))

# where a new cell goes: to the nursery, or to the old space, where it may point to all cells
def Goes(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.Alt({Hp.Regs.is_small(y, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.And({Hp.Regs.is_small(y, r) == False{} : Bool}, {Sp.Spots.below(old, Sp.Regs.hp(r)) == False{} : Bool})))

def Loose(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Sp.And({Rt.Layout.grow(y) == 0n : Nat}, Sp.And(Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)), Sp.And(Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))))),
    Sp.And(Sp.And(Inside(new, Rt.Layout.start(y), Sp.Regs.end(r)), Inside(old, Rt.Layout.start(y), Sp.Regs.end(r))),
      Sp.And(Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), Free(y, r)), Hp.Spots.apart(old, Sp.Regs.hp(r), Free(y, r))), Goes(y, r, new, old))))

def Fit(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.Alt(Sp.And(Sp.Lt(0n, Rt.Layout.grow(y)), Sp.Regs.fit(y, r, new, old)), Loose(y, r, new, old))

# Hp.Live, with Fit
def Alive(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Fit(y, r, new, old), Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Upto(Hp.Eng.max(g), Sp.Pages.most())),
    Sp.And(Sp.And(Sp.Lim.grants(y, q, Hp.Eng.max(g), Hp.Eng.oks(g)), Sp.Lim.bounds(y, q, r)), {Hp.Eng.max(g) == max : Nat}))))

# Live and Alive
# --------------

def grow.of(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Lt(0n, Rt.Layout.grow(y)):
  (_, (_, (_, (_, (h, _))))) = fine
  h

# grow is not both 0 and more
def both.not(-X: Type, +y: Rt.Layout, +h: Sp.Lt(0n, Rt.Layout.grow(y)), +g: {Rt.Layout.grow(y) == 0n : Nat}) -> X:
  K.lt.zero(X, 0n, (%g : Sp.Lt(0n, _); h))

# LEMMA: Live gives it
def alive(+y: Rt.Layout, fine: Sp.Layout.fine(y), -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Hp.Live(y, q, max, r, g, new, old)) -> Alive(y, q, max, r, g, new, old):
  ((_, (f, (e, (p, m)))), ((b, c), x)) = h
  (Inl{(grow.of(y, fine), f)}, (e, ((p, m), ((b, c), x))))

# LEMMA: and with a fine layout it is Live again
def strict(+y: Rt.Layout, +fine: Sp.Layout.fine(y), -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> Hp.Live(y, q, max, r, g, new, old):
  match h:
    case Tuple{Inl{Tuple{_, f}}, Tuple{e, Tuple{Tuple{p, m}, Tuple{Tuple{b, c}, x}}}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))
    case Tuple{Inr{Tuple{Tuple{+z, _}, _}}, _}:
      both.not(Hp.Live(y, q, max, r, g, new, old), y, grow.of(y, fine), z)

def fit(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> Fit(y, r, new, old):
  (f, _) = h
  f

def pages(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  (_, (e, _)) = h
  e

def engine(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, +g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> En.Engine(g):
  (_, (_, ((p, m), _))) = h
  Gr.engine.of(g, p, Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), m))

def most(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  (_, (_, (_, (_, x)))) = h
  x

# What the layout says
# --------------------

def start.low(+y: Rt.Layout, h: Fine(y)) -> Sp.Le(Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y)):
  match h:
    case Inl{Tuple{a, _}}:
      a
    case Inr{Tuple{_, Tuple{a, _}}}:
      a

def spare.low(+y: Rt.Layout, h: Fine(y)) -> Sp.Le(Fl.Split.room(), Rt.Layout.spare(y)):
  match h:
    case Inl{Tuple{_, Tuple{b, _}}}:
      b
    case Inr{Tuple{_, Tuple{_, b}}}:
      b

def start.four(+y: Rt.Layout, h: Fine(y)) -> Sp.Le(4n, Rt.Layout.start(y)):
  K.le.trans(4n, Nat.add(Fl.Norm.room(), Rt.Strict.fields()), Rt.Layout.start(y), {==}, start.low(y, h))

# Cells between two addresses
# ---------------------------

def inside.fit(ps: Spots(), +lo: Nat, +hi: Nat, +mid: Nat, h: Sp.Spots.fit(ps, lo, mid), +t: Sp.Le(mid, hi)) -> Inside(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+a, +n}, +rest} Tuple{_, Tuple{+e, +f}}:
      ((Wr.fit.le(rest, lo, a, f), K.le.trans(Nat.add(n, a), mid, hi, e, t)), inside.fit(rest, lo, hi, a, f, K.le.trans(a, Nat.add(n, a), hi, L.le.up(n, a), K.le.trans(Nat.add(n, a), mid, hi, e, t))))

def inside.has(ps: Spots(), +lo: Nat, +hi: Nat, +a: Nat, +k: Nat, h: Inside(ps, lo, hi), g: Sp.Spots.has(ps, a, k)) -> Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)):
  match ps h g:
    case Nil{} _ g0:
      Empty.absurd(Sp.And(Sp.Le(lo, a), Sp.Le(Nat.add(k, a), hi)), g0)
    case Con{Sp.Spot{+b, +j}, +rest} Tuple{x, _} Inl{Tuple{e, f}}:
      %e : Sp.And(Sp.Le(lo, _), Sp.Le(Nat.add(k, _), hi))
      %f : Sp.And(Sp.Le(lo, b), Sp.Le(Nat.add(_, b), hi))
      x
    case Con{Sp.Spot{+b, +j}, +rest} Tuple{_, t} Inr{g0}:
      inside.has(rest, lo, hi, a, k, t, g0)

# fewer words that are apart
def apart.sub(ps: Spots(), +a: Nat, +n: Nat, +b: Nat, +m: Nat, h: Hp.Spots.apart(ps, a, n), +lo: Sp.Le(a, b), +hi: Sp.Le(Nat.add(m, b), Nat.add(n, a))) -> Hp.Spots.apart(ps, b, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{Inl{x}, t}:
      (Inl{K.le.trans(Nat.add(m, b), Nat.add(n, a), c, hi, x)}, apart.sub(rest, a, n, b, m, t, lo, hi))
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{Inr{x}, t}:
      (Inr{K.le.trans(Nat.add(k, c), a, b, x, lo)}, apart.sub(rest, a, n, b, m, t, lo, hi))

# words below a cell, and words above it
def inside.below(ps: Spots(), +lo: Nat, +hi: Nat, h: Inside(ps, lo, hi), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), lo)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+c, +k}, +rest} Tuple{Tuple{x, _}, r}:
      (Inl{K.le.trans(Nat.add(n, a), lo, c, t, x)}, inside.below(rest, lo, hi, r, a, n, t))

def free.eq(+y: Rt.Layout, +r: Sp.Regs, +le: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r))) -> {Nat.add(Free(y, r), Sp.Regs.hp(r)) == Hp.Regs.most(y, r) : Nat}:
  %K.add.comm(Sp.Regs.hp(r), Free(y, r)) : {_ == Hp.Regs.most(y, r) : Nat}
  K.le.sub(Sp.Regs.hp(r), Hp.Regs.most(y, r), le)

# n words from a on, between hp and the end of the room
def free.part(ps: Spots(), +y: Rt.Layout, +r: Sp.Regs, +le: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)), h: Hp.Spots.apart(ps, Sp.Regs.hp(r), Free(y, r)), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Hp.Spots.apart(ps, a, n):
  apart.sub(ps, Sp.Regs.hp(r), Free(y, r), a, n, h, past, (%Equal.sym(Nat, Nat.add(Free(y, r), Sp.Regs.hp(r)), Hp.Regs.most(y, r), free.eq(y, r, le)) : Sp.Le(Nat.add(n, a), _); room))

# Bounds
# ------

# where the registers are, for a lemma that needs one of the two cases
def Case(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.Alt(Sp.And(Sp.Layout.fine(y), Sp.Regs.fit(y, r, new, old)), Loose(y, r, new, old))

def case.of(+y: Rt.Layout, fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, r, new, old)) -> Case(y, r, new, old):
  match fine h:
    case Inl{f} Inl{Tuple{_, x}}:
      Inl{(f, x)}
    case Inl{+f} Inr{Tuple{Tuple{+z, _}, _}}:
      both.not(Case(y, r, new, old), y, grow.of(y, f), z)
    case Inr{Tuple{+z, _}} Inl{Tuple{+g, _}}:
      both.not(Case(y, r, new, old), y, g, z)
    case Inr{_} Inr{x}:
      Inr{x}

def start.strict(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  match r h:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo))

def hp.start(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, r, new, old)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  match h:
    case Inl{Tuple{_, f}}:
      start.strict(y, r, new, old, f)
    case Inr{Tuple{Tuple{_, Tuple{a, _}}, _}}:
      a

# gc_cells.bend, low.of
def low.of(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  K.le.trans(4n, Rt.Layout.start(y), Sp.Regs.hp(r), start.four(y, fine), hp.start(y, r, new, old, h))

def hp.most.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  match h:
    case Inl{Tuple{+f, x}}:
      Gn.hp.most(y, f, r, new, old, x)
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{b, _}}}, _}}:
      b

def hp.most(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  hp.most.of(y, r, new, old, case.of(y, fine, r, new, old, h))

def most.end.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old)) -> Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)):
  match h:
    case Inl{Tuple{+f, +x}}:
      L.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, f, r, new, old, x))
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, c}}}, _}}:
      c

# gc_cells.bend, end.of
def end.of(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old)) -> Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))):
  +c = {most.end.of(y, r, new, old, case.of(y, fine, r, new, old, h)) : Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))}
  (K.le.trans(4n, Sp.Regs.hp(r), Sp.Regs.end(r), low.of(y, fine, r, new, old, h), K.le.trans(Sp.Regs.hp(r), Hp.Regs.most(y, r), Sp.Regs.end(r), hp.most(y, fine, r, new, old, h), c)), c)

def new.start(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) -> Sp.Le(Rt.Layout.start(y), a):
  match r h:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.has.start(new, Rt.Layout.start(y), hp, a, k, fn, has)
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{+e, _}}}:
      Empty.absurd(Sp.Le(Rt.Layout.start(y), a), (%e : Sp.Spots.has(_, a, k); has))

def old.start(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(Rt.Layout.start(y), a):
  match r h:
    case Sp.Regs{_, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, _}}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), a, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), L.fst(Sp.Le(Rt.Layout.old(y), a), Sp.Le(Nat.add(k, a), top), Wr.aged.has(old, Rt.Layout.old(y), top, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Rt.Layout.old(y), top, fo), has)))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), a, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), L.fst(Sp.Le(Rt.Layout.old(y), a), Sp.Le(Nat.add(k, a), hp), Wr.aged.has(old, Rt.Layout.old(y), hp, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Rt.Layout.old(y), hp, fo), has)))

# gc_new.bend, new.end and old.end, with the first word too
def new.in.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r))):
  match h:
    case Inl{Tuple{+f, +x}}:
      (new.start(y, r, new, old, x, a, k, has), Gn.new.end(y, f, r, new, old, x, a, k, has))
    case Inr{Tuple{_, Tuple{Tuple{i, _}, _}}}:
      inside.has(new, Rt.Layout.start(y), Sp.Regs.end(r), a, k, i, has)

def old.in.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r))):
  match h:
    case Inl{Tuple{_, +x}}:
      (old.start(y, r, new, old, x, a, k, some, has), Gn.old.end(y, r, new, old, x, a, k, some, has))
    case Inr{Tuple{_, Tuple{Tuple{_, i}, _}}}:
      inside.has(old, Rt.Layout.start(y), Sp.Regs.end(r), a, k, i, has)

def new.in(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r))):
  new.in.of(y, r, new, old, case.of(y, fine, r, new, old, h), a, k, has)

def old.in(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r))):
  old.in.of(y, r, new, old, case.of(y, fine, r, new, old, h), a, k, some, has)

def new.end(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  L.snd(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r)), new.in(y, fine, r, new, old, h, a, k, has))

def old.end(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.Le(Nat.add(k, a), Sp.Regs.end(r)):
  L.snd(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), Sp.Regs.end(r)), old.in(y, fine, r, new, old, h, a, k, some, has))

# words below the start of the cells are in none
def Apart(+new: Spots(), +old: Spots(), +a: Nat, +n: Nat) -> Data:
  Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n))

def below.strict(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), Rt.Layout.start(y))) -> Apart(new, old, a, n):
  match r h:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      (Hp.apart.below(new, Rt.Layout.start(y), hp, fn, a, n, t), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, a, n, K.le.trans(Nat.add(n, a), Rt.Layout.start(y), Rt.Layout.old(y), t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{+e, Tuple{fo, _}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, a, n); Unit{}), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, a, n, K.le.trans(Nat.add(n, a), Rt.Layout.start(y), Rt.Layout.old(y), t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def below(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, r, new, old), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), Rt.Layout.start(y))) -> Apart(new, old, a, n):
  match h:
    case Inl{Tuple{_, f}}:
      below.strict(y, r, new, old, f, a, n, t)
    case Inr{Tuple{_, Tuple{Tuple{i, j}, _}}}:
      (inside.below(new, Rt.Layout.start(y), Sp.Regs.end(r), i, a, n, t), inside.below(old, Rt.Layout.start(y), Sp.Regs.end(r), j, a, n, t))

# gc_heap.bend, apart.hp: the free words are in no cell
def hp.apart.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Apart(new, old, a, n):
  match h:
    case Inl{Tuple{+f, +x}}:
      Ce.hp.apart(y, f, r, new, old, x, a, n, past, Inl{room})
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{+b, _}}}, Tuple{_, Tuple{Tuple{i, j}, _}}}}:
      (free.part(new, y, r, b, i, a, n, past, room), free.part(old, y, r, b, j, a, n, past, room))

def hp.apart(+y: Rt.Layout, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Apart(new, old, a, n):
  hp.apart.of(y, r, new, old, case.of(y, fine, r, new, old, h), a, n, past, room)

# hp moves up
# -----------

# a place past the young cells stays one
def below.up(ps: Spots(), +a: Nat, +b: Nat, h: {Sp.Spots.below(ps, a) == False{} : Bool}, +t: Sp.Le(a, b)) -> {Sp.Spots.below(ps, b) == False{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{Sp.Spot{+c, 0n}, _}:
      O.not.lt(b, c, K.le.trans(c, a, b, K.lt.not(a, c, h), t))
    case Con{Sp.Spot{+c, 1n+_}, +rest}:
      below.up(rest, a, b, h, t)

def goes.at(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), h: Goes(y, r, new, old)) -> Goes(y, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} Inl{e}:
      Inl{e}
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inr{Tuple{e, Tuple{s, b}}}:
      Inr{(e, (s, below.up(old, hp, a, b, past)))}

def sub.up(ps: Spots(), +hp: Nat, +a: Nat, +top: Nat, h: Hp.Spots.apart(ps, hp, Nat.sub(top, hp)), +past: Sp.Le(hp, a), +room: Sp.Le(a, top)) -> Hp.Spots.apart(ps, a, Nat.sub(top, a)):
  apart.sub(ps, hp, Nat.sub(top, hp), a, Nat.sub(top, a), h, past, (%K.add.comm(hp, Nat.sub(top, hp)) : Sp.Le(Nat.add(Nat.sub(top, a), a), _); %Equal.sym(Nat, Nat.add(hp, Nat.sub(top, hp)), top, K.le.sub(hp, top, K.le.trans(hp, a, top, past, room))) : Sp.Le(Nat.add(Nat.sub(top, a), a), _);
    %K.add.comm(a, Nat.sub(top, a)) : Sp.Le(_, top); %Equal.sym(Nat, Nat.add(a, Nat.sub(top, a)), top, K.le.sub(a, top, room)) : Sp.Le(_, top); K.le.refl(top)))

def loose.move(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Loose(y, r, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Loose(y, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{Tuple{z, Tuple{s, Tuple{_, m}}}, Tuple{i, Tuple{Tuple{f1, f2}, g}}}:
      ((z, (K.le.trans(Rt.Layout.start(y), hp, a, s, past), (room, m))), (i, ((sub.up(new, hp, a, Nat.add(Rt.Layout.spare(y), lim), f1, past, room), sub.up(old, hp, a, Nat.add(Rt.Layout.spare(y), lim), f2, past, room)),
        goes.at(y, Sp.Regs{hp, lim, from, to, top, full, end, next}, new, old, a, past, g))))

def fit.move.of(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, r, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Fit(y, Hp.Regs.at(r, a), new, old):
  match h:
    case Inl{Tuple{+f, +x}}:
      Inl{(grow.of(y, f), Wr.fit.move(y, f, r, new, old, x, a, past, room))}
    case Inr{x}:
      Inr{loose.move(y, r, new, old, x, a, past, room)}

# the registers of the old space do not change with hp
def alive.at(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat, +new2: Spots(), +old2: Spots(), h: Alive(y, q, max, r, g, new, old), f: Fit(y, Hp.Regs.at(r, a), new2, old2)) -> Alive(y, q, max, Hp.Regs.at(r, a), g, new2, old2):
  match q r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{e, Tuple{p, Tuple{Tuple{b, c}, x}}}}:
      (f, (e, (p, ((b, c), x))))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{e, Tuple{p, Tuple{Tuple{b, c}, x}}}}:
      (f, (e, (p, ((b, c), x))))

# LEMMA: gc_heap.bend, up
def up(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Alive(y, q, max, Hp.Regs.at(r, a), g, new, old):
  alive.at(y, q, max, r, g, new, old, a, new, old, live, fit.move.of(y, r, new, old, case.of(y, fine, r, new, old, fit(y, q, max, r, g, new, old, live)), a, past, room))

# LEMMA: gc_heap.bend, next
def next(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), h: Alive(y, q, max, r, g, new, old), +w: Nt.Wd) -> Alive(y, q, max, Hp.Regs.keep(r, w), g, new, old):
  match q r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{f, Tuple{e, Tuple{p, Tuple{Tuple{b, c}, x}}}}:
      (f, (e, (p, ((b, c), x))))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{f, Tuple{e, Tuple{p, Tuple{Tuple{b, c}, x}}}}:
      (f, (e, (p, ((b, c), x))))
