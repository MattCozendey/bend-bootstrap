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

# the words of the memory
def Top(+g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.pages(g), Nt.Page.words())

# the registers r of a memory of top words: new cells are new ones, and no cell is in the free words. The cells may be anywhere from start on
def Loose(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Sp.And({Rt.Layout.grow(y) == 0n : Nat}, Sp.And(Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)), Sp.And(Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.Le(Sp.Regs.end(r), top))))),
    Sp.And(Sp.And(Inside(new, Rt.Layout.start(y), top), Inside(old, Rt.Layout.start(y), top)),
      Sp.And(Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), Free(y, r)), Hp.Spots.apart(old, Sp.Regs.hp(r), Free(y, r))), {Hp.Regs.is_small(y, r) == True{} : Bool})))

def Fit(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.Alt(Sp.And(Sp.And(Sp.Lt(0n, Rt.Layout.grow(y)), {Sp.Regs.end(r) == top : Nat}), Sp.Regs.fit(y, r, new, old)), Loose(y, top, r, new, old))

# Hp.Live, with Fit
def Alive(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  Sp.And(Fit(y, Top(g), r, new, old), Sp.And(Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Upto(Hp.Eng.max(g), Sp.Pages.most())),
    Sp.And(Sp.And(Sp.Lim.grants(y, q, Hp.Eng.max(g), Hp.Eng.oks(g)), Sp.Lim.bounds(y, q, r)), {Hp.Eng.max(g) == max : Nat})))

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
  (Inl{((grow.of(y, fine), e), f)}, ((p, m), ((b, c), x)))

# LEMMA: and with a fine layout it is Live again
def strict(+y: Rt.Layout, +fine: Sp.Layout.fine(y), -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> Hp.Live(y, q, max, r, g, new, old):
  match h:
    case Tuple{Inl{Tuple{Tuple{_, e}, f}}, Tuple{Tuple{p, m}, Tuple{Tuple{b, c}, x}}}:
      (({==}, (f, (e, (p, m)))), ((b, c), x))
    case Tuple{Inr{Tuple{Tuple{+z, _}, _}}, _}:
      both.not(Hp.Live(y, q, max, r, g, new, old), y, grow.of(y, fine), z)

def fit(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> Fit(y, Top(g), r, new, old):
  (f, _) = h
  f

def engine(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, +g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> En.Engine(g):
  (_, ((p, m), _)) = h
  Gr.engine.of(g, p, Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), m))

def pages(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), -h: Alive(y, q, max, r, g, new, old)) -> {Top(g) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  {==}

# gc_ensure.bend and others: the pages and the most of them
def counts(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> Sp.And(Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Sp.Upto(Hp.Eng.max(g), Sp.Pages.most())):
  (_, (p, _)) = h
  p

def max.of(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), h: Alive(y, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  (_, (_, (_, x))) = h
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
def Case(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots()) -> Data:
  Sp.Alt(Sp.And(Sp.And(Sp.Layout.fine(y), {Sp.Regs.end(r) == top : Nat}), Sp.Regs.fit(y, r, new, old)), Loose(y, top, r, new, old))

def case.of(+y: Rt.Layout, +top: Nat, fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, top, r, new, old)) -> Case(y, top, r, new, old):
  match fine h:
    case Inl{f} Inl{Tuple{Tuple{_, e}, x}}:
      Inl{((f, e), x)}
    case Inl{+f} Inr{Tuple{Tuple{+z, _}, _}}:
      both.not(Case(y, top, r, new, old), y, grow.of(y, f), z)
    case Inr{Tuple{+z, _}} Inl{Tuple{Tuple{+g, _}, _}}:
      both.not(Case(y, top, r, new, old), y, g, z)
    case Inr{_} Inr{x}:
      Inr{x}

def start.strict(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  match r h:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo))

def hp.start(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, top, r, new, old)) -> Sp.Le(Rt.Layout.start(y), Sp.Regs.hp(r)):
  match h:
    case Inl{Tuple{_, f}}:
      start.strict(y, r, new, old, f)
    case Inr{Tuple{Tuple{_, Tuple{a, _}}, _}}:
      a

# gc_cells.bend, low.of
def low.of(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  K.le.trans(4n, Rt.Layout.start(y), Sp.Regs.hp(r), start.four(y, fine), hp.start(y, top, r, new, old, h))

def hp.most.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  match h:
    case Inl{Tuple{Tuple{+f, _}, x}}:
      Gn.hp.most(y, f, r, new, old, x)
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{b, _}}}, _}}:
      b

def hp.most(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  hp.most.of(y, top, r, new, old, case.of(y, top, fine, r, new, old, h))

def most.end.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old)) -> Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)):
  match h:
    case Inl{Tuple{Tuple{+f, +e}, +x}}:
      L.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, f, r, new, old, x))
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{c, _}}}}, _}}:
      c

# gc_cells.bend, end.of
def end.of(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old)) -> Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))):
  +c = {most.end.of(y, top, r, new, old, case.of(y, top, fine, r, new, old, h)) : Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))}
  (K.le.trans(4n, Sp.Regs.hp(r), Sp.Regs.end(r), low.of(y, top, fine, r, new, old, h), K.le.trans(Sp.Regs.hp(r), Hp.Regs.most(y, r), Sp.Regs.end(r), hp.most(y, top, fine, r, new, old, h), c)), c)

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

# the end of the lane is in the memory
def end.top(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, top, r, new, old)) -> Sp.Le(Sp.Regs.end(r), top):
  match h:
    case Inl{Tuple{Tuple{_, e}, _}}:
      %e : Sp.Le(Sp.Regs.end(r), _)
      K.le.refl(Sp.Regs.end(r))
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, c}}}}, _}}:
      c

# gc_new.bend, new.end and old.end, with the first word too
def new.in.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top)):
  match h:
    case Inl{Tuple{Tuple{+f, +e}, +x}}:
      (new.start(y, r, new, old, x, a, k, has), (%e : Sp.Le(Nat.add(k, a), _); Gn.new.end(y, f, r, new, old, x, a, k, has)))
    case Inr{Tuple{_, Tuple{Tuple{i, _}, _}}}:
      inside.has(new, Rt.Layout.start(y), top, a, k, i, has)

def old.in.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top)):
  match h:
    case Inl{Tuple{Tuple{_, +e}, +x}}:
      (old.start(y, r, new, old, x, a, k, some, has), (%e : Sp.Le(Nat.add(k, a), _); Gn.old.end(y, r, new, old, x, a, k, some, has)))
    case Inr{Tuple{_, Tuple{Tuple{_, i}, _}}}:
      inside.has(old, Rt.Layout.start(y), top, a, k, i, has)

def new.in(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top)):
  new.in.of(y, top, r, new, old, case.of(y, top, fine, r, new, old, h), a, k, has)

def old.in(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top)):
  old.in.of(y, top, r, new, old, case.of(y, top, fine, r, new, old, h), a, k, some, has)

def new.end(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +k: Nat, +has: Sp.Spots.has(new, a, k)) -> Sp.Le(Nat.add(k, a), top):
  L.snd(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top), new.in(y, top, fine, r, new, old, h, a, k, has))

def old.end(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), +has: Sp.Spots.has(old, a, k)) -> Sp.Le(Nat.add(k, a), top):
  L.snd(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top), old.in(y, top, fine, r, new, old, h, a, k, some, has))

# words below the start of the cells are in none
def Apart(+new: Spots(), +old: Spots(), +a: Nat, +n: Nat) -> Data:
  Sp.And(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n))

def below.strict(+y: Rt.Layout, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Sp.Regs.fit(y, r, new, old), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), Rt.Layout.start(y))) -> Apart(new, old, a, n):
  match r h:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      (Hp.apart.below(new, Rt.Layout.start(y), hp, fn, a, n, t), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, a, n, K.le.trans(Nat.add(n, a), Rt.Layout.start(y), Rt.Layout.old(y), t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{+e, Tuple{fo, _}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, a, n); Unit{}), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, a, n, K.le.trans(Nat.add(n, a), Rt.Layout.start(y), Rt.Layout.old(y), t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def below(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Fit(y, top, r, new, old), +a: Nat, +n: Nat, +t: Sp.Le(Nat.add(n, a), Rt.Layout.start(y))) -> Apart(new, old, a, n):
  match h:
    case Inl{Tuple{_, f}}:
      below.strict(y, r, new, old, f, a, n, t)
    case Inr{Tuple{_, Tuple{Tuple{i, j}, _}}}:
      (inside.below(new, Rt.Layout.start(y), top, i, a, n, t), inside.below(old, Rt.Layout.start(y), top, j, a, n, t))

# gc_heap.bend, apart.hp: the free words are in no cell
def hp.apart.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Apart(new, old, a, n):
  match h:
    case Inl{Tuple{Tuple{+f, +e}, +x}}:
      Ce.hp.apart(y, f, r, new, old, x, a, n, past, Inl{room})
    case Inr{Tuple{Tuple{_, Tuple{_, Tuple{+b, _}}}, Tuple{_, Tuple{Tuple{i, j}, _}}}}:
      (free.part(new, y, r, b, i, a, n, past, room), free.part(old, y, r, b, j, a, n, past, room))

def hp.apart(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Apart(new, old, a, n):
  hp.apart.of(y, top, r, new, old, case.of(y, top, fine, r, new, old, h), a, n, past, room)

def top.up(+a: Nat, +b: Nat, +e: Nat, +top: Nat, h: Sp.And(Sp.Le(a, e), Sp.Le(b, e)), +t: Sp.Le(e, top)) -> Sp.And(Sp.Le(a, top), Sp.Le(b, top)):
  (x, y) = h
  (K.le.trans(a, e, top, x, t), K.le.trans(b, e, top, y, t))

# gc_cells.bend, end.of, with the end of the memory
def top.of(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old)) -> Sp.And(Sp.Le(4n, top), Sp.Le(Hp.Regs.most(y, r), top)):
  top.up(4n, Hp.Regs.most(y, r), Sp.Regs.end(r), top, end.of(y, top, fine, r, new, old, h), end.top(y, top, r, new, old, h))

# gc_heap.bend, apart.hp
def apart.hp(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +r: Sp.Regs, +new: Spots(), +old: Spots(), +h: Fit(y, top, r, new, old), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r))) -> Sp.And(Sp.Le(4n, a), Apart(new, old, a, n)):
  (K.le.trans(4n, Sp.Regs.hp(r), a, low.of(y, top, fine, r, new, old, h), past), hp.apart(y, top, fine, r, new, old, h, a, n, past, room))

# hp moves up
# -----------

def sub.up(ps: Spots(), +hp: Nat, +a: Nat, +top: Nat, h: Hp.Spots.apart(ps, hp, Nat.sub(top, hp)), +past: Sp.Le(hp, a), +room: Sp.Le(a, top)) -> Hp.Spots.apart(ps, a, Nat.sub(top, a)):
  apart.sub(ps, hp, Nat.sub(top, hp), a, Nat.sub(top, a), h, past, (%K.add.comm(hp, Nat.sub(top, hp)) : Sp.Le(Nat.add(Nat.sub(top, a), a), _); %Equal.sym(Nat, Nat.add(hp, Nat.sub(top, hp)), top, K.le.sub(hp, top, K.le.trans(hp, a, top, past, room))) : Sp.Le(Nat.add(Nat.sub(top, a), a), _);
    %K.add.comm(a, Nat.sub(top, a)) : Sp.Le(_, top); %Equal.sym(Nat, Nat.add(a, Nat.sub(top, a)), top, K.le.sub(a, top, room)) : Sp.Le(_, top); K.le.refl(top)))

# the end does not move with hp
def end.at(+top: Nat, r: Sp.Regs, +a: Nat, h: {Sp.Regs.end(r) == top : Nat}) -> {Sp.Regs.end(Hp.Regs.at(r, a)) == top : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      h

def loose.move(+y: Rt.Layout, +top: Nat, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Loose(y, top, r, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Loose(y, top, Hp.Regs.at(r, a), new, old):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} Tuple{Tuple{z, Tuple{s, Tuple{_, m}}}, Tuple{i, Tuple{Tuple{f1, f2}, g}}}:
      ((z, (K.le.trans(Rt.Layout.start(y), hp, a, s, past), (room, m))), (i, ((sub.up(new, hp, a, Nat.add(Rt.Layout.spare(y), lim), f1, past, room), sub.up(old, hp, a, Nat.add(Rt.Layout.spare(y), lim), f2, past, room)), g)))

def fit.move.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Fit(y, top, Hp.Regs.at(r, a), new, old):
  match h:
    case Inl{Tuple{Tuple{+f, e}, +x}}:
      Inl{((grow.of(y, f), end.at(top, r, a, e)), Wr.fit.move(y, f, r, new, old, x, a, past, room))}
    case Inr{x}:
      Inr{loose.move(y, top, r, new, old, x, a, past, room)}

# and past a new cell of n words at hp
def loose.cell(+y: Rt.Layout, +top: Nat, r: Sp.Regs, +new: Spots(), +old: Spots(), h: Loose(y, top, r, new, old), +n: Nat, +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Loose(y, top, Hp.Regs.at(r, a), Con{Sp.Spot{Sp.Regs.hp(r), n}, new}, old):
  match r h:
    case Sp.Regs{+hp, +lim, _, _, _, _, +end, _} Tuple{Tuple{z, Tuple{+s, Tuple{_, Tuple{+m, +t}}}}, Tuple{Tuple{i, j}, Tuple{Tuple{f1, f2}, g}}}:
      +most = Nat.add(Rt.Layout.spare(y), lim)
      +up = K.le.trans(hp, Nat.add(n, hp), a, L.le.up(n, hp), past)
      ((z, (K.le.trans(Rt.Layout.start(y), hp, a, s, up), (room, (m, t)))), ((((s, K.le.trans(Nat.add(n, hp), a, top, past, K.le.trans(a, most, top, room, K.le.trans(most, end, top, m, t)))), i), j),
        (((Inr{past}, sub.up(new, hp, a, most, f1, up, room)), sub.up(old, hp, a, most, f2, up, room)), g)))

def loose.small(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Loose(y, top, r, new, old)) -> {Hp.Regs.is_small(y, r) == True{} : Bool}:
  (_, (_, (_, s))) = h
  s

def fit.cell.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Fit(y, top, Hp.Regs.at(r, a), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match h:
    case Inl{Tuple{Tuple{+f, e}, +x}}:
      Inl{((grow.of(y, f), end.at(top, r, a, e)), Wr.fit.cell(y, f, r, new, old, x, n, some, a, past, room))}
    case Inr{+x}:
      %Equal.sym(Bool, Hp.Regs.is_small(y, r), True{}, loose.small(y, top, r, new, old, x)) : Fit(y, top, Hp.Regs.at(r, a), Hp.New.add(_, Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(_, Sp.Spot{Sp.Regs.hp(r), n}, old))
      Inr{loose.cell(y, top, r, new, old, x, n, a, past, room)}

# the registers of the old space do not change with hp
def alive.at(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +a: Nat, +new2: Spots(), +old2: Spots(), h: Alive(y, q, max, r, g, new, old), f: Fit(y, Top(g), Hp.Regs.at(r, a), new2, old2)) -> Alive(y, q, max, Hp.Regs.at(r, a), g, new2, old2):
  match q r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{p, Tuple{Tuple{b, c}, x}}}:
      (f, (p, ((b, c), x)))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{_, Tuple{p, Tuple{Tuple{b, c}, x}}}:
      (f, (p, ((b, c), x)))

# LEMMA: gc_heap.bend, up
def up(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) -> Alive(y, q, max, Hp.Regs.at(r, a), g, new, old):
  alive.at(y, q, max, r, g, new, old, a, new, old, live, fit.move.of(y, Top(g), r, new, old, case.of(y, Top(g), fine, r, new, old, fit(y, q, max, r, g, new, old, live)), a, past, room))

# LEMMA: gc_heap.bend, up.cell
def up.cell(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Alive(y, q, max, Hp.Regs.at(r, a), g, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  +small = Hp.Regs.is_small(y, r)
  alive.at(y, q, max, r, g, new, old, a, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), n}, old), live,
    fit.cell.of(y, Top(g), r, new, old, case.of(y, Top(g), fine, r, new, old, fit(y, q, max, r, g, new, old, live)), n, some, a, past, room))

# LEMMA: gc_heap.bend, next
def next(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), h: Alive(y, q, max, r, g, new, old), +w: Nt.Wd) -> Alive(y, q, max, Hp.Regs.keep(r, w), g, new, old):
  match q r h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{f, Tuple{p, Tuple{Tuple{b, c}, x}}}:
      (f, (p, ((b, c), x)))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{f, Tuple{p, Tuple{Tuple{b, c}, x}}}:
      (f, (p, ((b, c), x)))

# A cell at hp
# ------------

# gc_cells.bend, add.where
def add.where.of(+y: Rt.Layout, +top: Nat, +r: Sp.Regs, +m: Words(), +new: Spots(), +old: Spots(), h: Case(y, top, r, new, old), +t: Nt.Cell, +xs: Sp.Tree, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  +ls: Sp.Holds.list(xs, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Sp.Regs.hp(r))) ->
  Kp.Where(t, xs, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Sp.Regs.hp(r)):
  match h:
    case Inl{Tuple{_, +x}}:
      Ce.add.where(y, r, m, new, old, x, t, xs, some, Hp.Regs.is_small(y, r), {==}, ls)
    case Inr{+x}:
      +p = {Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)} : Sp.Spot}
      +e = loose.small(y, top, r, new, old, x)
      %Equal.sym(Bool, Hp.Regs.is_small(y, r), True{}, e) : Kp.Where(t, xs, m, Hp.New.add(_, p, new), Hp.Old.add(_, p, old), Sp.Regs.hp(r))
      Inl{(Inl{({==}, {==})}, (%e : Sp.Holds.list(xs, m, Hp.New.add(_, p, new), Hp.Old.add(_, p, old), Sp.Regs.hp(r)); ls))}

# LEMMA: gc_heap.bend, up.holds
def up.holds(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +holds: Sp.Holds.list(xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), +u: Bool) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), u}):
  +a = Sp.Regs.hp(r)
  +p = {Sp.Spot{a, Sp.Tree.count(xs)} : Sp.Spot}
  +small = Hp.Regs.is_small(y, r)
  Kp.cell.out(t, d, xs, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), a, u, (size, (some,
    add.where.of(y, Top(g), r, m, new, old, case.of(y, Top(g), fine, r, new, old, fit(y, q, max, r, g, new, old, live)), t, xs, some,
      Hp.keep.list(xs, m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), Ce.keeps.add(small, p, m, new, old), a, {==}, holds)))))

# a word below the end is in the memory
def has.end(+pages: Nat, +a: Nat, h: Sp.Le(1n+a, Nat.mul(pages, Nt.Page.words()))) -> {Nt.Mem.has(a, pages) == True{} : Bool}:
  K.le.lt(a, Nat.mul(pages, Nt.Page.words()), h)

# LEMMA: gc_heap.bend, store
def store(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Top(g)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}) ->
  {Nt.State.store(Hp.State.of(m, r, g), a, w) == Some{Hp.State.of(Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Bool.and(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at()))), True{},
    K.and.i(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at())), has.end(Hp.Eng.pages(g), a, K.lt.le(a, Top(g), le)),
      (%Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, no) : {Bool.not(_) == True{} : Bool}; {==} : {Bool.not(Nat.is_eq(a, Nt.Flat.at())) == True{} : Bool}))) :
    {Nt.State.store.if(_, a, w, m, Sp.Regs.words(r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{Hp.State.of(Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  {==}

# New cells
# ---------

# gc_new.bend, cell.test
def cell.test(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) ->
  {Gn.Cell.test(r, g, t, ws) == True{} : Bool}:
  +n = Nv.Wds.length(ws)
  +f = fit(y, q, max, r, g, new, old, live)
  +a = Nat.is_lt(Nt.Flat.at(), Sp.Regs.hp(r))
  +b = Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
  K.and.i(Bool.and(a, b), Nt.Cell.fits(t, n, ws),
    K.and.i(a, b, K.le.lt(Nt.Flat.at(), Sp.Regs.hp(r), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low.of(y, Top(g), fine, r, new, old, f))),
      K.le.trans(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r), Top(g), room, K.le.trans(Hp.Regs.most(y, r), Sp.Regs.end(r), Top(g), L.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), end.of(y, Top(g), fine, r, new, old, f)), end.top(y, Top(g), r, new, old, f)))),
    Z.shape.fits(t, ws, Z.all.flagged(xs, m, new, old, ws, holds), shape))

# gc_new.bend, cell.holds
def cell.holds(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ws: Words(), +xs: Sp.Tree, +held: Sp.Holds.all(xs, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old, ws), sized: Z.Sized(t, Z.len(ws), Z.first(ws)), +cnt: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), True{}}):
  (+some, size) = sized
  +a = Sp.Regs.hp(r)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  %Equal.sym(Nat, Nv.Wds.length(ws), Sp.Tree.count(xs), cnt) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, Hp.New.add(small, Sp.Spot{a, _}, new), Hp.Old.add(small, Sp.Spot{a, _}, old), Nt.Wd.ptr{t, d, a, True{}})
  up.holds(y, fine, q, max, m2, r, g, new, old, live, t, d, xs, Gn.cell.list(m, new, old, ws, xs, a, cnt, held), Gn.cell.size(t, m, ws, Sp.Tree.count(xs), a, cnt, some, size),
    Gn.cell.some(Sp.Tree.count(xs), Nv.Wds.length(ws), cnt, some), True{})

# gc_new.bend, cell.keeps
def cell.keeps(+y: Rt.Layout, +top: Nat, +fine: Fine(y), +m: Words(), +r: Sp.Regs, +new: Spots(), +old: Spots(), +f: Fit(y, top, r, new, old), +ws: Words(),
  +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Keeps(m, new, old, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old):
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +ap = hp.apart(y, top, fine, r, new, old, f, a, n, K.le.refl(a), room)
  Hp.put(m, new, old, ws, a, low.of(y, top, fine, r, new, old, f), L.fst(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n), ap), L.snd(Hp.Spots.apart(new, a, n), Hp.Spots.apart(old, a, n), ap))

# gc_heap.bend, Cell.made
def Cell.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +small = Hp.Regs.is_small(y, r)
  +new2 = Hp.New.add(small, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(small, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Hp.State.of(m2, r2, g)} : Nt.Made},
    Sp.And(Alive(y, q, max, r2, g, new2, old2), Sp.And(Hp.Keeps(m, new, old, m2, new2, old2),
      Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

# LEMMA: gc_heap.bend, cell
def cell(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  +p = {Sp.Spot{a, n} : Sp.Spot}
  +k1 = cell.keeps(y, Top(g), fine, m, r, new, old, fit(y, q, max, r, g, new, old, live), ws, room)
  +sized = Z.shape.size(t, ws, shape)
  +some = L.fst(Sp.Le(1n, n), {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{Z.len(ws)}} : Maybe<&2, Nt.Wd>}, sized)
  (Gn.cell.run(m, r, g, t, ws, cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, holds, shape, room)),
    (up.cell(y, fine, q, max, r, g, new, old, live, n, some, Nat.add(n, a), K.le.refl(Nat.add(n, a)), room),
      (Hp.keeps.trans(m, new, old, m2, new, old, m2, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), k1, Ce.keeps.add(small, p, m2, new, old)),
        cell.holds(y, fine, q, max, m, r, g, new, old, live, t, Nt.Cell.is_data(t, ws), ws, xs, Hp.keep.all(xs, m, new, old, m2, new, old, k1, ws, holds), sized, Hp.holds.count(xs, m, new, old, ws, holds)))))

# Loads
# -----

# gc_new.bend, load.of
def load.in(+y: Rt.Layout, +fine: Fine(y), +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +f: Fit(y, Nat.mul(pages, Nt.Page.words()), r, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +some: Sp.Le(1n, Sp.Tree.count(xs)), wh: Kp.Where(t, xs, m, new, old, a), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Sigma<Nt.Wd, v => Gn.Loaded(m, pages, new, old, t, w, i, x, v)>:
  match wh:
    case Inl{(+has, kids)}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          Gn.load.run(m, pages, Nat.mul(pages, Nt.Page.words()), t, d, a, o, i, k, {==}, Gn.at.lt(xs, i, x, at), new.end(y, Nat.mul(pages, Nt.Page.words()), fine, r, new, old, f, a, k, has)) : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inl{Hp.load.at(xs, m, new, old, a, kids, i, x, at)}))
    case Inr{Inl{(+has, kids)}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          Gn.load.run(m, pages, Nat.mul(pages, Nt.Page.words()), t, d, a, o, i, k, {==}, Gn.at.lt(xs, i, x, at), old.end(y, Nat.mul(pages, Nt.Page.words()), fine, r, new, old, f, a, k, some, has)) : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inl{Hp.keep(x, m, Nil{}, Sp.Spots.gen(old, a), m, new, old, (Unit{}, (Kp.same.refl(Sp.Spots.gen(old, a), m), (Kp.more.nil(new), (Kp.gen.more(old, a), {==})))), v, Hp.load.at(xs, m, Nil{}, Sp.Spots.gen(old, a), a, kids, i, x, at))}))
    case Inr{Inr{(g, (+b, (+n, lv)))}}:
      +k = Sp.Tree.count(xs)
      +v = Nt.Mem.get(m, Nat.add(i, a))
      (v, ((%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>};
          Gn.load.run(m, pages, Nat.mul(pages, Nt.Page.words()), t, d, a, o, i, k, {==}, Gn.at.lt(xs, i, x, at),
            (%Equal.sym(Nat, k, 2n, n) : Sp.Le(Nat.add(_, a), Nat.mul(pages, Nt.Page.words())); %Equal.sym(Nat, a, Rt.Bottom.frame(), b) : Sp.Le(Nat.add(2n, _), Nat.mul(pages, Nt.Page.words()));
              K.le.trans(4n, Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words()), L.fst(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), end.of(y, Nat.mul(pages, Nt.Page.words()), fine, r, new, old, f)), end.top(y, Nat.mul(pages, Nt.Page.words()), r, new, old, f)) : Sp.Le(Nat.add(k, a), Nat.mul(pages, Nt.Page.words()))))
          : {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}),
        Inr{(g, Gn.leaves.at(xs, m, a, i, x, lv, at))}))

def load.of(+y: Rt.Layout, +fine: Fine(y), +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +f: Fit(y, Nat.mul(pages, Nt.Page.words()), r, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, old, a)))), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Sigma<Nt.Wd, v => Gn.Loaded(m, pages, new, old, t, w, i, x, v)>:
  (+a, (+o, (+e, (_, (+some, wh))))) = c
  load.in(y, fine, m, r, pages, new, old, f, t, d, xs, w, a, o, e, some, wh, i, x, at)

# LEMMA: gc_heap.bend, load
def load(+y: Rt.Layout, +fine: Fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, holds: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Sigma<Nt.Wd, v => Gn.Loaded(m, Hp.Eng.pages(g), new, old, t, w, i, x, v)>:
  load.of(y, fine, m, r, Hp.Eng.pages(g), new, old, fit(y, q, max, r, g, new, old, live), t, d, xs, w, Kp.cell.inv(t, d, xs, m, new, old, w, holds), i, x, at)

