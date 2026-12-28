# selection: the heap in the simulation
# =====================================
#
# The laws of the heap (gc_heap.bend) on a state as a whole (sim_spec.bend: Here).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/gc_new.bend as Hn
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs

def fst(-A: Data, -B: Data, p: Gc.And(A, B)) -> A:
  (a, _) = p
  a

def snd(-A: Data, -B: Data, p: Gc.And(A, B)) -> B:
  (_, b) = p
  b

# what a law gives, to be used more than once
def ex.of(-A: Data, -B: @-x: A -> Data, h: Sigma<A, x => B(x)>) -> Hp.Ex(A, B):
  (x, b) = h
  (x, b)

# Live with and without its parts. The pair is made anew, so that Bend compares its halves
# as they are written: they hold large numbers
def live.out(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Hp.Live(y, q, max, r, g, new, old):
  ((a, b), _) = live
  (a, b)

def live.flats(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Ah.Flats(m, max):
  (_, (+ds, f)) = live
  (ds, f)

# the flat arrays of a heap, with the limit that its engine has
def flats.top(x: Ss.Fix, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Ss.Here.live(x, Ss.Here{m, r, g, new, old})) -> Ah.Flats(m, Hp.Eng.max(g)):
  match x live:
    case Ss.Fix{_, _, max, _, _} Tuple{Tuple{_, Tuple{_, e}}, flats}:
      %Equal.sym(Nat, Hp.Eng.max(g), max, e) : Ah.Flats(m, _)
      flats

def max.in(-m: List<&2, Nt.Wd>, -max: Nat, -g: Hp.Eng, +e: {Hp.Eng.max(g) == max : Nat}, f: Ah.Flats(m, Hp.Eng.max(g))) -> Ah.Flats(m, max):
  %e : Ah.Flats(m, _)
  f

# the heap in the memory n
def flats.in(x: Ss.Fix, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, +live: Ss.Here.live(x, Ss.Here{m, r, g, new, old}), f: Ah.Flats(n, Hp.Eng.max(g))) -> Ss.Here.live(x, Ss.Here{n, r, g, new, old}):
  match x live:
    case Ss.Fix{y, q, max, _, _} Tuple{+hl, _}:
      (hl, max.in(n, max, g, L.snd(Gc.Lim.fits(y, q, Hp.State.of(Nil{}, r, g), r), {Hp.Eng.max(g) == max : Nat}, L.snd(Gc.Heap(y, Hp.State.of(Nil{}, r, g), r, new, old), Gc.And(Gc.Lim.fits(y, q, Hp.State.of(Nil{}, r, g), r), {Hp.Eng.max(g) == max : Nat}), hl)), f))

def live.in(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: Hp.Live(y, q, max, r, g, new, old), flats: Ah.Flats(m, max)) -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}):
  (a, b) = live
  (+ds, f) = flats
  ((a, b), (ds, f))

# Words that stay
# ---------------

def keep(-a: Nat, h: Ss.Here, k: Ss.Here, after: Ss.Here.after(a, h, k), +z: Gc.Tree, +w: Nt.Wd, +holds: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(k, z, w):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (+keeps, _) = after
      Ah.keep(z, m, new, old, n, new2, old2, keeps, w, holds)

def keep.all(-a: Nat, h: Ss.Here, k: Ss.Here, after: Ss.Here.after(a, h, k), +zs: Gc.Tree, +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, zs, ws)) -> Ss.Here.all(k, zs, ws):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (+keeps, _) = after
      Ah.keep.all(zs, m, new, old, n, new2, old2, keeps, ws, holds)

def regs.same(r: Gc.Regs) -> {r == Hp.Regs.at(r, Gc.Regs.hp(r)) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def after.refl(h: Ss.Here) -> Ss.Here.after(0n, h, h):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (Ah.keeps.refl(m, new, old), (Ah.asked.refl(g), (Gc.Regs.hp(r), (regs.same(r), K.le.refl(Gc.Regs.hp(r))))))

# Room
# ----

def room.at(r: Gc.Regs, +s: Gc.Regs, +a: Nat, +b: Nat, +c: Nat, e: {s == Hp.Regs.at(r, c) : Gc.Regs}, l: Gc.Le(c, Nat.add(a, Gc.Regs.hp(r))), h: Gc.Regs.room(r, Nat.add(a, b))) -> Gc.Regs.room(s, b):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      %Equal.sym(Gc.Regs, s, Gc.Regs{c, lim, from, to, top, full, end, next}, e) : Gc.Regs.room(_, b)
      K.le.trans(Nat.add(b, c), Nat.add(b, Nat.add(a, hp)), lim, K.le.mono(b, c, Nat.add(a, hp), l),
        (%K.add.assoc(b, a, hp) : Gc.Le(_, lim); %K.add.comm(a, b) : Gc.Le(Nat.add(_, hp), lim); h))

# what is left of the room after a words of new cells
def sum.le(+a: Nat, +c: Nat, +b: Nat) -> Gc.Le(Nat.add(a, b), Nat.add(Nat.add(a, c), b)):
  L.lin([a, c, b], L.P{L.V{0n}, L.V{2n}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, Nil{}, Unit{}, {==})

def room.sum(r: Gc.Regs, +a: Nat, +c: Nat, room: Gc.Regs.room(r, Nat.add(a, c))) -> Gc.Regs.room(r, a):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      K.le.trans(Nat.add(a, hp), Nat.add(Nat.add(a, c), hp), lim, sum.le(a, c, hp), room)

def room.after(+a: Nat, h: Ss.Here, k: Ss.Here, after: Ss.Here.after(a, h, k), +b: Nat, room: Ss.Here.room(h, Nat.add(a, b))) -> Ss.Here.room(k, b):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (_, (_, (+c, (e, l)))) = after
      room.at(r, s, a, b, c, e, l, room)

def room.less(h: Ss.Here, +a: Nat, +c: Nat, room: Ss.Here.room(h, Nat.add(a, c))) -> Ss.Here.room(h, a):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      room.sum(r, a, c, room)

# the two parts of Here.tight
def tight.live(-x: Ss.Fix, -h: Ss.Here, t: Ss.Here.tight(x, h)) -> Ss.Here.live(x, h):
  (live, _) = t
  live

def tight.room(-x: Ss.Fix, -h: Ss.Here, t: Ss.Here.tight(x, h)) -> Ss.Here.room(h, 0n):
  (_, room) = t
  room

# a cell has words
def shape.some(t: Nt.Cell, ws: List<&2, Nt.Wd>, +shape: Hp.Cell.shape(t, ws)) -> Ss.T(Nat.is_lt(0n, List.length(&2, Nt.Wd, ws))):
  match t ws:
    case +t0 Con{_, _}:
      {==}
    case Nt.Cell.ctor{_, _} Nil{}:
      (_, (low, _)) = shape
      low
    case Nt.Cell.pair{_} Nil{}:
      K.zero.succ(Ss.T(False{}), 1n, shape)
    case Nt.Cell.con{} Nil{}:
      K.zero.succ(Ss.T(False{}), 1n, shape)
    case Nt.Cell.fun{} Nil{}:
      Empty.absurd(Ss.T(False{}), shape)
    case Nt.Cell.exp{} Nil{}:
      Empty.absurd(Ss.T(False{}), shape)
    case Nt.Cell.frame{} Nil{}:
      Empty.absurd(Ss.T(False{}), shape)

# Loads
# -----

# a tree that one word holds, and that a code can use
def Is.value(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.leaf{w}:
      Gc.Wd.is_plain(w)
    case Gc.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

def leaf.holds(+z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +v: Nt.Wd, value: Ss.T(Is.value(z)), +e: {z == Gc.Tree.leaf{v} : Gc.Tree}) -> Ah.Holds(z, m, new, old, v):
  +plain = {(%e : Ss.T(Is.value(_)); value) : Ss.T(Gc.Wd.is_plain(v))}
  %Equal.sym(Gc.Tree, z, Gc.Tree.leaf{v}, e) : Ah.Holds(_, m, new, old, v)
  Inl{({==}, plain)}

def load.holds(+z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +v: Nt.Wd, -t: Nt.Cell, +value: Ss.T(Is.value(z)),
  a: Gc.Alt(Ah.Holds(z, m, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Gc.Tree.leaf{v} : Gc.Tree}))) -> Ah.Holds(z, m, new, old, v):
  match a:
    case Inl{h}:
      h
    case Inr{(_, e)}:
      leaf.holds(z, m, new, old, v, value, e)

def load.of(+z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, -t: Nt.Cell, -l: Maybe<&2, Nt.Wd>, value: Ss.T(Is.value(z)),
  h: Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Gc.Alt(Ah.Holds(z, m, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Gc.Tree.leaf{v} : Gc.Tree}))))) ->
  Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(z, m, new, old, v))):
  (+v, (e, a)) = h
  (v, (e, load.holds(z, m, new, old, v, t, value, a)))

# w is a cell of the kind t with the trees zs, and no flat array
def Here.cell(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.Cell(t, d, zs, m, new, old, w)

def solid(h: Ss.Here, +t: Nt.Cell, +no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Here.cell(h, t, d, zs, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.solid(t, d, zs, m, new, old, w, no, holds)

# the word i of the cell w
def load.cell(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Here.cell(h, t, d, zs, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, Gc.Regs.words(r), Hp.Eng.pages(g)), Some{w}, has) :
        Hp.Ex(Nt.Wd, v => Gc.And({Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(z, m, new, old, v)))
      load.of(z, m, new, old, t, Nt.Mem.load(m, Hp.Eng.pages(g), w, i), value,
        Ah.load(y, layout, q, max, m, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live), t, d, zs, w, holds, i, z, at))

# the word i of the cell that w holds
def load(x: Ss.Fix, fine: Ss.Fix.fine(x), +h: Ss.Here, live: Ss.Here.live(x, h), +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  load.cell(x, fine, h, live, t, d, zs, w, solid(h, t, no, d, zs, w, holds), i, z, at, value, e, ls, has)

# New cells
# ---------

# the new cell of the kind t, whose words hold the trees zs
def Made.here(+x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, Ss.Here.state(k)} : Nt.Made},
    Gc.And(Ss.Here.live(x, k), Gc.And(Ss.Here.after(List.length(&2, Nt.Wd, ws), h, k), Ss.Here.holds(k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w))))))

def le.up(b: Nat, +c: Nat) -> Gc.Le(c, Nat.add(b, c)):
  match b:
    case 0n:
      K.le.refl(c)
    case 1n+(+p):
      K.le.succ(c, Nat.add(p, c), le.up(p, c))

def cell.most(+y: Rt.Layout, r: Gc.Regs, +n: Nat, h: Gc.Regs.room(r, n)) -> Gc.Le(Nat.add(n, Gc.Regs.hp(r)), Hp.Regs.most(y, r)):
  match r:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _}:
      K.le.trans(Nat.add(n, hp), lim, Nat.add(Rt.Layout.spare(y), lim), h, le.up(Rt.Layout.spare(y), lim))

# the heap after a new cell of n words
def Here.made(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>) -> Ss.Here:
  +a = Gc.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  +small = Hp.Regs.is_small(y, r)
  Ss.Here{Nt.Mem.put(ws, m, a), Hp.Regs.at(r, Nat.add(n, a)), g, Hp.New.add(small, Gc.Spot{a, n}, new), Hp.Old.add(small, Gc.Spot{a, n}, old)}

def made.state(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +ws: List<&2, Nt.Wd>,
  e: {Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, Hp.State.of(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(List.length(&2, Nt.Wd, ws), Gc.Regs.hp(r))), g)} : Nt.Made}) ->
  {Nt.State.cell(Ss.Here.state(Ss.Here{m, r, g, new, old}), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, Ss.Here.state(Here.made(y, m, r, g, new, old, ws))} : Nt.Made}:
  e

def made.after(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>,
  keeps: Ah.Keeps(m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old))) ->
  Ss.Here.after(List.length(&2, Nt.Wd, ws), Ss.Here{m, r, g, new, old}, Here.made(y, m, r, g, new, old, ws)):
  +b = Nat.add(List.length(&2, Nt.Wd, ws), Gc.Regs.hp(r))
  (keeps, (Ah.asked.refl(g), (b, ({==}, K.le.refl(b)))))

def made.holds(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>, +z: Gc.Tree, +w: Nt.Wd,
  h: Ah.Holds(z, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), w)) -> Ss.Here.holds(Here.made(y, m, r, g, new, old, ws), z, w):
  h

def made.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>,
  live: Hp.Live(y, q, max, Hp.Regs.at(r, Nat.add(List.length(&2, Nt.Wd, ws), Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old)), flats: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max)) -> Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Here.made(y, m, r, g, new, old, ws)):
  (a, b) = live
  (+ds, f) = flats
  ((a, b), (ds, f))

def cell.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, flats: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max), made: Ah.Cell.made(y, q, max, m, r, g, new, old, t, ws, zs)) -> Made.here(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, t, ws, zs):
  (e, (live, (keeps, holds))) = made
  +d = Nt.Cell.is_data(t, ws)
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, (Here.made(y, m, r, g, new, old, ws),
    (made.state(y, m, r, g, new, old, t, ws, e), (made.live(y, q, max, st, ps, m, r, g, new, old, ws, live, flats), (made.after(y, m, r, g, new, old, ws, keeps),
      made.holds(y, m, r, g, new, old, ws, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, holds))))))

# an instruction makes a cell
def cell(x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws),
  +room: Ss.Here.room(h, List.length(&2, Nt.Wd, ws))) -> Made.here(x, h, t, ws, zs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      cell.of(y, q, max, st, ps, m, r, g, new, old, t, ws, zs, Ah.flats.put(ws, m, Gc.Regs.hp(r), max, Ah.low.hp(y, layout, q, max, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live)), live.flats(y, q, max, st, ps, m, r, g, new, old, live)), Ah.cell(y, layout, q, max, m, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, holds, shape, cell.most(y, r, List.length(&2, Nt.Wd, ws), room)))

# a word that holds a cell is a pointer
def pointer.cell(h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Here.cell(h, t, d, zs, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.pointer(t, d, zs, m, new, old, w, holds)

def pointer(+h: Ss.Here, +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  pointer.cell(h, t, d, zs, w, solid(h, t, no, d, zs, w, holds))
