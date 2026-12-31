# the heap of a program, and the heap of a lane
# =============================================
#
# A block needs of its heap that it can make cells, read cells and write to a cell that it makes. A program has this for its own cells (gc_heap.bend, arr_hold.bend), and a lane for its own and for the cells
# that others showed (lane_own.bend). Own says which of the two it is, and stays the same while a block runs. With Own.all each name here is the one of these files.
#
# For a lane, r0 and m0 are the registers and the memory at the start: only hp moves, and the words of the cells ks stay as they are.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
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
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./arr_spec.bend as A
import ./arr_hold.bend as Ah
import ./arr_state.bend as As
import ./gc_mem.bend as Mm
import ./gc_sim.bend as Sm
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh
import ./lane_own.bend as Lo
import ./lane_marked.bend as Mk
import ./lane_marked_own.bend as Mw
import ./gc_alive.bend as Al
import ./gc_locals.bend as Ll
import ../../Select/impl.bend as Sl

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

type Own is Data:
  Own.all{}
  # its places; the cells that it sees and never writes; where the shown cells of the side of the old space begin; its registers and the memory at the start; its registers behind the first eight; ts: other places where it never writes; pg: how many pages there are; wb: the word of each frame with dp others below it, in all that the memory holds
  Own.lane{q: R.Places, ks: Spots(), ens: Nat, r0: Sp.Regs, m0: Words(), us: Words(), ts: Spots(), pg: Nat, dp: Nat, wb: Nt.Wd}

# the words of the memory
def Top(+g: Hp.Eng) -> Nat:
  Nat.mul(Hp.Eng.pages(g), Nt.Page.words())

# The state in Native
# -------------------

def us(o: Own) -> Words():
  match o:
    case Own.all{}:
      Nil{}
    case Own.lane{_, _, _, _, _, us, _, _, _, _}:
      us

def regs(+o: Own, r: Sp.Regs) -> Words():
  List.append(&2, Nt.Wd, Sp.Regs.words(r), us(o))

# as Hp.State.of, with the registers of a lane behind the others
def state(+o: Own, m: Words(), r: Sp.Regs, +g: Hp.Eng) -> Nt.State:
  Nt.State{m, regs(o, r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)}

# LEMMA: gc_heap.bend, set.hp
def set.hp(+o: Own, +m: Words(), r: Sp.Regs, +g: Hp.Eng, +a: Nat) -> {Nt.State.set(state(o, m, r, g), Nt.Reg.hp(), Nt.Wd.adr{a}) == state(o, m, Hp.Regs.at(r, a), g) : Nt.State}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA: gc_enter.bend, locs.run
def locs.run(+o: Own, vs: Words(), +i: Nat, +es: List<&2, Nt.Exp>, +vs2: Words(), +ls: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, h: Ll.Gets(ls, i, vs), +e: {Nt.State.exps(state(o, m, r, g), es, ls) == Some{vs2} : Maybe<&2, Words()>}) ->
  {Nt.State.exps(state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(vs), i, es), ls) == Some{Ll.app(vs, vs2)} : Maybe<&2, Words()>}:
  match vs h:
    case Nil{} _:
      e
    case Con{+w, +rest} Tuple{a, t}:
      Ll.cons.to(Nt.Wds.get(ls, i), Nt.State.exps(state(o, m, r, g), Sl.Exp.locs(Nv.Wds.length(rest), 1n+i, es), ls), w, Ll.app(rest, vs2), a, locs.run(o, rest, 1n+i, es, vs2, ls, m, r, g, t, e))

# What a word holds
# -----------------

def Sees(o: Own, +z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), w: Nt.Wd) -> Data:
  match o:
    case Own.all{}:
      Sp.Holds(z, m, new, old, w)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb}:
      Mw.Sees(z, m, new, old, ks, dp, wb, w)

def Sees.all(o: Own, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), ws: Words()) -> Data:
  match o:
    case Own.all{}:
      Sp.Holds.all(zs, m, new, old, ws)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb}:
      Mw.Sees.all(zs, m, new, old, ks, dp, wb, ws)

def Holds(+o: Own, z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(o, z, m, new, old, w), y => Sees(o, y, m, new, old, w), m, z)

def Holds.each(+o: Own, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), ws: Words()) -> Data:
  Ah.Stand.of(Sees.all(o, zs, m, new, old, ws), y => Sees.all(o, y, m, new, old, ws), m, zs)

def Cell(+o: Own, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(o, Sp.Tree.cell{t, d, xs}, m, new, old, w), ys => Sees(o, Sp.Tree.cell{t, d, ys}, m, new, old, w), m, xs)

def Holds.list(+o: Own, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), a: Nat) -> Data:
  match zs a:
    case Sp.Tree.nil{} _:
      Unit
    case Sp.Tree.con{x, rest} +a0:
      Sp.And(Holds(o, x, m, new, old, Nt.Mem.get(m, a0)), Holds.list(o, rest, m, new, old, 1n+a0))
    case _ _:
      Empty

def Holds.all(+o: Own, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), ws: Words()) -> Data:
  match zs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(Holds(o, x, m, new, old, w), Holds.all(o, rest, m, new, old, more))
    case _ _:
      Empty

# What stays
# ----------

def Keeps(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots()) -> Data:
  match o:
    case Own.all{}:
      Ah.Keeps(m, new, old, n, new2, old2)
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb}:
      Sp.And(Lo.Keeps(m, new, old, ks, n, new2, old2), Sh.Stays(ts, m, n))

def keeps.refl(o: Own, +m: Words(), +new: Spots(), +old: Spots()) -> Keeps(o, m, new, old, m, new, old):
  match o:
    case Own.all{}:
      Ah.keeps.refl(m, new, old)
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb}:
      ((Hp.keeps.refl(m, new, old), ((Kp.same.refl(ks, m), {==}), Ah.grows.refl(m))), (Kp.same.refl(ts, m), {==}))

def lane.trans(+ks: Spots(), +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +p: Words(), +new3: Spots(), +old3: Spots(),
  a: Lo.Keeps(m, new, old, ks, n, new2, old2), b: Lo.Keeps(n, new2, old2, ks, p, new3, old3)) -> Lo.Keeps(m, new, old, ks, p, new3, old3):
  (+k, (s, g)) = a
  (+l, (t, h)) = b
  (Hp.keeps.trans(m, new, old, n, new2, old2, p, new3, old3, k, l), (Lm.stays.trans(ks, m, n, p, s, t), Ah.grows.trans(m, n, p, g, h)))

def keeps.trans(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +p: Words(), +new3: Spots(), +old3: Spots(),
  a: Keeps(o, m, new, old, n, new2, old2), b: Keeps(o, n, new2, old2, p, new3, old3)) -> Keeps(o, m, new, old, p, new3, old3):
  match o a b:
    case Own.all{} a0 b0:
      Ah.keeps.trans(m, new, old, n, new2, old2, p, new3, old3, a0, b0)
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb} Tuple{a0, a1} Tuple{b0, b1}:
      (lane.trans(ks, m, new, old, n, new2, old2, p, new3, old3, a0, b0), Lm.stays.trans(ts, m, n, p, a1, b1))

# only the lists of cells grow
def keeps.more(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), k: Hp.Keeps(m, new, old, m, new2, old2)) -> Keeps(o, m, new, old, m, new2, old2):
  match o:
    case Own.all{}:
      (k, Ah.grows.refl(m))
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb}:
      ((k, ((Kp.same.refl(ks, m), {==}), Ah.grows.refl(m))), (Kp.same.refl(ts, m), {==}))

def keep(o: Own, +z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), k: Keeps(o, m, new, old, n, new2, old2), +w: Nt.Wd, h: Holds(o, z, m, new, old, w)) -> Holds(o, z, n, new2, old2, w):
  match o k h:
    case Own.all{} k0 h0:
      Ah.keep(z, m, new, old, n, new2, old2, k0, w, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} Tuple{k0, _} h0:
      Mw.keep(z, m, new, old, ks, dp, wb, n, new2, old2, k0, w, h0)

def keep.all(+o: Own, zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +k: Keeps(o, m, new, old, n, new2, old2), ws: Words(), h: Holds.all(o, zs, m, new, old, ws)) -> Holds.all(o, zs, n, new2, old2, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (keep(o, x, m, new, old, n, new2, old2, k, w, a), keep.all(o, rest, m, new, old, n, new2, old2, k, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.all(o, Sp.Tree.nil{}, n, new2, old2, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.all(o, Sp.Tree.con{x, rest}, n, new2, old2, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Holds.all(o, Sp.Tree.leaf{v}, n, new2, old2, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.all(o, Sp.Tree.cell{t, d, xs}, n, new2, old2, ws0), e)

# a new cell is no frame that is known by its word
def Fresh.at(o: Own, +xs: Sp.Tree) -> Data:
  match o:
    case Own.all{}:
      Unit
    case Own.lane{_, _, _, _, _, _, _, _, +dp, _}:
      {Nat.is_eq(dp, Mk.Depth(xs)) == False{} : Bool}

def Fresh(+o: Own, t: Nt.Cell, +xs: Sp.Tree) -> Data:
  match t:
    case Nt.Cell.frame{}:
      Fresh.at(o, xs)
    case _:
      Unit

def fresh.lane(t: Nt.Cell, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +xs: Sp.Tree, h: Fresh(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, t, xs)) -> Mw.Fresh(t, xs, dp):
  match t:
    case Nt.Cell.frame{}:
      h
    case Nt.Cell.pair{_}:
      Unit{}
    case Nt.Cell.con{}:
      Unit{}
    case Nt.Cell.fun{}:
      Unit{}
    case Nt.Cell.exp{}:
      Unit{}
    case Nt.Cell.ctor{_, _}:
      Unit{}

# LEMMAS: arr_hold.bend, words.hold, holds.words and keep.list
def words.hold(+o: Own, xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), a: Nat, h: Holds.list(o, xs, m, new, old, a)) -> Holds.all(o, xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a)):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} +a0 Tuple{p, q}:
      (p, words.hold(o, rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{+v} +a0 e:
      Empty.absurd(Holds.all(o, Sp.Tree.leaf{v}, m, new, old, Nil{}), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.all(o, Sp.Tree.cell{t, d, xs}, m, new, old, Nil{}), e)

def holds.words(+o: Own, xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), a: Nat, h: Holds.all(o, xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Holds.list(o, xs, m, new, old, a):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} +a0 Tuple{p, q}:
      (p, holds.words(o, rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{+v} +a0 e:
      Empty.absurd(Holds.list(o, Sp.Tree.leaf{v}, m, new, old, a0), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.list(o, Sp.Tree.cell{t, d, xs}, m, new, old, a0), e)

def keep.list(+o: Own, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +k: Keeps(o, m, new, old, n, new2, old2), +a: Nat,
  same: {Hp.Mem.words(Sp.Tree.count(xs), n, a) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : Words()}, h: Holds.list(o, xs, m, new, old, a)) -> Holds.list(o, xs, n, new2, old2, a):
  +c = Sp.Tree.count(xs)
  holds.words(o, xs, n, new2, old2, a, (%Equal.sym(Words(), Hp.Mem.words(c, n, a), Hp.Mem.words(c, m, a), same) : Holds.all(o, xs, n, new2, old2, _);
    keep.all(o, xs, m, new, old, n, new2, old2, k, Hp.Mem.words(c, m, a), words.hold(o, xs, m, new, old, a, h))))

# What a word is
# --------------

def leaf(o: Own, +v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Holds(o, Sp.Tree.leaf{v}, m, new, old, w)) -> Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w):
  match o h:
    case Own.all{} h0:
      Ah.leaf(v, m, new, old, w, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} h0:
      Mw.leaf.word(v, m, new, old, ks, dp, wb, w, h0)

def open(o: Own, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Holds(o, Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(o, t, d, xs, m, new, old, w)):
  match o h:
    case Own.all{} h0:
      Ah.open(t, d, xs, m, new, old, w, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} h0:
      Mw.open(t, d, xs, m, new, old, ks, dp, wb, w, h0)

def solid(o: Own, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +so: {Ah.Cell.is_solid(t) == True{} : Bool}, h: Holds(o, Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Cell(o, t, d, xs, m, new, old, w):
  match o h:
    case Own.all{} h0:
      Ah.solid(t, d, xs, m, new, old, w, so, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} h0:
      Mw.solid(t, d, xs, m, new, old, ks, dp, wb, w, so, h0)

def pointer(o: Own, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Cell(o, t, d, xs, m, new, old, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match o h:
    case Own.all{} h0:
      Ah.pointer(t, d, xs, m, new, old, w, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} h0:
      Mw.pointer(t, d, xs, m, new, old, ks, dp, wb, w, h0)

def ptr.of(o: Own, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, p: Sees(o, Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match o p:
    case Own.all{} +p0:
      Ah.ptr.of(t, d, xs, m, new, old, w, p0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} p0:
      Mw.ptr.of(t, d, xs, m, new, old, ks, dp, wb, w, p0)

# a leaf, for each heap the same
def sees.leaf(o: Own, +v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Sees(o, Sp.Tree.leaf{v}, m, new, old, w)) -> Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w):
  match o h:
    case Own.all{} h0:
      h0
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{h0, _}:
      h0

def leaf.sees(o: Own, +v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w)) -> Sees(o, Sp.Tree.leaf{v}, m, new, old, w):
  match o:
    case Own.all{}:
      h
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb}:
      (h, Unit{})

# the words of a list, in the terms of each of the two
def all.all(zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Holds.all(Own.all{}, zs, m, new, old, ws)) -> Ah.Holds.all(zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, all.all(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Ah.Holds.all(Sp.Tree.nil{}, m, new, old, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Ah.Holds.all(Sp.Tree.con{x, rest}, m, new, old, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Ah.Holds.all(Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Ah.Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, ws0), e)

def all.back(zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Ah.Holds.all(zs, m, new, old, ws)) -> Holds.all(Own.all{}, zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, all.back(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.all(Own.all{}, Sp.Tree.nil{}, m, new, old, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.all(Own.all{}, Sp.Tree.con{x, rest}, m, new, old, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Holds.all(Own.all{}, Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.all(Own.all{}, Sp.Tree.cell{t, d, xs}, m, new, old, ws0), e)

def all.lane(zs: Sp.Tree, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, zs, m, new, old, ws)) -> Lo.Holds.all(zs, m, new, old, ks, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (Mw.plain(x, m, new, old, ks, dp, wb, w, a), all.lane(rest, q, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Lo.Holds.all(Sp.Tree.nil{}, m, new, old, ks, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Lo.Holds.all(Sp.Tree.con{x, rest}, m, new, old, ks, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Lo.Holds.all(Sp.Tree.leaf{v}, m, new, old, ks, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Lo.Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, ks, ws0), e)

def all.mark(zs: Sp.Tree, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, zs, m, new, old, ws)) -> Mw.Holds.all(zs, m, new, old, ks, dp, wb, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, all.mark(rest, q, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Mw.Holds.all(Sp.Tree.nil{}, m, new, old, ks, dp, wb, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Mw.Holds.all(Sp.Tree.con{x, rest}, m, new, old, ks, dp, wb, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Mw.Holds.all(Sp.Tree.leaf{v}, m, new, old, ks, dp, wb, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Mw.Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, ws0), e)

def lane.back(zs: Sp.Tree, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), ws: Words(), h: Mw.Holds.all(zs, m, new, old, ks, dp, wb, ws)) -> Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (a, lane.back(rest, q, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.nil{}, m, new, old, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.con{x, rest}, m, new, old, Nil{}), e)
    case Sp.Tree.leaf{+v} +ws0 e:
      Empty.absurd(Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.all(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.cell{t, d, xs}, m, new, old, ws0), e)

def all.each(o: Own, +zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ws: Words(), h: Holds.all(o, zs, m, new, old, ws)) -> Holds.each(o, zs, m, new, old, ws):
  match o h:
    case Own.all{} h0:
      Ah.all.each(zs, m, new, old, ws, all.all(zs, m, new, old, ws, h0))
    case Own.lane{+q, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} h0:
      Mw.all.each(zs, m, new, old, ks, dp, wb, ws, all.mark(zs, q, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, ws, h0))

def arr.lane(z: Sp.Tree, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) -> Holds(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, z, m, new, old, Nt.Wd.arr{a, s, k, u}):
  match z:
    case Sp.Tree.cell{+t, +d, +xs}:
      Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, u}}, (h, (({==}, Ah.arr.fits(m, ds, a, s, k, Sp.Tree.cell{t, d, xs}, dir, h)), Unit{})))))}
    case Sp.Tree.leaf{+w}:
      K.ff(Holds(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.leaf{w}, m, new, old, Nt.Wd.arr{a, s, k, u}), Ah.arr.cell(ds, a, s, k, Sp.Tree.leaf{w}, h))
    case Sp.Tree.nil{}:
      K.ff(Holds(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.nil{}, m, new, old, Nt.Wd.arr{a, s, k, u}), Ah.arr.cell(ds, a, s, k, Sp.Tree.nil{}, h))
    case Sp.Tree.con{+x, +y}:
      K.ff(Holds(Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb}, Sp.Tree.con{x, y}, m, new, old, Nt.Wd.arr{a, s, k, u}), Ah.arr.cell(ds, a, s, k, Sp.Tree.con{x, y}, h))

def arr.in(o: Own, +z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) -> Holds(o, z, m, new, old, Nt.Wd.arr{a, s, k, u}):
  match o:
    case Own.all{}:
      Ah.arr.in(z, m, new, old, ds, a, s, k, u, dir, h)
    case Own.lane{+q, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb}:
      arr.lane(z, q, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, ds, a, s, k, u, dir, h)

# The heap
# --------

# what a lane says at the start, and that stays so
# the pages that there are, and those that the program may have, are no more than the numbers of the machine allow. A lane may see more pages than it may have
def Reach(+g: Hp.Eng) -> Data:
  Sp.And(Sp.Le(Hp.Eng.pages(g), U32.to_nat(Sp.Pages.most())), Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())))

def reach.of(g: Hp.Eng, e: En.Engine(g)) -> Reach(g):
  match g e:
    case Hp.Eng{+p, +m, _} Tuple{a, +b}:
      (K.le.trans(p, m, U32.to_nat(Sp.Pages.most()), a, b), b)

def Fixed(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +max: Nat, +r: Sp.Regs, +g: Hp.Eng) -> Data:
  Sp.And(Sp.And(Lh.Apart(y, q, ks, ens), Sp.And(Sp.Le(Sp.Regs.end(r), ens), Sp.Le(Sp.Regs.end(r), Top(g)))),
    Sp.And(Sp.And(Lh.Under(ks, Top(g)), Sh.High(ks)), Sp.And(Reach(g), Sp.And({r == Hp.Regs.at(r0, Sp.Regs.hp(r)) : Sp.Regs}, {Hp.Eng.max(g) == max : Nat}))))

# the places ts, the end of all places and the pages, which stay too
def Kept(+y: Rt.Layout, +q: R.Places, +ts: Spots(), +ens: Nat, +pg: Nat, +g: Hp.Eng) -> Data:
  Sp.And(Sp.And(Lh.Apart(y, q, ts, ens), Sh.High(ts)), {Hp.Eng.pages(g) == pg : Nat})

def Live(o: Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots()) -> Data:
  match o:
    case Own.all{}:
      Hp.Live(y, q, max, r, g, new, old)
    case Own.lane{+p, +ks, +ens, +r0, _, _, +ts, +pg, +dp, +wb}:
      Sp.And(Lc.Fits(y, p, r, new, old), Sp.And(Fixed(y, p, ks, ens, r0, max, r, g), Kept(y, p, ts, ens, pg, g)))

# where a new cell goes
def small(o: Own, +y: Rt.Layout, +r: Sp.Regs) -> Bool:
  match o:
    case Own.all{}:
      Hp.Regs.is_small(y, r)
    case Own.lane{+q, _, _, _, _, _, _, _, +dp, +wb}:
      Lh.Small(q, r)

def Flats(o: Own, +m: Words(), +max: Nat) -> Data:
  match o:
    case Own.all{}:
      Ah.Flats(m, max)
    case Own.lane{_, +ks, _, _, +m0, +us, +ts, +pg, +dp, +wb}:
      Sp.And(Ah.Flats(m, max), Sp.And(Sh.Stays(ks, m0, m), Sh.Stays(ts, m0, m)))

def flats.arr(o: Own, +m: Words(), +max: Nat, h: Flats(o, m, max)) -> Ah.Flats(m, max):
  match o h:
    case Own.all{} h0:
      h0
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{f, _}:
      f

# the memory n after m
def flats.next(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +max: Nat, k: Keeps(o, m, new, old, n, new2, old2), h: Flats(o, m, max), f: Ah.Flats(n, max)) -> Flats(o, n, max):
  match o k h:
    case Own.all{} _ _:
      f
    case Own.lane{_, +ks, _, _, +m0, +us, +ts, +pg, +dp, +wb} Tuple{Tuple{_, Tuple{s, _}}, s2} Tuple{_, Tuple{t, t2}}:
      (f, (Lm.stays.trans(ks, m0, m, n, t, s), Lm.stays.trans(ts, m0, m, n, t2, s2)))

# Bounds
# ------

def ended.top(-r: Sp.Regs, +g: Hp.Eng, +b: Nat, e: {Sp.Regs.end(r) == Top(g) : Nat}, h: Sp.And(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(b, Sp.Regs.end(r)))) -> Sp.And(Sp.Le(4n, Top(g)), Sp.Le(b, Top(g))):
  %e : Sp.And(Sp.Le(4n, _), Sp.Le(b, _))
  h

def up.two(+hp: Nat, +b: Nat, +e: Nat, +top: Nat, +hm: Sp.Le(hp, b), +t: Sp.Le(e, top), h: Sp.And(Sp.Le(4n, hp), Sp.Le(b, e))) -> Sp.And(Sp.Le(4n, top), Sp.Le(b, top)):
  (x, +z) = h
  +u = {K.le.trans(b, e, top, z, t) : Sp.Le(b, top)}
  (K.le.trans(4n, hp, top, x, K.le.trans(hp, b, top, hm, u)), u)

def free.two(-y: Rt.Layout, -r: Sp.Regs, -new: Spots(), -old: Spots(), -ks: Spots(), -n: Nat,
  h: Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), n), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n)))))) -> Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r))):
  (a, (b, _)) = h
  (a, b)

def lane.top(+y: Rt.Layout, +q: R.Places, +r: Sp.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +tp: Nat, +et: Sp.Le(Sp.Regs.end(r), tp), +f: Lc.Fits(y, q, r, new, old), +hm: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r))) ->
  Sp.And(Sp.Le(4n, tp), Sp.Le(Hp.Regs.most(y, r), tp)):
  up.two(Sp.Regs.hp(r), Hp.Regs.most(y, r), Sp.Regs.end(r), tp, hm, et, free.two(y, r, new, old, ks, 0n, Lh.free(y, q, r, new, old, ks, ens, ap, le, f, 0n, hm)))

# hp is not past the end of the room
def lane.most(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, -new: Spots(), -old: Spots(), f: Lc.Fits(y, q, r, new, old)) -> Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)):
  match r f:
    case Sp.Regs{+hp, +lim, _, _, _, _, _, _} Inl{Tuple{e, Tuple{_, Tuple{m, _}}}}:
      %Equal.sym(Nat, lim, Lm.Lim(q), e) : Sp.Le(hp, Nat.add(Rt.Layout.spare(y), _))
      m
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{m, _}}}}}}}:
      m

# LEMMA: gc_cells.bend, end.of, with the end of the memory
def top.of(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> Sp.And(Sp.Le(4n, Top(g)), Sp.Le(Hp.Regs.most(y, r), Top(g))):
  match o live:
    case Own.all{} +lv:
      ended.top(r, g, Hp.Regs.most(y, r), Ce.ended(y, q, max, r, g, new, old, lv), Ce.end.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv)))
    case Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, +et}}, _}, _}}:
      lane.top(y, p, r, new, old, ks, ens, ap, le, Top(g), et, f, lane.most(y, p, r, new, old, f))

def low.of(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  match o live:
    case Own.all{} +lv:
      Ce.low.of(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv))
    case Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, _}}:
      Lo.hp.low(y, p, r, new, old, ks, ens, ap, le, f, 0n, lane.most(y, p, r, new, old, f))

def engine(o: Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), live: Live(o, y, q, max, r, g, new, old)) -> Reach(g):
  match o live:
    case Own.all{} lv:
      reach.of(g, Gr.live.engine(y, q, max, r, g, new, old, lv))
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{e, _}}}, _}}:
      e

def max.eq(o: Own, -y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Spots(), -old: Spots(), live: Live(o, y, q, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  match o live:
    case Own.all{} Tuple{_, Tuple{_, e}}:
      e
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}, _}}:
      e

def all.put(+m: Words(), +new: Spots(), +old: Spots(), +vs: Words(), +a: Nat, h: Sp.And(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new, a, Nv.Wds.length(vs)), Hp.Spots.apart(old, a, Nv.Wds.length(vs))))) -> Sp.And(Sp.Le(4n, a), Ah.Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old)):
  (+l, (+n, +o)) = h
  (l, Ah.put(m, new, old, vs, a, l, n, o))

# the last n of the free words
def lane.part(+y: Rt.Layout, +r: Sp.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +n: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(n, a), Hp.Regs.most(y, r)), +hm: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)),
  h: Sp.And(Sp.Le(4n, Sp.Regs.hp(r)), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), Al.Free(y, r)), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), Al.Free(y, r)), Hp.Spots.apart(ks, Sp.Regs.hp(r), Al.Free(y, r))))))) ->
  Sp.And(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new, a, n), Sp.And(Hp.Spots.apart(old, a, n), Hp.Spots.apart(ks, a, n)))):
  (l, (_, (f1, (f2, f3)))) = h
  (K.le.trans(4n, Sp.Regs.hp(r), a, l, past), (Al.free.part(new, y, r, hm, f1, a, n, past, room), (Al.free.part(old, y, r, hm, f2, a, n, past, room), Al.free.part(ks, y, r, hm, f3, a, n, past, room))))

def lane.put.of(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +vs: Words(), +a: Nat, h: Sp.And(Sp.Le(4n, a), Sp.And(Hp.Spots.apart(new, a, Nv.Wds.length(vs)), Sp.And(Hp.Spots.apart(old, a, Nv.Wds.length(vs)), Hp.Spots.apart(ks, a, Nv.Wds.length(vs)))))) -> Sp.And(Sp.Le(4n, a), Lo.Keeps(m, new, old, ks, Nt.Mem.put(vs, m, a), new, old)):
  (+l, (+n, (+o, +s))) = h
  (l, Lo.put(m, new, old, ks, vs, a, l, n, o, s))

def lane.put(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +r: Sp.Regs, +new: Spots(), +old: Spots(), +le: Sp.Le(Sp.Regs.end(r), ens), +f: Lc.Fits(y, q, r, new, old), +m: Words(), +vs: Words(), +a: Nat,
  +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(Nv.Wds.length(vs), a), Hp.Regs.most(y, r)), +hm: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r))) -> Sp.And(Sp.Le(4n, a), Lo.Keeps(m, new, old, ks, Nt.Mem.put(vs, m, a), new, old)):
  lane.put.of(m, new, old, ks, vs, a, lane.part(y, r, new, old, ks, a, Nv.Wds.length(vs), past, room, hm,
    Lh.free(y, q, r, new, old, ks, ens, ap, le, f, Al.Free(y, r), (%Equal.sym(Nat, Nat.add(Al.Free(y, r), Sp.Regs.hp(r)), Hp.Regs.most(y, r), Al.free.eq(y, r, hm)) : Sp.Le(_, Hp.Regs.most(y, r)); K.le.refl(Hp.Regs.most(y, r))))))

# the cells that the lane sees, and the other places
def lane.both(-m: Words(), -new: Spots(), -old: Spots(), -ks: Spots(), -ts: Spots(), -vs: Words(), -a: Nat, h: Sp.And(Sp.Le(4n, a), Lo.Keeps(m, new, old, ks, Nt.Mem.put(vs, m, a), new, old)), g: Sp.And(Sp.Le(4n, a), Lo.Keeps(m, new, old, ts, Nt.Mem.put(vs, m, a), new, old))) ->
  Sp.And(Sp.Le(4n, a), Sp.And(Lo.Keeps(m, new, old, ks, Nt.Mem.put(vs, m, a), new, old), Sh.Stays(ts, m, Nt.Mem.put(vs, m, a)))):
  (l, k) = h
  (_, (_, (s, _))) = g
  (l, (k, s))

# LEMMA: words between hp and the end of the room are free, so a write there changes nothing
def put(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: Words(), +vs: Words(), +a: Nat,
  +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(Nat.add(Nv.Wds.length(vs), a), Hp.Regs.most(y, r))) -> Sp.And(Sp.Le(4n, a), Keeps(o, m, new, old, Nt.Mem.put(vs, m, a), new, old)):
  match o live:
    case Own.all{} +lv:
      all.put(m, new, old, vs, a, Hp.apart.hp(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, lv), a, Nv.Wds.length(vs), past, Inl{room}))
    case Own.lane{+p, +ks, +ens, _, _, _, +ts, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, Tuple{Tuple{+ap2, _}, _}}}:
      lane.both(m, new, old, ks, ts, vs, a, lane.put(y, p, ks, ens, ap, r, new, old, le, f, m, vs, a, past, room, lane.most(y, p, r, new, old, f)), lane.put(y, p, ts, ens, ap2, r, new, old, le, f, m, vs, a, past, room, lane.most(y, p, r, new, old, f)))

# LEMMA: gc_heap.bend, store
def store(+o: Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, -new: Spots(), -old: Spots(), -live: Live(o, y, q, max, r, g, new, old), +a: Nat, +w: Nt.Wd, +le: Sp.Lt(a, Top(g)), +no: {Nat.is_eq(a, Nt.Flat.at()) == False{} : Bool}) ->
  {Nt.State.store(state(o, m, r, g), a, w) == Some{state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}:
  %Equal.sym(Bool, Bool.and(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at()))), True{},
    K.and.i(Nt.Mem.has(a, Hp.Eng.pages(g)), Bool.not(Nat.is_eq(a, Nt.Flat.at())), le,
      (%Equal.sym(Bool, Nat.is_eq(a, Nt.Flat.at()), False{}, no) : {Bool.not(_) == True{} : Bool}; {==} : {Bool.not(Nat.is_eq(a, Nt.Flat.at())) == True{} : Bool}))) :
    {Nt.State.store.if(_, a, w, m, regs(o, r), Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g)) == Some{state(o, Nt.Mem.put([w], m, a), r, g)} : Maybe<&2, Nt.State>}
  {==}

# hp moves
# --------

def fixed.at(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, r0: Sp.Regs, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +a: Nat, h: Fixed(y, q, ks, ens, r0, max, r, g)) -> Fixed(y, q, ks, ens, r0, max, Hp.Regs.at(r, a), g):
  match r0 r h:
    case Sp.Regs{+hp1, +l1, +f1, +t1, +u1, +fu1, +e1, +n1} Sp.Regs{+hp, +l, +f, +t, +u, +fu, +e, +n} Tuple{a0, Tuple{b0, Tuple{c0, Tuple{x, z}}}}:
      (a0, (b0, (c0, (Equal.cong(Sp.Regs, Sp.Regs, s => Hp.Regs.at(s, a), Sp.Regs{hp, l, f, t, u, fu, e, n}, Sp.Regs{hp, l1, f1, t1, u1, fu1, e1, n1}, x), z))))

def up(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +a: Nat, +past: Sp.Le(Sp.Regs.hp(r), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Live(o, y, q, max, Hp.Regs.at(r, a), g, new, old):
  match o live:
    case Own.all{} +lv:
      Hp.up(y, fine, q, max, r, g, new, old, lv, a, past, room)
    case Own.lane{+p, +ks, +ens, +r0, _, _, _, _, +dp, +wb} Tuple{f, Tuple{x, z}}:
      (Lh.fits.move(y, p, r, new, old, f, a, past, room), (fixed.at(y, p, ks, ens, r0, max, r, g, a, x), z))

def up.cell(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +n: Nat, +some: Sp.Le(1n, n), +a: Nat, +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a), +room: Sp.Le(a, Hp.Regs.most(y, r))) ->
  Live(o, y, q, max, Hp.Regs.at(r, a), g, Hp.New.add(small(o, y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(small(o, y, r), Sp.Spot{Sp.Regs.hp(r), n}, old)):
  match o live:
    case Own.all{} +lv:
      Hp.up.cell(y, fine, q, max, r, g, new, old, lv, n, some, a, past, room)
    case Own.lane{+p, +ks, +ens, +r0, _, _, _, _, +dp, +wb} Tuple{f, Tuple{x, z}}:
      (Lh.fits.cell(y, p, r, new, old, f, n, some, a, past, room), (fixed.at(y, p, ks, ens, r0, max, r, g, a, x), z))

# Cells
# -----

def Cell.made(+o: Own, +y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +sm = small(o, y, r)
  +new2 = Hp.New.add(sm, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(sm, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(state(o, m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, state(o, m2, r2, g)} : Nt.Made},
    Sp.And(Live(o, y, q, max, r2, g, new2, old2), Sp.And(Keeps(o, m, new, old, m2, new2, old2),
      Holds(o, Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

def flagged(o: Own, -y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ws: Words(), live: Live(o, y, q, max, r, g, new, old), h: Sees.all(o, xs, m, new, old, ws)) -> {Nt.Wd.all_flagged(ws) == True{} : Bool}:
  match o live h:
    case Own.all{} _ h0:
      Z.all.flagged(xs, m, new, old, ws, h0)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb} Tuple{_, Tuple{Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+c, _}}}, _}, _}, _}} h0:
      Z.all.flagged(xs, m, new, Kp.app(old, ks), ws, Lh.all.gc(xs, m, new, old, ks, c, ws, Mw.all.plain(xs, m, new, old, ks, dp, wb, ws, h0)))

# a program alone has no register behind the first eight
def all.state(+m: Words(), r: Sp.Regs, +g: Hp.Eng) -> {Hp.State.of(m, r, g) == state(Own.all{}, m, r, g) : Nt.State}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def all.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, h: Ah.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs)) -> Cell.made(Own.all{}, y, q, max, m, r, g, new, old, t, ws, xs):
  (e, z) = h
  +a = Sp.Regs.hp(r)
  +n = Nat.add(Nv.Wds.length(ws), a)
  ((%all.state(m, r, g) : {Nt.State.cell(_, t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), a, True{}}, state(Own.all{}, Nt.Mem.put(ws, m, a), Hp.Regs.at(r, n), g)} : Nt.Made};
    %all.state(Nt.Mem.put(ws, m, a), Hp.Regs.at(r, n), g) : {Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), a, True{}}, _} : Nt.Made}; e), z)

def stays.of(-m: Words(), -new: Spots(), -old: Spots(), -ts: Spots(), -vs: Words(), -a: Nat, g: Sp.And(Sp.Le(4n, a), Lo.Keeps(m, new, old, ts, Nt.Mem.put(vs, m, a), new, old))) -> Sh.Stays(ts, m, Nt.Mem.put(vs, m, a)):
  (_, (_, (s, _))) = g
  s

def lane.made(+y: Rt.Layout, +p: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), x: Fixed(y, p, ks, ens, r0, max, r, g), z: Kept(y, p, ts, ens, pg, g), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, s: Sh.Stays(ts, m, Nt.Mem.put(ws, m, Sp.Regs.hp(r))),
  h: Mw.Cell.made(y, p, ks, dp, wb, us, m, r, g, new, old, t, ws, xs)) -> Cell.made(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (f, (k, v))) = h
  +n = Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r))
  (e, ((f, (fixed.at(y, p, ks, ens, r0, max, r, g, n, x), z)), ((k, s), v)))

def lane.cell(+y: Rt.Layout, +p: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +f: Lc.Fits(y, p, r, new, old), +x: Fixed(y, p, ks, ens, r0, max, r, g), +z: Kept(y, p, ts, ens, pg, g), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree,
  h: Mw.Holds.all(xs, m, new, old, ks, dp, wb, ws), +fr: Mw.Fresh(t, xs, dp), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, y, q, max, m, r, g, new, old, t, ws, xs):
  ((+ap, (+le, +et)), _) = x
  ((+ap2, _), _) = z
  +hp = Sp.Regs.hp(r)
  +hm = {lane.most(y, p, r, new, old, f) : Sp.Le(hp, Hp.Regs.most(y, r))}
  lane.made(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, q, max, m, r, g, new, old, x, z, t, ws, xs, stays.of(m, new, old, ts, ws, hp, lane.put(y, p, ts, ens, ap2, r, new, old, le, f, m, ws, hp, K.le.refl(hp), room, hm)), Mw.cell(y, p, ks, dp, wb, ens, ap, us, m, r, g, new, old, f, le, et, t, ws, xs, Mw.all.each(xs, m, new, old, ks, dp, wb, ws, h), fr, shape, room))

# LEMMA: gc_new.bend, cell.test, for the words of a list
def cell.test(+o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, holds: Sees.all(o, xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> {Gn.Cell.test(r, g, t, ws) == True{} : Bool}:
  +tp = {top.of(o, y, fine, q, max, r, g, new, old, live) : Sp.And(Sp.Le(4n, Top(g)), Sp.Le(Hp.Regs.most(y, r), Top(g)))}
  Lh.cell.test(r, g, t, ws, low.of(o, y, fine, q, max, r, g, new, old, live), K.le.trans(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r), Top(g), room, L.snd(Sp.Le(4n, Top(g)), Sp.Le(Hp.Regs.most(y, r), Top(g)), tp)), flagged(o, y, q, max, r, g, xs, m, new, old, ws, live, holds), shape)

# LEMMA: arr_hold.bend, cell
def cell(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree,
  h: Holds.all(o, xs, m, new, old, ws), +fr: Fresh(o, t, xs), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(o, y, q, max, m, r, g, new, old, t, ws, xs):
  match o live h fr:
    case Own.all{} +lv h0 _:
      all.made(y, q, max, m, r, g, new, old, t, ws, xs, Ah.cell(y, fine, q, max, m, r, g, new, old, lv, t, ws, xs, all.all(xs, m, new, old, ws, h0), shape, room))
    case Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x, +z}} h0 f0:
      lane.cell(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, q, max, m, r, g, new, old, f, x, z, t, ws, xs, all.mark(xs, p, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, ws, h0), fresh.lane(t, p, ks, ens, r0, m0, us, ts, pg, dp, wb, xs, f0), shape, room)

def before.of(-y: Rt.Layout, -q: R.Places, -ks: Spots(), -ens: Nat, ap: Lh.Apart(y, q, ks, ens)) -> Rv.Before(y, q):
  (_, (b, _)) = ap
  b

def lane.load(+y: Rt.Layout, +p: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +ens: Nat, +r0: Sp.Regs, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +f: Lc.Fits(y, p, r, new, old), +x0: Fixed(y, p, ks, ens, r0, max, r, g), +hm: Sp.Le(Sp.Regs.hp(r), Hp.Regs.most(y, r)),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Mw.Cell(t, d, xs, m, new, old, ks, dp, wb, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Mw.Loaded(m, Hp.Eng.pages(g), new, old, ks, dp, wb, t, w, i, x):
  ((+ap, (+le, +et)), ((+un, _), _)) = x0
  Mw.load(y, p, ks, dp, wb, m, r, Hp.Eng.pages(g), new, old, f, before.of(y, p, ks, ens, ap), et, un, L.fst(Sp.Le(4n, Top(g)), Sp.Le(Hp.Regs.most(y, r), Top(g)), lane.top(y, p, r, new, old, ks, ens, ap, le, Top(g), et, f, hm)), t, d, xs, w, h, i, x, at)

# LEMMA: arr_hold.bend, load
def load(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Cell(o, t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Holds(o, x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))):
  match o live h:
    case Own.all{} +lv h0:
      Ah.load(y, fine, q, max, m, r, g, new, old, lv, t, d, xs, w, h0, i, x, at)
    case Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x0, _}} h0:
      lane.load(y, p, ks, dp, wb, ens, r0, max, m, r, g, new, old, f, x0, lane.most(y, p, r, new, old, f), t, d, xs, w, h0, i, x, at)

def list.all(+xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +a: Nat, h: Holds.list(Own.all{}, xs, m, new, old, a)) -> Ah.Holds.list(xs, m, new, old, a):
  Ah.holds.words(xs, m, new, old, a, all.all(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a), words.hold(Own.all{}, xs, m, new, old, a, h)))

# ys: the trees of the words themselves
def lane.up.raw(+p: R.Places, +r: Sp.Regs, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k),
  wh: Hp.Ex(Nt.Wd, from => Hp.Ex(Nt.Wd, to => Sp.Alt({Lh.Small(p, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, Lm.Old(p), Sp.Regs.hp(r)))))), h: Lc.Sees.all(ys, m, new, old, ks, Hp.Mem.words(k, m, Sp.Regs.hp(r)))) ->
  Lo.Sees(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), k}, old), ks, Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  (+from, (+to, alt)) = wh
  +a = Sp.Regs.hp(r)
  +sm = Lh.Small(p, r)
  +n = Sp.Tree.count(ys)
  +e = Equal.sym(Nat, n, k, c)
  %c : Lo.Sees(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(sm, Sp.Spot{a, _}, new), Hp.Old.add(sm, Sp.Spot{a, _}, old), ks, Nt.Wd.ptr{t, d, a, ub})
  +one = {(%e : Sp.Le(1n, _); some) : Sp.Le(1n, n)}
  Lh.word.out(t, d, ys, m, Hp.New.add(sm, Sp.Spot{a, n}, new), Hp.Old.add(sm, Sp.Spot{a, n}, old), ks, a, ub,
    ((%e : {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), (one, Lh.cell.where(sm, t, ys, m, new, old, ks, a, Lm.Old(p), from, to, one, alt, Lh.sees.words(ys, m, new, old, ks, a, (%e : Lc.Sees.all(ys, m, new, old, ks, Hp.Mem.words(_, m, a)); h))))))

# with the mark
def lane.up.mark(+p: R.Places, +r: Sp.Regs, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat}, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k),
  wh: Hp.Ex(Nt.Wd, from => Hp.Ex(Nt.Wd, to => Sp.Alt({Lh.Small(p, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, Lm.Old(p), Sp.Regs.hp(r)))))), +h: Mw.Sees.all(ys, m, new, old, ks, dp, wb, Hp.Mem.words(k, m, Sp.Regs.hp(r))), fr: Mw.Fresh(t, ys, dp)) ->
  Mw.Sees(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), k}, old), ks, dp, wb, Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  (lane.up.raw(p, r, m, new, old, ks, t, d, ub, ys, k, c, size, some, wh, Mw.all.plain(ys, m, new, old, ks, dp, wb, Hp.Mem.words(k, m, Sp.Regs.hp(r)), h)),
    Mw.cell.mark(t, d, ys, dp, wb, m, Sp.Regs.hp(r), ub, fr, (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : Mk.All(ys, dp, wb, m, Hp.Mem.words(_, m, Sp.Regs.hp(r))); Mw.all.marks(ys, m, new, old, ks, dp, wb, Hp.Mem.words(k, m, Sp.Regs.hp(r)), h))))

def lane.up(+p: R.Places, +r: Sp.Regs, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  wh: Hp.Ex(Nt.Wd, from => Hp.Ex(Nt.Wd, to => Sp.Alt({Lh.Small(p, r) == True{} : Bool}, Sp.And({new == Nil{} : Spots()}, Sp.Regs.aged(from, to, old, Lm.Old(p), Sp.Regs.hp(r)))))), h: Mw.Holds.each(xs, m, new, old, ks, dp, wb, Hp.Mem.words(Sp.Tree.count(xs), m, Sp.Regs.hp(r))), +fr: Mw.Fresh(t, xs, dp)) ->
  Mw.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Lh.Small(p, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), ks, dp, wb, Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match h:
    case Inl{q}:
      Inl{lane.up.mark(p, r, m, new, old, ks, dp, wb, t, d, ub, xs, Sp.Tree.count(xs), {==}, size, some, wh, q, fr)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{+rep, q}}}}}:
      Inr{(ds, (dir, (Sp.Tree.cell{t, d, ys}, (Ah.rep.cell(ds, t, d, xs, ys, rep), lane.up.mark(p, r, m, new, old, ks, dp, wb, t, d, ub, ys, Sp.Tree.count(xs), Ah.less.count(xs, ys, Ah.rep.less(ds, xs, ys, rep)), size, some, wh, q, Mw.fresh.rep(ds, t, xs, ys, dp, rep, fr))))))}

# LEMMA: arr_hold.bend, up.holds: the words at hp are a cell
def up.holds(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  h: Holds.list(o, xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), +fr: Fresh(o, t, xs)) ->
  Holds(o, Sp.Tree.cell{t, d, xs}, m, Hp.New.add(small(o, y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(small(o, y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match o live h size some fr:
    case Own.all{} +lv h0 +z0 +s0 _:
      Ah.up.holds(y, fine, q, max, m, r, g, new, old, lv, t, d, ub, xs, list.all(xs, m, new, old, Sp.Regs.hp(r), h0), z0, s0)
    case Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, _} h0 +z0 +s0 f0:
      lane.up(p, r, m, new, old, ks, dp, wb, t, d, ub, xs, z0, s0, Lh.room.of(y, p, r, new, old, f), Mw.all.each(xs, m, new, old, ks, dp, wb, Hp.Mem.words(Sp.Tree.count(xs), m, Sp.Regs.hp(r)), all.mark(xs, p, ks, ens, r0, m0, us, ts, pg, dp, wb, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, Sp.Regs.hp(r)), words.hold(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, xs, m, new, old, Sp.Regs.hp(r), h0))), fresh.lane(t, p, ks, ens, r0, m0, us, ts, pg, dp, wb, xs, f0))

def pages(+g: Hp.Eng) -> {Top(g) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  {==}

# The words of a cell
# -------------------

def Sees.list(o: Own, +zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +a: Nat) -> Data:
  match o:
    case Own.all{}:
      Sp.Holds.list(zs, m, new, old, a)
    case Own.lane{_, +ks, _, _, _, _, _, _, +dp, +wb}:
      Sp.And(Sh.Sees.list(zs, m, new, old, ks, a), Mk.At(zs, dp, wb, m, Sp.At.list{a}))

# the words from a on hold the trees ys, and end in the first top words
def Row(+o: Own, +m: Words(), +top: Nat, +t: Nt.Cell, +ys: Sp.Tree, +a: Nat) -> Data:
  Sp.And({Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}, Sp.And(Sp.Le(1n, Sp.Tree.count(ys)), Sp.And(Sp.And(Sp.Le(2n, a), Sp.Le(Nat.add(Sp.Tree.count(ys), a), top)),
    Hp.Ex(Spots(), new1 => Hp.Ex(Spots(), old1 => Sees.list(o, ys, m, new1, old1, a))))))

def is.frame(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      True{}
    case _:
      False{}

def frame.not(-X: Data, -k: List<&2, Word(8n)>, -n: Nat, e: {Nt.Cell.ctor{k, n} == Nt.Cell.frame{} : Nt.Cell}) -> X:
  K.ff(X, Equal.cong(Nt.Cell, Bool, c => is.frame(c), Nt.Cell.ctor{k, n}, Nt.Cell.frame{}, e))

def start.in(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +a: Nat, +k: Nat, +top: Nat, h: Sp.And(Sp.Le(Rt.Layout.start(y), a), Sp.Le(Nat.add(k, a), top))) -> Sp.And(Sp.Le(2n, a), Sp.Le(Nat.add(k, a), top)):
  (x, z) = h
  (K.le.trans(2n, Rt.Layout.start(y), a, K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Ce.start.four(y, fine)), x), z)

def all.row.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Al.Fit(y, Top(g), r, new, old), +m: Words(), +k: List<&2, Word(8n)>, +n: Nat, +ys: Sp.Tree, +a: Nat,
  +z: {Nt.Op.size.of(Nt.Cell.ctor{k, n}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}, +so: Sp.Le(1n, Sp.Tree.count(ys)), w: Kp.Where(Nt.Cell.ctor{k, n}, ys, m, new, old, a)) -> Row(Own.all{}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a):
  match w:
    case Inl{Tuple{+has, l}}:
      (z, (so, (start.in(y, fine, a, Sp.Tree.count(ys), Top(g), Al.new.in(y, Top(g), Inl{fine}, r, new, old, fit, a, Sp.Tree.count(ys), has)), (new, (old, l)))))
    case Inr{Inl{Tuple{+has, l}}}:
      (z, (so, (start.in(y, fine, a, Sp.Tree.count(ys), Top(g), Al.old.in(y, Top(g), Inl{fine}, r, new, old, fit, a, Sp.Tree.count(ys), so, has)), (Nil{}, (Sp.Spots.gen(old, a), l)))))
    case Inr{Inr{Tuple{e, _}}}:
      frame.not(Row(Own.all{}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a), k, n, e)

def all.row(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Hp.Live(y, q, max, r, g, new, old), +m: Words(), +k: List<&2, Word(8n)>, +n: Nat, +ys: Sp.Tree, +a: Nat,
  h: Kp.Cell.in(Nt.Cell.ctor{k, n}, ys, m, new, old, a)) -> Row(Own.all{}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a):
  (z, (so, w)) = h
  all.row.at(y, fine, r, g, new, old, Inl{((Al.grow.of(y, fine), Ce.ended(y, q, max, r, g, new, old, live)), Wr.live.fit(y, q, max, r, g, new, old, live))}, m, k, n, ys, a, z, so, w)

def high.has(ps: Spots(), +a: Nat, +n: Nat, h: Sh.High(ps), g: Sp.Spots.has(ps, a, n)) -> Sp.Le(4n, a):
  match ps h g:
    case Nil{} _ g0:
      Empty.absurd(Sp.Le(4n, a), g0)
    case Con{Sp.Spot{+b, _}, _} Tuple{x, _} Inl{Tuple{e, _}}:
      %e : Sp.Le(4n, _)
      x
    case Con{Sp.Spot{_, _}, +rest} Tuple{_, t} Inr{g0}:
      high.has(rest, a, n, t, g0)

def past.four(+a: Nat, +b: Nat, +x: Nat, +h: Sp.Le(4n, a), +t: Sp.Le(a, b), +u: Sp.Le(b, x)) -> Sp.Le(2n, x):
  K.le.trans(2n, 4n, x, {==}, K.le.trans(4n, a, x, h, K.le.trans(a, b, x, t, u)))

# the cells of a lane start past the bottom frame
def lane.new(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +lo: Sp.Le(4n, Lm.Start(q)), f: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, has: Sp.Spots.has(new, a, k)) -> Sp.Le(2n, a):
  match r f:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      past.four(Lm.Start(q), Lm.Start(q), a, lo, K.le.refl(Lm.Start(q)), Wr.has.start(new, Lm.Start(q), hp, a, k, fn, has))
    case Sp.Regs{_, _, _, _, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+e, _}}}}}:
      Empty.absurd(Sp.Le(2n, a), (%e : Sp.Spots.has(_, a, k); has))

def lane.old(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +lo: Sp.Le(4n, Lm.Start(q)), +be: Rv.Before(y, q), f: Lc.Fits(y, q, r, new, old), +a: Nat, +k: Nat, +some: Sp.Le(1n, k), has: Sp.Spots.has(old, a, k)) -> Sp.Le(2n, a):
  match r f:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{+m, Tuple{fo, _}}}}}:
      past.four(Lm.Start(q), Lm.Old(q), a, lo, K.le.trans(Lm.Start(q), hp, Lm.Old(q), Wr.fit.le(new, Lm.Start(q), hp, fn), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), m, be)),
        L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), top), Wr.aged.has(old, Lm.Old(q), top, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), top, fo), has)))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{+sl, Tuple{_, Tuple{_, Tuple{fo, _}}}}}}:
      past.four(Lm.Start(q), Lm.Old(q), a, lo, K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), sl, be),
        L.fst(Sp.Le(Lm.Old(q), a), Sp.Le(Nat.add(k, a), hp), Wr.aged.has(old, Lm.Old(q), hp, Sp.Wd.place(from), a, k, some, Wr.old.aged(from, to, old, Lm.Old(q), hp, fo), has)))

def lane.row(+y: Rt.Layout, +p: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +f: Lc.Fits(y, p, r, new, old), +lo: Sp.Le(4n, Lm.Start(p)), +be: Rv.Before(y, p), +et: Sp.Le(Sp.Regs.end(r), Top(g)), +un: Lh.Under(ks, Top(g)), +hi: Sh.High(ks), +m: Words(), +k: List<&2, Word(8n)>, +n: Nat, +ys: Sp.Tree, +a: Nat,
  +z: {Nt.Op.size.of(Nt.Cell.ctor{k, n}, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}, +so: Sp.Le(1n, Sp.Tree.count(ys)), w: Sh.Where(Nt.Cell.ctor{k, n}, ys, m, new, old, ks, a), mk: Mk.At(ys, dp, wb, m, Sp.At.list{a})) -> Row(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a):
  match w:
    case Inl{Tuple{+has, l}}:
      (z, (so, ((lane.new(y, p, r, new, old, lo, f, a, Sp.Tree.count(ys), has), K.le.trans(Nat.add(Sp.Tree.count(ys), a), Sp.Regs.end(r), Top(g), Lh.new.end(y, p, r, new, old, be, f, a, Sp.Tree.count(ys), has), et)), (new, (old, (l, mk))))))
    case Inr{Inl{Tuple{+has, l}}}:
      (z, (so, ((lane.old(y, p, r, new, old, lo, be, f, a, Sp.Tree.count(ys), so, has), K.le.trans(Nat.add(Sp.Tree.count(ys), a), Sp.Regs.end(r), Top(g), Lh.old.end(y, p, r, new, old, f, a, Sp.Tree.count(ys), so, has), et)), (Nil{}, (Sp.Spots.gen(old, a), (l, mk))))))
    case Inr{Inr{Inl{Tuple{+has, Tuple{_, l}}}}}:
      (z, (so, ((K.le.trans(2n, 4n, a, {==}, high.has(ks, a, Sp.Tree.count(ys), hi, has)), Lh.under.has(ks, Top(g), a, Sp.Tree.count(ys), un, has)), (Nil{}, (Nil{}, (l, mk))))))
    case Inr{Inr{Inr{Tuple{e, _}}}}:
      frame.not(Row(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a), k, n, e)

def lane.row.of(+y: Rt.Layout, +p: R.Places, +ks: Spots(), +ens: Nat, +r0: Sp.Regs, +m0: Words(), +us: Words(), +ts: Spots(), +pg: Nat, +dp: Nat, +wb: Nt.Wd, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +f: Lc.Fits(y, p, r, new, old), x: Fixed(y, p, ks, ens, r0, max, r, g), +m: Words(), +k: List<&2, Word(8n)>, +n: Nat, +ys: Sp.Tree, +a: Nat,
  c: Sh.Cell.in(Nt.Cell.ctor{k, n}, ys, m, new, old, ks, a), mk: Mk.At(ys, dp, wb, m, Sp.At.list{a})) -> Row(Own.lane{p, ks, ens, r0, m0, us, ts, pg, dp, wb}, m, Top(g), Nt.Cell.ctor{k, n}, ys, a):
  ((+ap, (_, et)), ((un, hi), _)) = x
  (z, (so, w)) = c
  lane.row(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, r, g, new, old, f, L.fst(Sp.Le(4n, Lm.Start(p)), Sp.And(Rv.Before(y, p), Sp.And(Sh.Cells(ks), Sm.Spots.far(ks, Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), ens))), ap), before.of(y, p, ks, ens, ap), et, un, hi, m, k, n, ys, a, z, so, w, mk)

# LEMMA: the words of a cell of a constructor, which a pointer sees
def row(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: Words(), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +ys: Sp.Tree, +a: Nat, +u: Bool,
  h: Sees(o, Sp.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, u})) -> Sp.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Sp.And({d == e : Bool}, Row(o, m, Top(g), Nt.Cell.ctor{k, n}, ys, a))):
  match o live h:
    case Own.all{} +lv Tuple{e1, Tuple{e2, c}}:
      (e1, (e2, all.row(y, fine, q, max, r, g, new, old, lv, m, k, n, ys, a, c)))
    case Own.lane{+p, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Tuple{+f, Tuple{+x, _}} Tuple{Tuple{e1, Tuple{e2, c}}, Tuple{_, mk}}:
      (e1, (e2, lane.row.of(y, p, ks, ens, r0, m0, us, ts, pg, dp, wb, max, r, g, new, old, f, x, m, k, n, ys, a, c, mk)))

# a list of trees in memory, one by one, and no word holds a list
def list.con(o: Own, +x: Sp.Tree, +rest: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +a: Nat, h: Sees.list(o, Sp.Tree.con{x, rest}, m, new, old, a)) -> Sp.And(Sees(o, x, m, new, old, Nt.Mem.get(m, a)), Sees.list(o, rest, m, new, old, 1n+a)):
  match o h:
    case Own.all{} h0:
      h0
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{Tuple{a1, a2}, Tuple{b1, b2}}:
      ((a1, b1), (a2, b2))

def Lists(z: Sp.Tree) -> Bool:
  match z:
    case Sp.Tree.nil{}:
      True{}
    case Sp.Tree.con{_, _}:
      True{}
    case _:
      False{}

def list.not(o: Own, -X: Data, z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +w: Nt.Wd, e: {Lists(z) == True{} : Bool}, h: Sees(o, z, m, new, old, w)) -> X:
  match o z e h:
    case Own.all{} Sp.Tree.nil{} _ h0: Empty.absurd(X, h0)
    case Own.all{} Sp.Tree.con{_, _} _ h0: Empty.absurd(X, h0)
    case Own.all{} Sp.Tree.leaf{_} e0 _: K.ff(X, e0)
    case Own.all{} Sp.Tree.cell{_, _, _} e0 _: K.ff(X, e0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.nil{} _ Tuple{h0, _}: Empty.absurd(X, h0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.con{_, _} _ Tuple{h0, _}: Empty.absurd(X, h0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.leaf{_} e0 _: K.ff(X, e0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.cell{_, _, _} e0 _: K.ff(X, e0)

def word.not(o: Own, -X: Data, z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +a: Nat, e: {Lists(z) == False{} : Bool}, h: Sees.list(o, z, m, new, old, a)) -> X:
  match o z e h:
    case Own.all{} Sp.Tree.nil{} e0 _: K.ff(X, Equal.sym(Bool, True{}, False{}, e0))
    case Own.all{} Sp.Tree.con{_, _} e0 _: K.ff(X, Equal.sym(Bool, True{}, False{}, e0))
    case Own.all{} Sp.Tree.leaf{_} _ h0: Empty.absurd(X, h0)
    case Own.all{} Sp.Tree.cell{_, _, _} _ h0: Empty.absurd(X, h0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.nil{} e0 _: K.ff(X, Equal.sym(Bool, True{}, False{}, e0))
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.con{_, _} e0 _: K.ff(X, Equal.sym(Bool, True{}, False{}, e0))
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.leaf{_} _ Tuple{h0, _}: Empty.absurd(X, h0)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Sp.Tree.cell{_, _, _} _ Tuple{h0, _}: Empty.absurd(X, h0)

def high.one(ps: Spots(), h: Sh.High(ps)) -> Hp.Spots.apart(ps, 1n, 1n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Sp.Spot{+b, +k}, +rest} Tuple{+x, t}:
      (Inl{K.le.trans(2n, 4n, b, {==}, x)}, high.one(rest, t))

def only.stays(+ks: Spots(), +m: Words(), +n: Words(), h: Sh.High(ks), s: As.Only(m, n)) -> Sh.Stays(ks, m, n):
  match s:
    case Inl{+e}:
      %Equal.sym(Words(), n, m, e) : Sh.Stays(ks, m, _)
      (Kp.same.refl(ks, m), {==})
    case Inr{Tuple{+f, +e}}:
      %Equal.sym(Words(), n, Nt.Wds.set(m, Nt.Flat.at(), f), e) : Sh.Stays(ks, m, _)
      (Wr.same.put(ks, m, [f], 1n, high.one(ks, h)), Mm.words.high(2n, m, 1n, f, Rt.Bottom.frame(), {==}))

# LEMMA: the word of the memory of arrays may change
def flat.keeps(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old), +m: Words(), +n: Words(), k: Hp.Keeps(m, new, old, n, new, old), +s: As.Only(m, n), w: Ah.Grows(m, n)) -> Keeps(o, m, new, old, n, new, old):
  match o live:
    case Own.all{} _:
      (k, w)
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb} Tuple{_, Tuple{Tuple{_, Tuple{Tuple{_, hi}, _}}, Tuple{Tuple{_, hi2}, _}}}:
      ((k, (only.stays(ks, m, n, hi, s), w)), only.stays(ts, m, n, hi2, s))

# What an engine says
# -------------------

def pages.most(+g: Hp.Eng, e: Reach(g)) -> Sp.Le(Hp.Eng.pages(g), U32.to_nat(Sp.Pages.most())):
  (a, _) = e
  a

def max.most(+g: Hp.Eng, e: Reach(g)) -> Sp.Le(Hp.Eng.max(g), U32.to_nat(Sp.Pages.most())):
  (_, b) = e
  b

def cap(+g: Hp.Eng, e: Reach(g)) -> Ft.Cap(Sp.Pages.most(), Top(g)):
  Ft.cap.of(Sp.Pages.most(), Hp.Eng.pages(g), pages.most(g, e))

# LEMMA: gc_ensure.bend, cap.of
def cap.of(+g: Hp.Eng, +end: Nat, e: Reach(g), q: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> Ft.Cap(Sp.Pages.most(), end):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), q) : Ft.Cap(Sp.Pages.most(), _)
  cap(g, e)

# The word of the memory of arrays
# --------------------------------

def One(+new: Spots(), +old: Spots()) -> Data:
  Sp.And(Hp.Spots.apart(new, 1n, 1n), Hp.Spots.apart(old, 1n, 1n))

def lane.one(+y: Rt.Layout, +q: R.Places, r: Sp.Regs, +new: Spots(), +old: Spots(), +lo: Sp.Le(4n, Lm.Start(q)), +be: Rv.Before(y, q), f: Lc.Fits(y, q, r, new, old)) -> One(new, old):
  match r f:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{+fn, Tuple{+m, Tuple{fo, _}}}}}:
      +st = Lm.Start(q)
      (Hp.apart.below(new, st, hp, fn, 1n, 1n, K.le.trans(2n, 4n, st, {==}, lo)),
        Wr.old.below(from, to, old, Lm.Old(q), top, fo, 1n, 1n, past.four(st, hp, Lm.Old(q), lo, Wr.fit.le(new, st, hp, fn), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), m, be))))
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{+sl, Tuple{_, Tuple{+e, Tuple{fo, _}}}}}}:
      ((%Equal.sym(Spots(), new, Nil{}, e) : Hp.Spots.apart(_, 1n, 1n); Unit{}),
        Wr.old.below(from, to, old, Lm.Old(q), hp, fo, 1n, 1n, past.four(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), lo, sl, be)))

def one(o: Own, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Live(o, y, q, max, r, g, new, old)) -> One(new, old):
  match o live:
    case Own.all{} +lv:
      Al.below(y, Top(g), r, new, old, Inl{((Al.grow.of(y, fine), Ce.ended(y, q, max, r, g, new, old, lv)), Wr.live.fit(y, q, max, r, g, new, old, lv))}, 1n, 1n, K.le.trans(2n, 4n, Rt.Layout.start(y), {==}, Ce.start.four(y, fine)))
    case Own.lane{+p, +ks, +ens, _, _, _, _, _, +dp, +wb} Tuple{+f, Tuple{Tuple{Tuple{+ap, _}, _}, _}}:
      lane.one(y, p, r, new, old, L.fst(Sp.Le(4n, Lm.Start(p)), Sp.And(Rv.Before(y, p), Sp.And(Sh.Cells(ks), Sm.Spots.far(ks, Lm.Start(p), Nat.add(Rt.Layout.spare(y), Lm.Lim(p)), Lm.Old(p), ens))), ap), before.of(y, p, ks, ens, ap), f)

# fewer lists of cells
def narrow(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), h: Keeps(o, m, new, old, n, new2, old2)) -> Keeps(o, m, new, old, n, new, old):
  match o h:
    case Own.all{} Tuple{Tuple{sn, Tuple{so, Tuple{_, Tuple{_, sb}}}}, g}:
      ((sn, (so, (Kp.more.refl(new), (Kp.more.refl(old), sb)))), g)
    case Own.lane{_, _, _, _, _, _, _, _, +dp, +wb} Tuple{Tuple{Tuple{sn, Tuple{so, Tuple{_, Tuple{_, sb}}}}, g}, h1}:
      (((sn, (so, (Kp.more.refl(new), (Kp.more.refl(old), sb)))), g), h1)

def wide(o: Own, +m: Words(), +new: Spots(), +old: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), h: Keeps(o, m, new, old, n, new2, old2)) -> Keeps(o, n, new, old, n, new2, old2):
  match o h:
    case Own.all{} Tuple{Tuple{_, Tuple{_, Tuple{mn, Tuple{mo, _}}}}, _}:
      ((Kp.same.refl(new, n), (Kp.same.refl(old, n), (mn, (mo, {==})))), Ah.grows.refl(n))
    case Own.lane{_, +ks, _, _, _, _, +ts, _, +dp, +wb} Tuple{Tuple{Tuple{_, Tuple{_, Tuple{mn, Tuple{mo, _}}}}, _}, _}:
      (((Kp.same.refl(new, n), (Kp.same.refl(old, n), (mn, (mo, {==})))), ((Kp.same.refl(ks, n), {==}), Ah.grows.refl(n))), (Kp.same.refl(ts, n), {==}))

def leaf.holds(+o: Own, +v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +p: {Sp.Wd.is_plain(v) == True{} : Bool}) -> Holds(o, Sp.Tree.leaf{v}, m, new, old, v):
  Inl{leaf.sees(o, v, m, new, old, v, ({==}, p))}
