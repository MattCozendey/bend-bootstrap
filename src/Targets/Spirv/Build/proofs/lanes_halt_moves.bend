# What a word holds, it holds in a stop
# =====================================
#
# A stop starts to collect at the word o. The shown cells behind o are cells of its old space then, and those before o stay shown: they point to shown cells before o only. So the old space of a
# stop has the old cells of the first lane, without the marks, and the shown cells behind o; and each word holds the tree that it held. The nursery is the same.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_young.bend as Yo
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_halt_trees.bend as T

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# each cell of ps is one of qs. A mark is no cell
def Covers(ps: Spots(), +qs: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, 0n}, rest}:
      Covers(rest, qs)
    case Con{Gc.Spot{+a, 1n+(+k)}, rest}:
      Gc.And(Gc.Spots.has(qs, a, 1n+k), Covers(rest, qs))

def covers.has(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, +one: Gc.Le(1n, n), c: Covers(ps, qs), h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(qs, a, n):
  match ps c h:
    case Nil{} _ g:
      match g:
    case Con{Gc.Spot{_, 0n}, _} _ Inl{Tuple{_, e}}:
      K.ff(Gc.Spots.has(qs, a, n), (%Equal.sym(Nat, 0n, n, e) : Gc.Le(1n, _); one))
    case Con{Gc.Spot{_, 0n}, +rest} cr Inr{g}:
      covers.has(rest, qs, a, n, one, cr, g)
    case Con{Gc.Spot{+b, 1n+(+k)}, _} Tuple{g, _} Inl{Tuple{e, f}}:
      %e : Gc.Spots.has(qs, _, n)
      %f : Gc.Spots.has(qs, b, _)
      g
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{_, cr} Inr{g}:
      covers.has(rest, qs, a, n, one, cr, g)

def covers.past(ps: Spots(), +qs: Spots(), c: Covers(ps, qs)) -> Covers(Gc.Spots.past(ps), qs):
  match ps c:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, _} cr:
      cr
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{_, cr}:
      covers.past(rest, qs, cr)

def covers.pick(b: Bool, +ps: Spots(), +qs: Spots(), c: Covers(ps, qs)) -> Covers(Bool.pick(Spots(), b, Gc.Spots.past(ps), ps), qs):
  match b:
    case True{}:
      covers.past(ps, qs, c)
    case False{}:
      c

def covers.gen(+ps: Spots(), +qs: Spots(), +a: Nat, c: Covers(ps, qs)) -> Covers(Gc.Spots.gen(ps, a), qs):
  covers.pick(Gc.Spots.below(ps, a), ps, qs, c)

# without marks, an old cell may point to each old cell
def gen.all(+qs: Spots(), +a: Nat, c: Sh.Cells(qs)) -> {Gc.Spots.gen(qs, a) == qs : Spots()}:
  %Equal.sym(Bool, Gc.Spots.below(qs, a), False{}, Sh.below.none(qs, a, c)) : {Bool.pick(Spots(), _, Gc.Spots.past(qs), qs) == qs : Spots()}
  {==}

# One cell
# --------

# olds: the old space of the stop; low: the cells that stay shown
def Fine(+m: Words(), +ks: Spots(), +olds: Spots(), +low: Spots()) -> Data:
  Gc.And(Gc.And(Covers(ks, Kp.app(olds, low)), Gc.And(Sh.Cells(olds), Sh.Cells(low))), Gc.And(Sh.Closed(low, low, m), Gc.And(Sh.High(Kp.app(olds, low)), Sh.High(low))))

def Moves(+xs: Gc.Tree, +m: Words(), +ks: Spots(), +olds: Spots(), +low: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Covers(old, olds) -> Sh.Sees.list(xs, m, new, old, ks, a) -> Sh.Sees.list(xs, m, new, olds, low, a)

def shown.where(+t: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +olds: Spots(), +low: Spots(), +a: Nat, +co: Sh.Cells(olds), +cl: Sh.Cells(low), +cs: Sh.Closed(low, low, m), +ho: Sh.High(Kp.app(olds, low)), +hl: Sh.High(low),
  has: Gc.Alt(Gc.Spots.has(olds, a, Gc.Tree.count(xs)), Gc.Spots.has(low, a, Gc.Tree.count(xs))), kids: Sh.Sees.list(xs, m, Nil{}, olds, low, a)) -> Sh.Where(t, xs, m, new, olds, low, a):
  match has:
    case Inl{g}:
      Inr{Inl{(g, (%Equal.sym(Spots(), Gc.Spots.gen(olds, a), olds, gen.all(olds, a, co)) : Sh.Sees.list(xs, m, Nil{}, _, low, a); kids))}}
    case Inr{+g}:
      Inr{Inr{Inl{(g, Sh.shown.tree(xs, m, Kp.app(olds, low), low, a, ho, hl, Sh.sees.gc(xs, m, Nil{}, olds, low, cl, Gc.At.list{a}, kids), Sh.closed.at(low, low, m, a, Gc.Tree.count(xs), cs, g)))}}}

def move.where(+t: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +a: Nat, +some: Gc.Le(1n, Gc.Tree.count(xs)), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), wh: Sh.Where(t, xs, m, new, old, ks, a), ih: Moves(xs, m, ks, olds, low)) ->
  Sh.Where(t, xs, m, new, olds, low, a):
  match f wh:
    case _ Inl{Tuple{has, kids}}:
      Inl{(has, ih(new, old, a, cv, kids))}
    case Tuple{Tuple{_, Tuple{+co, _}}, _} Inr{Inl{Tuple{has, kids}}}:
      Inr{Inl{(covers.has(old, olds, a, Gc.Tree.count(xs), some, cv, has), (%Equal.sym(Spots(), Gc.Spots.gen(olds, a), olds, gen.all(olds, a, co)) : Sh.Sees.list(xs, m, Nil{}, _, low, a); ih(Nil{}, Gc.Spots.gen(old, a), a, covers.gen(old, olds, a, cv), kids)))}}
    case Tuple{Tuple{+cs, Tuple{+co, +cl}}, Tuple{+cd, Tuple{+ho, +hl}}} Inr{Inr{Inl{Tuple{has, Tuple{_, kids}}}}}:
      shown.where(t, xs, m, new, olds, low, a, co, cl, cd, ho, hl, Yo.has.either(olds, low, a, Gc.Tree.count(xs), covers.has(ks, Kp.app(olds, low), a, Gc.Tree.count(xs), some, cs, has)), ih(Nil{}, Nil{}, a, Unit{}, kids))
    case _ Inr{Inr{Inr{g}}}:
      Inr{Inr{Inr{g}}}

def move.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w), ih: Moves(xs, m, ks, olds, low)) ->
  Sh.Sees.at(Gc.Tree.cell{t, d, xs}, m, new, olds, low, Gc.At.word{w}):
  (+a, (+o, (e, (size, (+some, wh))))) = h
  Sh.cell.out(t, d, xs, m, new, olds, low, a, o, w, e, (size, (some, move.where(t, xs, m, new, old, ks, olds, low, a, some, f, cv, wh, ih))))

# LEMMA: for the collector of a lane
def moves(x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), p: Gc.At, h: Sh.Sees.at(x, m, new, old, ks, p)) -> Sh.Sees.at(x, m, new, olds, low, p):
  match x p h:
    case Gc.Tree.leaf{_} Gc.At.word{_} g:
      g
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} g:
      move.cell(t, d, xs, m, new, old, ks, olds, low, f, cv, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, g), +new1 => +old1 => +a => cv1 => h0 => moves(xs, m, new1, old1, ks, olds, low, f, cv1, Gc.At.list{a}, h0))
    case Gc.Tree.nil{} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a} Tuple{g, gs}:
      (moves(z, m, new, old, ks, olds, low, f, cv, Gc.At.word{Nt.Mem.get(m, a)}, g), moves(xs, m, new, old, ks, olds, low, f, cv, Gc.At.list{1n+a}, gs))
    case Gc.Tree.leaf{_} Gc.At.list{_} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} g:
      match g:
    case Gc.Tree.nil{} Gc.At.word{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.At.word{_} g:
      match g:

# For the state of the lanes
# --------------------------

def Turns(+xs: Gc.Tree, +m: Words(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sh.Sees.list(xs, m, new, old, ks, a) -> S.Holds.at(xs, m, new, old, ks, Gc.At.list{a})

def back.where(+u: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Sh.Where(u, xs, m, new, old, ks, a), ih: Turns(xs, m, ks)) -> T.Where(u, xs, m, new, old, ks, a):
  match h:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, old, a, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(has, ih(Nil{}, Gc.Spots.gen(old, a), a, kids))}}
    case Inr{Inr{Inl{(has, (bare, kids))}}}:
      Inr{Inr{Inl{(has, ((%Equal.sym(Bool, S.Tree.is_bare(xs), Sh.Tree.is_bare(xs), T.bare.same(xs)) : {_ == True{} : Bool}; bare), ih(Nil{}, Nil{}, a, kids)))}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def back.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w), ih: Turns(xs, m, ks)) -> S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{w}):
  (+a, (+o, (e, (size, (some, wh))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{_})
  ({==}, ({==}, (size, (some, back.where(t, xs, m, new, old, ks, a, wh, ih)))))

# as T.sees, the other way
def holds(x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), p: Gc.At, h: Sh.Sees.at(x, m, new, old, ks, p)) -> S.Holds.at(x, m, new, old, ks, p):
  match x p h:
    case Gc.Tree.leaf{_} Gc.At.word{_} g:
      g
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} g:
      back.cell(t, d, xs, m, new, old, ks, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, g), +new1 => +old1 => +a => h0 => holds(xs, m, new1, old1, ks, Gc.At.list{a}, h0))
    case Gc.Tree.nil{} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a} Tuple{g, gs}:
      (holds(z, m, new, old, ks, Gc.At.word{Nt.Mem.get(m, a)}, g), holds(xs, m, new, old, ks, Gc.At.list{1n+a}, gs))
    case Gc.Tree.leaf{_} Gc.At.list{_} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} g:
      match g:
    case Gc.Tree.nil{} Gc.At.word{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.At.word{_} g:
      match g:

def same(x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), +w: Nt.Wd, h: S.Holds.at(x, m, new, old, ks, Gc.At.word{w})) -> S.Holds.at(x, m, new, olds, low, Gc.At.word{w}):
  +y = x
  holds(y, m, new, olds, low, Gc.At.word{w}, moves(y, m, new, old, ks, olds, low, f, cv, Gc.At.word{w}, T.sees(y, m, new, old, ks, Gc.At.word{w}, h)))

# LEMMA: a word holds in the stop the tree that it held, with the flat arrays that stood for parts of it
def one(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), +z: Gc.Tree, +w: Nt.Wd, h: S.Holds(m, S.Lay{new, old}, ks, z, w)) -> S.Holds(m, S.Lay{new, olds}, low, z, w):
  match h:
    case Inl{g}:
      Inl{same(z, m, new, old, ks, olds, low, f, cv, w, g)}
    case Inr{(+ds, (dir, (+y, (rep, g))))}:
      Inr{(ds, (dir, (y, (rep, same(y, m, new, old, ks, olds, low, f, cv, w, g)))))}

def all(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), zs: Gc.Tree, ws: Words(), h: S.Holds.all(m, S.Lay{new, old}, ks, zs, ws)) -> S.Holds.all(m, S.Lay{new, olds}, low, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, gs}:
      (one(m, new, old, ks, olds, low, f, cv, x, w, g), all(m, new, old, ks, olds, low, f, cv, rest, more, gs))
    case Gc.Tree.nil{} Con{_, _} g:
      match g:
    case Gc.Tree.con{_, _} Nil{} g:
      match g:
    case Gc.Tree.leaf{_} _ g:
      match g:
    case Gc.Tree.cell{_, _, _} _ g:
      match g:

def watched(xs: List<&2, S.Frames()>, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +olds: Spots(), +low: Spots(), +f: Fine(m, ks, olds, low), +cv: Covers(old, olds), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, S.Lay{new, old}, ks, a, w, n)) ->
  N.Watched.at(xs, m, S.Lay{new, olds}, low, a, w, n):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{Tuple{g, k}, gs}:
      ((one(m, new, old, ks, olds, low, f, cv, Re.Frames.tree(fs), Nt.Mem.get(m, a), g), k), watched(rest, m, new, old, ks, olds, low, f, cv, 1n+a, w, n, gs))
