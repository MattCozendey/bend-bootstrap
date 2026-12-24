# collector: the flat arrays that a collection keeps
# ==================================================
#
# A collection may sweep the memory of arrays. It then frees blocks, but none that the trees
# which the roots hold have a word of. The other parts of these laws are those of gc_spec.bend.

import Base
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./arr_spec.bend as A

# w is no word of an array between b and c
def Wd.off(w: Nt.Wd, +b: Nat, +c: Nat) -> Data:
  match w:
    case Nt.Wd.arr{+a, _, _}:
      Sp.Alt(Sp.Le(1n+a, b), Sp.Le(c, a))
    case _:
      Unit

# no leaf of the tree is a word of an array between b and c
def Tree.off(z: Sp.Tree, +b: Nat, +c: Nat) -> Data:
  match z:
    case Sp.Tree.leaf{w}:
      Wd.off(w, b, c)
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x, rest}:
      Sp.And(Tree.off(x, b, c), Tree.off(rest, b, c))
    case Sp.Tree.cell{_, _, xs}:
      Tree.off(xs, b, c)

# es has each block of ds that a leaf of xs has a word of
def Kept(ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +xs: Sp.Tree) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      +b = A.Dir.end(rest)
      Sp.And(Sp.Alt(Tree.off(xs, b, Nat.add(A.Blk.size(x), b)), A.Dir.has(es, b, x)), Kept(rest, es, xs))

# the memory of arrays f, of at most max pages, has the blocks of ds that xs needs
def Flat.kept(+f: Nt.Wd, +max: Nat, +ds: List<&2, A.Blk>, +xs: Sp.Tree) -> Data:
  Hp.Ex(List<&2, A.Blk>, es => Sp.And(A.Flat.is(f, es, max), Kept(ds, es, xs)))

# gc_spec.bend, End.is
def End.is(+y: Rt.Layout, e: Sp.End, +xs: Sp.Tree, +a: Nat, +q: Sp.Lim, +s: Nt.State, +ds: List<&2, A.Blk>) -> Data:
  match e:
    case Sp.End.goes{ws, +t, +r, +new, +old}:
      Sp.And(Sp.Heap(y, t, r, new, old), Sp.And(Sp.Holds.all(xs, Sp.State.mem(t), new, old, ws), Sp.And(Sp.Regs.room(r, a),
        Sp.And({Sp.State.max(t) == Sp.State.max(s) : Nat}, Sp.And(Flat.kept(Nt.Mem.get(Sp.State.mem(t), Nt.Flat.at()), Sp.State.max(s), ds, xs), Sp.Lim.fits(y, q, t, r))))))
    case Sp.End.full{t}:
      Sp.Lim.passed(y, q, s, t)

# LAW: when a function f of n words asks for a words of room, it goes on with
# words that hold the same trees, and with the room; or the run ends with the
# status that says that there is no more memory, which the bounds of
# Lim.most exclude. The end is the same for each number of steps p that is
# large enough
law collect:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +s: Nt.State
  for +r: Sp.Regs
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +heap: Sp.Heap(y, s, r, new, old)
  for +ds: List<&2, A.Blk>
  for +flat: A.Flat.is(Nt.Mem.get(Sp.State.mem(s), Nt.Flat.at()), ds, Sp.State.max(s))
  for +n: Nat
  for few: Sp.Le(n, Sp.Roots.most())
  for +ws: List<&2, Nt.Wd>
  for all: {List.length(&2, Nt.Wd, ws) == n : Nat}
  for +xs: Sp.Tree
  for +holds: Sp.Holds.all(xs, Sp.State.mem(s), new, old, ws)
  for +a: Nat
  for small: Sp.Le(a, U32.to_nat(Sp.Ask.most()))
  for +f: Nt.Fn
  for +q: Sp.Lim
  for +fits: Sp.Lim.fits(y, q, s, r)
  for +asks: Sp.Lim.asks(q, xs, a)
  exs e: Sp.End
  End.is(y, e, xs, a, q, s, ds) &
    (@+p: Nat -> Sp.Runs(p, Sp.State.max(s),
      Sp.Fn.run(1n+p, Nt.Fn.rt{Sl.Rt.collect(n)}, List.append(&2, Nt.Wd, ws, [Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}]), s, fs),
      Sp.End.collected(e, p, f, fs)))

# the function f of n words and of the code c goes on: its words hold the trees xs, and there
# is room for a words. ds are the arrays from before
def Turned.is(+y: Rt.Layout, q: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +xs: Sp.Tree, +n: Nat, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{+ws, +m, +r, +g, +new, +old}:
      Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Sp.Holds.all(xs, m, new, old, ws),
        Sp.And({List.length(&2, Nt.Wd, ws) == n : Nat}, Sp.And(Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), max, ds, xs), Sp.Regs.room(r, a)))))
    case Hp.Turned.full{_}:
      {Hp.Lim.is_none(q) == True{} : Bool}

# LAW: a function that takes 1 + a words for cells runs its code c with room for them,
# at once or after a collection, which takes k <= 2 steps for the calls
law enter:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +fs: List<&2, Nt.Fun>
  for +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: Hp.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Hp.Live(y, q, max, r, g, new, old)
  for +ds: List<&2, A.Blk>
  for +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max)
  for +f: Nt.Fn
  for +n: Nat
  for +few: Sp.Le(n, Sp.Roots.most())
  for +a: Nat
  for +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most()))
  for +c: Nt.Ins
  for +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}
  for +ws: List<&2, Nt.Wd>
  for +all: {List.length(&2, Nt.Wd, ws) == n : Nat}
  for +xs: Sp.Tree
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  for +asks: Sp.Lim.asks(q, xs, 1n+a)
  exs e: Hp.Turned
  exs k: Nat
  Turned.is(y, q, max, ds, xs, n, 1n+a, e) & Sp.Le(k, 2n) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), fs), Hp.Turned.code(e, p, c, fs))) &
    (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})
