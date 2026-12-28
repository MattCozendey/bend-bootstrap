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

# the word v is no array, or it stands for a part of one of ds
def Fine(+ds: List<&2, A.Blk>, +v: Nt.Wd) -> Data:
  Sp.Alt({Sp.Wd.is_arr(v) == False{} : Bool}, Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Hp.Ex(Sp.Tree, z => Sp.And({v == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, A.Arr(ds, a, s, k, z))))))))

# the word v is no array and w is v, or v stands in ds for what w stands for in es
def Same(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd) -> Data:
  Sp.Alt(Sp.And({Sp.Wd.is_arr(v) == False{} : Bool}, {w == v : Nt.Wd}), Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Nat, c => Hp.Ex(Nat, j => Hp.Ex(Bool, u => Hp.Ex(Bool, u2 => Hp.Ex(Sp.Tree, z =>
    Sp.And({v == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, Sp.And({w == Nt.Wd.arr{c, j, k, u2} : Nt.Wd}, Sp.And(A.Arr(ds, a, s, k, z), A.Arr(es, c, j, k, z)))))))))))))

# each word of an array in the tree stands for a part of an array of ds
def Valid(xs: Sp.Tree, +ds: List<&2, A.Blk>) -> Data:
  match xs:
    case Sp.Tree.leaf{+w}:
      Fine(ds, w)
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x, rest}:
      Sp.And(Valid(x, ds), Valid(rest, ds))
    case Sp.Tree.cell{_, _, ks}:
      Valid(ks, ds)

# ys is xs, but a word of an array of ds may have become another one, of es, that stands for the same
def Sims(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>) -> Data:
  match xs ys:
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+w}:
      Same(ds, es, v, w)
    case Sp.Tree.nil{} Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x, rest} Sp.Tree.con{y, more}:
      Sp.And(Sims(x, y, ds, es), Sims(rest, more, ds, es))
    case Sp.Tree.cell{t, d, ks} Sp.Tree.cell{u, e, js}:
      Sp.And({t == u : Nt.Cell}, Sp.And({d == e : Bool}, Sims(ks, js, ds, es)))
    case _ _:
      Empty

# the memory of arrays f, of at most max pages, has arrays es, for which the trees xs of ds are ys
def Flat.kept(+f: Nt.Wd, +max: Nat, +ds: List<&2, A.Blk>, +xs: Sp.Tree, +ys: Sp.Tree) -> Data:
  Hp.Ex(List<&2, A.Blk>, es => Sp.And(A.Flat.is(f, es, max), Sims(xs, ys, ds, es)))

# e is an end of a collection from the state s, for the trees xs and a words of
# room: the words hold these trees, and there is the room
def End.is(+y: Rt.Layout, e: Sp.End, +xs: Sp.Tree, +a: Nat, +q: Sp.Lim, +s: Nt.State, +ds: List<&2, A.Blk>) -> Data:
  match e:
    case Sp.End.goes{ws, +t, +r, +new, +old}:
      Hp.Ex(Sp.Tree, ys => Sp.And(Sp.Heap(y, t, r, new, old), Sp.And(Sp.Holds.all(ys, Sp.State.mem(t), new, old, ws), Sp.And(Sp.Regs.room(r, a),
        Sp.And({Sp.State.max(t) == Sp.State.max(s) : Nat}, Sp.And(Flat.kept(Nt.Mem.get(Sp.State.mem(t), Nt.Flat.at()), Sp.State.max(s), ds, xs, ys), Sp.Lim.fits(y, q, t, r)))))))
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
  for +valid: Valid(xs, ds)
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
      Hp.Ex(Sp.Tree, ys => Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Sp.Holds.all(ys, m, new, old, ws),
        Sp.And({List.length(&2, Nt.Wd, ws) == n : Nat}, Sp.And(Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), max, ds, xs, ys), Sp.Regs.room(r, a))))))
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
  for +valid: Valid(xs, ds)
  for +asks: Sp.Lim.asks(q, xs, 1n+a)
  exs e: Hp.Turned
  exs k: Nat
  Turned.is(y, q, max, ds, xs, n, 1n+a, e) & Sp.Le(k, 2n) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), fs), Hp.Turned.code(e, p, c, fs))) &
    (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})

# LAW: the host gets an address with room for its b bytes and, past them, for
# the cells of the list of them, and Reg.next holds the same tree; or it gets
# none, for want of memory, which the bounds of Lim.most exclude
law alloc:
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
  for +x: Sp.Tree
  for +holds: Sp.Holds(x, Sp.State.mem(s), new, old, Sp.Regs.next(r))
  for +valid: Valid(x, ds)
  for +b: Nat
  for small: Sp.Le(b, Rt.Layout.input(y))
  for +q: Sp.Lim
  for +fits: Sp.Lim.fits(y, q, s, r)
  for +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(b))
  exs e: Sp.End
  End.is(y, e, Sp.Tree.con{x, Sp.Tree.nil{}}, Sp.Alloc.words(b), q, s, ds) & Sp.End.next(e) &
    (@+p: Nat -> Sp.Runs(p, Sp.State.max(s), Sp.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], s, fs), Sp.End.alloced(e, b)))

# the state of m, r and g has the input bs of the host at the address a, below the next
# new cell and past the bottom frame, room for the cells of the list of its bytes, and x in
# Reg.next, which had the arrays ds before
def Input.is(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{ws, +m, +r, +g, +new, +old}:
      +b = List.length(&2, Word(8n), bs)
      Hp.Ex(Sp.Tree, z => Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Sp.Holds(z, m, new, old, Sp.Regs.next(r)), Sp.And({ws == [Nt.Wd.adr{a}] : List<&2, Nt.Wd>},
        Sp.And({Hp.Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.And(Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), max, ds, x, z), Sp.Le(Nat.add(2n, Rt.Bottom.frame()), a)))))))))
    case Hp.Turned.full{_}:
      {Hp.Lim.is_none(q) == True{} : Bool}

# LAW: a turn starts with the host's input: Rt.alloc gives an address a and the state t,
# and the host writes its bytes bs there; or Rt.alloc gives none
law input:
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
  for +x: Sp.Tree
  for +holds: Sp.Holds(x, m, new, old, Sp.Regs.next(r))
  for +valid: Valid(x, ds)
  for +bs: List<&2, Word(8n)>
  for +fits: {Nt.Nat.fits(List.length(&2, Word(8n), bs)) == True{} : Bool}
  for +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs)))
  exs e: Hp.Turned
  exs a: Nat
  exs t: Nt.State
  Input.is(y, q, max, ds, x, bs, a, e) & Hp.Input.run(e, bs, a, t) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{List.length(&2, Word(8n), bs)}], Hp.State.of(m, r, g), fs),
      Nt.Res.ret{Hp.Input.word(e, a), t}))
