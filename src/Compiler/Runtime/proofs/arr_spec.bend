# arrays: what the memory of flat arrays holds
# ============================================
#
# The words of this memory (../impl.bend: Arrays) stand for a directory: a list of blocks, the
# newest one first. A block has its elements as the newest version has them, each one with its
# mark, and for each later version what it replaced. So an older version is the elements with
# the later ones undone.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp

# Blocks
# ------

# the shape of the elements: rows, which are constructors k of r fields; or scalars, when d is False
type Sh is Data:
  Sh{k: List<&2, Word(8n)>, r: Nat, d: Bool}

# the fields of an element, and the address of the version that put it there
type El is Data:
  El{w: List<&2, Nt.Wd>, m: Nat}

# a version: it replaced the element j, which was w with the mark m
type Old is Data:
  Old{j: Nat, m: Nat, w: List<&2, Nt.Wd>}

# 2^k elements, and the versions after the first one, the newest one first
type Blk is Data:
  Blk{t: Sh, k: Nat, es: List<&2, El>, us: List<&2, Old>}
  # 2 + n words that no array has
  Gap{n: Nat}

def Sh.r(t: Sh) -> Nat:
  match t:
    case Sh{_, r, _}:
      r

def Sh.d(t: Sh) -> Bool:
  match t:
    case Sh{_, _, d}:
      d

# the word for the shape t of the block at b
def Sh.wd(t: Sh, b: Nat) -> Nt.Wd:
  match t:
    case Sh{k, r, d}:
      Nt.Wd.ptr{Nt.Cell.ctor{k, r}, d, b}

def Sh.one() -> Sh:
  Sh{Sl.Name.leaf(), 1n, False{}}

def Sh.fine(+t: Sh) -> Data:
  Sp.Alt({t == Sh.one() : Sh}, Sp.And({Sh.d(t) == True{} : Bool}, Sp.And(Sp.Le(1n, Sh.r(t)), Sp.Le(Sh.r(t), Sl.Row.most()))))

def Els.get(es: List<&2, El>, j: Nat) -> Maybe<&2, El>:
  match es j:
    case Nil{} _:
      None{}
    case Con{e, _} 0n:
      Some{e}
    case Con{_, rest} 1n+p:
      Els.get(rest, p)

def Els.set(es: List<&2, El>, j: Nat, e: El) -> List<&2, El>:
  match es j:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{e, rest}
    case Con{x, rest} 1n+p:
      Con{x, Els.set(rest, p, e)}

def Els.len(es: List<&2, El>) -> Nat:
  match es:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Els.len(rest)

def Els.undo(es: List<&2, El>, u: Old) -> List<&2, El>:
  match u:
    case Old{j, m, w}:
      Els.set(es, j, El{w, m})

# the newest version, when the first one is at p
def Olds.top(+r: Nat, us: List<&2, Old>, +p: Nat) -> Nat:
  match us:
    case Nil{}:
      p
    case Con{_, rest}:
      2n+Nat.add(r, Olds.top(r, rest, p))

def Olds.len(us: List<&2, Old>) -> Nat:
  match us:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Olds.len(rest)

def Pick(b: Bool, es: List<&2, El>, rest: Maybe<&2, List<&2, El>>) -> Maybe<&2, List<&2, El>>:
  match b:
    case True{}:
      Some{es}
    case False{}:
      rest

# the elements of the version at a
def Vers.at(+r: Nat, us: List<&2, Old>, +es: List<&2, El>, +p: Nat, +a: Nat) -> Maybe<&2, List<&2, El>>:
  match us:
    case Nil{}:
      Pick(Nat.is_eq(p, a), es, None{})
    case Con{+u, +rest}:
      Pick(Nat.is_eq(2n+Nat.add(r, Olds.top(r, rest, p)), a), es, Vers.at(r, rest, Els.undo(es, u), p, a))

# The words
# ---------

# the word at x
def At(ws: List<&2, Nt.Wd>, x: Nat) -> Nt.Wd:
  Maybe.default(&2, Nt.Wd, Nt.Wds.get(ws, x), Nt.Flat.word())

def Is(ws: List<&2, Nt.Wd>, x: Nat, w: Nt.Wd) -> Data:
  {At(ws, x) == w : Nt.Wd}

# the words ws from x on are w
def Row.in(w: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +x: Nat) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Sp.And(Is(ws, x, v), Row.in(rest, ws, 1n+x))

# the element j of the block at b, whose elements have r fields. The element n is the first version
def Block.first(+r: Nat, +n: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.mul(n, 1n+r), 2n+b)

# the words of a block of n elements
def Block.size(+r: Nat, +n: Nat) -> Nat:
  Nat.add(4n+r, Nat.add(Nat.mul(n, 2n+r), Nat.mul(n, 1n+r)))

# an element that a flat array can have
def Wd.is_scalar(+w: Nt.Wd) -> Bool:
  Nt.Wd.is_data(w) && (Sp.Wd.is_plain(w) && Bool.not(Sp.Wd.is_arr(w)))

def Row.fine(w: List<&2, Nt.Wd>) -> Data:
  match w:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Sp.And({Wd.is_scalar(v) == True{} : Bool}, Row.fine(rest))

# r scalars
def Row.is(+r: Nat, +w: List<&2, Nt.Wd>) -> Data:
  Sp.And({List.length(&2, Nt.Wd, w) == r : Nat}, Row.fine(w))

def Els.fine(+r: Nat, es: List<&2, El>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{w, _}, rest}:
      Sp.And(Row.is(r, w), Els.fine(r, rest))

def Olds.fine(+r: Nat, us: List<&2, Old>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Old{_, _, w}, rest}:
      Sp.And(Row.is(r, w), Olds.fine(r, rest))

# the elements es from the address a on
def Els.in(+r: Nat, es: List<&2, El>, +ws: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{w, m}, rest}:
      Sp.And(Is(ws, a, Nt.Wd.num{m}), Sp.And(Row.in(w, ws, 1n+a), Els.in(r, rest, ws, 1n+Nat.add(r, a))))

# the versions us of the block at b, whose first one is at p
def Olds.in(+t: Sh, us: List<&2, Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat) -> Data:
  match us:
    case Nil{}:
      Is(ws, p, Sh.wd(t, b))
    case Con{Old{_, m, w}, +rest}:
      +q = {2n+Nat.add(Sh.r(t), Olds.top(Sh.r(t), rest, p)) : Nat}
      Sp.And(Is(ws, q, Sh.wd(t, b)), Sp.And(Is(ws, 1n+q, Nt.Wd.num{m}), Sp.And(Row.in(w, ws, 2n+q), Olds.in(t, rest, ws, b, p))))

# all marks are p
def Els.marked(es: List<&2, El>, +p: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{_, m}, rest}:
      Sp.And({m == p : Nat}, Els.marked(rest, p))

# the marks name the versions
def Marks(+r: Nat, us: List<&2, Old>, +es: List<&2, El>, +p: Nat) -> Data:
  match us:
    case Nil{}:
      Els.marked(es, p)
    case Con{Old{+j, +m, +w}, +rest}:
      Sp.And(Hp.Ex(List<&2, Nt.Wd>, x => {Els.get(es, j) == Some{El{x, 2n+Nat.add(r, Olds.top(r, rest, p))}} : Maybe<&2, El>}), Marks(r, rest, Els.set(es, j, El{w, m}), p))

# how many elements and versions the block has
def Blk.fits(b: Blk) -> Data:
  match b:
    case Blk{+t, +k, +es, us}:
      Sp.And(Sh.fine(t), Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.Le(Olds.len(us), Nt.Flat.size(k)))))
    case Gap{_}:
      Unit

# the block x is at b
def Blk.in(x: Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match x:
    case Blk{+t, +k, +es, +us}:
      +n = Nt.Flat.size(k)
      +r = Sh.r(t)
      +p = Block.first(r, n, b)
      Sp.And(Is(ws, b, Nt.Wd.num{Olds.top(r, us, p)}), Sp.And(Is(ws, 1n+b, Nt.Wd.num{n}), Sp.And(Els.in(r, es, ws, 2n+b), Olds.in(t, us, ws, b, p))))
    case Gap{+n}:
      Sp.And(Is(ws, b, Nt.Wd.num{0n}), Is(ws, 1n+b, Nt.Wd.num{2n+n}))

def Blk.fine(x: Blk, +b: Nat) -> Data:
  match x:
    case Blk{+t, +k, +es, +us}:
      +r = Sh.r(t)
      Sp.And(Blk.fits(Blk{t, k, es, us}), Sp.And(Marks(r, us, es, Block.first(r, Nt.Flat.size(k), b)), Sp.And(Els.fine(r, es), Olds.fine(r, us))))
    case Gap{_}:
      Unit

def Blk.size(x: Blk) -> Nat:
  match x:
    case Blk{t, k, _, _}:
      Block.size(Sh.r(t), Nt.Flat.size(k))
    case Gap{n}:
      2n+n

# Directories
# -----------

# where the blocks ds end
def Dir.end(ds: List<&2, Blk>) -> Nat:
  match ds:
    case Nil{}:
      8n
    case Con{x, rest}:
      Nat.add(Blk.size(x), Dir.end(rest))

def Dir.in(ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      +b = Dir.end(rest)
      Sp.And(Sp.And(Blk.fine(x, b), Blk.in(x, ws, b)), Dir.in(rest, ws))

# ds has the block x at b
def Dir.has(ds: List<&2, Blk>, +b: Nat, +x: Blk) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{y, +rest}:
      Sp.Alt(Sp.And({Dir.end(rest) == b : Nat}, {y == x : Blk}), Dir.has(rest, b, x))

def Blk.sh(x: Blk) -> Sh:
  match x:
    case Blk{t, _, _, _}:
      t
    case Gap{_}:
      Sh.one()

def Blk.at(x: Blk, +b: Nat, +a: Nat) -> Maybe<&2, List<&2, El>>:
  match x:
    case Blk{+t, k, es, us}:
      Vers.at(Sh.r(t), us, es, Block.first(Sh.r(t), Nt.Flat.size(k), b), a)
    case Gap{_}:
      None{}

# the version at a has the elements es, of the shape t
def Dir.sees(+ds: List<&2, Blk>, +a: Nat, +t: Sh, +es: List<&2, El>) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Blk, x => Sp.And(Dir.has(ds, b, x), Sp.And({Blk.sh(x) == t : Sh}, {Blk.at(x, b, a) == Some{es} : Maybe<&2, List<&2, El>>}))))

# the end of the memory of arrays
def Flat.end(+f: Nt.Wd) -> Nat:
  Nat.mul(Nt.Flat.pages(f), Nt.Page.words())

# the word 0 says where the blocks ds end
def Ends.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And(Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, Blk>}), Is(ws, 0n, Nt.Wd.num{Dir.end(ds)}))

# the words 2 and 3 say where the gap is that new blocks use, or that there is none
def Gap.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.Alt(Sp.And(Is(ws, 2n, Nt.Wd.num{0n}), Is(ws, 3n, Nt.Wd.num{0n})),
    Hp.Ex(Nat, b => Hp.Ex(Nat, n => Sp.And(Dir.has(ds, b, Gap{n}), Sp.And(Is(ws, 2n, Nt.Wd.num{b}), Is(ws, 3n, Nt.Wd.num{2n+Nat.add(n, b)}))))))

def Num.at(+ws: List<&2, Nt.Wd>, +i: Nat) -> Data:
  Hp.Ex(Nat, n => Sp.And(Is(ws, i, Nt.Wd.num{n}), {Nt.Nat.fits(n) == True{} : Bool}))

def Rest.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(Gap.at(ds, ws), Sp.And(Num.at(ws, 4n), Sp.And(Num.at(ws, 5n), Num.at(ws, 6n))))

def Marks.at(+ds: List<&2, Blk>, +ws: List<&2, Nt.Wd>) -> Data:
  Sp.And(Ends.at(ds, ws), Rest.at(ds, ws))

# the word f is the memory of arrays with the blocks ds, of at most max pages
def Flat.is(+f: Nt.Wd, +ds: List<&2, Blk>, +max: Nat) -> Data:
  +ws = Nt.Flat.ws(f)
  +pages = Nt.Flat.pages(f)
  +end = Flat.end(f)
  Sp.And(Dir.in(ds, ws), Sp.And(Marks.at(ds, ws),
    Sp.And(Sp.Alt(Sp.And(Is(ws, 1n, Nt.Wd.num{0n}), {pages == 1n : Nat}), Is(ws, 1n, Nt.Wd.num{end})),
      Sp.And(Sp.Le(Dir.end(ds), end), Sp.And(Sp.Le(1n, pages), Sp.Le(pages, max))))))

# Growth
# ------

# y is x with some more versions: es and us are those of x, vs has the ones of y
def Olds.after(+es: List<&2, El>, +us: List<&2, Old>, vs: List<&2, Old>, +fs: List<&2, El>) -> Data:
  match vs:
    case Nil{}:
      Sp.And({es == fs : List<&2, El>}, {us == Nil{} : List<&2, Old>})
    case Con{+v, +rest}:
      Sp.Alt(Sp.And({es == fs : List<&2, El>}, {us == Con{v, rest} : List<&2, Old>}), Olds.after(es, us, rest, Els.undo(fs, v)))

def Blk.after(x: Blk, y: Blk) -> Data:
  match x y:
    case Blk{t, k, +es, +us} Blk{u, j, +fs, +vs}:
      Sp.And(Sp.And({t == u : Sh}, {k == j : Nat}), Olds.after(es, us, vs, fs))
    case Gap{n} Gap{m}:
      {n == m : Nat}
    case _ _:
      Empty

def Blks.after(ds: List<&2, Blk>, xs: List<&2, Blk>) -> Data:
  match ds xs:
    case Nil{} Nil{}:
      Unit
    case Con{x, rest} Con{y, more}:
      Sp.And(Blk.after(x, y), Blks.after(rest, more))
    case _ _:
      Empty

def Blk.is_gap(x: Blk) -> Bool:
  match x:
    case Blk{_, _, _, _}:
      False{}
    case Gap{_}:
      True{}

# xs has the block x at b, perhaps with some more versions
def Later(+x: Blk, +b: Nat, +xs: List<&2, Blk>) -> Data:
  Hp.Ex(Blk, y => Sp.And(Dir.has(xs, b, y), Blk.after(x, y)))

# xs has the versions of ds, and perhaps new blocks and versions
def Dir.after(ds: List<&2, Blk>, +xs: List<&2, Blk>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+x, +rest}:
      Sp.And(Sp.Alt({Blk.is_gap(x) == True{} : Bool}, Later(x, Dir.end(rest), xs)), Dir.after(rest, xs))

# Arrays
# ------

def El.wd(e: Maybe<&2, El>) -> List<&2, Nt.Wd>:
  match e:
    case Some{El{w, _}}:
      w
    case None{}:
      Nil{}

def Row.head(w: List<&2, Nt.Wd>) -> Nt.Wd:
  match w:
    case Con{v, _}:
      v
    case Nil{}:
      Nt.Wd.none{}

def Row.leaves(w: List<&2, Nt.Wd>) -> Sp.Tree:
  match w:
    case Con{v, rest}:
      Sp.Tree.con{Sp.Tree.leaf{v}, Row.leaves(rest)}
    case Nil{}:
      Sp.Tree.nil{}

def Row.tree(t: Sh, w: List<&2, Nt.Wd>) -> Sp.Tree:
  match t:
    case Sh{_, _, False{}}:
      Sp.Tree.leaf{Row.head(w)}
    case Sh{k, r, True{}}:
      Sp.Tree.cell{Nt.Cell.ctor{k, r}, True{}, Row.leaves(w)}

def Leaf.tree(x: Sp.Tree) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, Sp.Tree.con{x, Sp.Tree.nil{}}}

def Node.tree(x: Sp.Tree, y: Sp.Tree) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, Sp.Tree.con{x, Sp.Tree.con{y, Sp.Tree.nil{}}}}

# the tree of 2^k elements from the element s on
def Els.tree(+t: Sh, k: Nat, +s: Nat, +es: List<&2, El>) -> Sp.Tree:
  match k:
    case 0n:
      Leaf.tree(Row.tree(t, El.wd(Els.get(es, s))))
    case 1n+(+p):
      Node.tree(Els.tree(t, p, s, es), Els.tree(t, p, Nat.add(Nt.Flat.size(p), s), es))

# the word arr{a, s, k} stands for the tree z
def Arr(+ds: List<&2, Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(Sh, t => Hp.Ex(List<&2, El>, es => Sp.And(Dir.sees(ds, a, t, es), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s), Els.len(es)), Sp.And({Nt.Flat.is_at(k, s) == True{} : Bool}, {z == Els.tree(t, k, s, es) : Sp.Tree})))))

# y is the tree x, where flat arrays stand for some parts
def Rep(+ds: List<&2, Blk>, x: Sp.Tree, y: Sp.Tree) -> Data:
  match x y:
    case Sp.Tree.nil{} Sp.Tree.nil{}:
      Unit
    case Sp.Tree.con{x0, xs} Sp.Tree.con{y0, ys}:
      Sp.And(Rep(ds, x0, y0), Rep(ds, xs, ys))
    case Sp.Tree.leaf{v} Sp.Tree.leaf{w}:
      {v == w : Nt.Wd}
    case Sp.Tree.cell{t, d, xs} Sp.Tree.cell{u, e, ys}:
      Sp.And({t == u : Nt.Cell}, Sp.And({d == e : Bool}, Rep(ds, xs, ys)))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k}}:
      Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})
    case _ _:
      Empty
