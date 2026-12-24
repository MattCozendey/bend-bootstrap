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

# an element, and the address of the version that put it there
type El is Data:
  El{w: Nt.Wd, m: Nat}

# a version: it replaced the element j, which was w with the mark m
type Old is Data:
  Old{j: Nat, m: Nat, w: Nt.Wd}

# 2^k elements, and the versions after the first one, the newest one first
type Blk is Data:
  Blk{k: Nat, es: List<&2, El>, us: List<&2, Old>}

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
def Olds.top(us: List<&2, Old>, +p: Nat) -> Nat:
  match us:
    case Nil{}:
      p
    case Con{_, rest}:
      3n+Olds.top(rest, p)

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
def Vers.at(us: List<&2, Old>, +es: List<&2, El>, +p: Nat, +a: Nat) -> Maybe<&2, List<&2, El>>:
  match us:
    case Nil{}:
      Pick(Nat.is_eq(p, a), es, None{})
    case Con{+u, +rest}:
      Pick(Nat.is_eq(3n+Olds.top(rest, p), a), es, Vers.at(rest, Els.undo(es, u), p, a))

# The words
# ---------

# the word at x
def At(ws: List<&2, Nt.Wd>, x: Nat) -> Nt.Wd:
  Maybe.default(&2, Nt.Wd, Nt.Wds.get(ws, x), Nt.Flat.word())

def Is(ws: List<&2, Nt.Wd>, x: Nat, w: Nt.Wd) -> Data:
  {At(ws, x) == w : Nt.Wd}

# the first version of the block at b of n elements
def Block.first(+n: Nat, +b: Nat) -> Nat:
  Nat.add(n, Nat.add(n, 2n+b))

# the words of a block of n elements
def Block.size(+n: Nat) -> Nat:
  5n+Nat.mul(5n, n)

def Wd.is_arr(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.arr{_, _, _}:
      True{}
    case _:
      False{}

# an element that a flat array can have
def Wd.is_scalar(+w: Nt.Wd) -> Bool:
  Nt.Wd.is_data(w) && (Sp.Wd.is_plain(w) && Bool.not(Wd.is_arr(w)))

def Els.fine(es: List<&2, El>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{w, _}, rest}:
      Sp.And({Wd.is_scalar(w) == True{} : Bool}, Els.fine(rest))

def Olds.fine(us: List<&2, Old>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{Old{_, _, w}, rest}:
      Sp.And({Wd.is_scalar(w) == True{} : Bool}, Olds.fine(rest))

# the elements es from the address a on
def Els.in(es: List<&2, El>, +ws: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{w, m}, rest}:
      Sp.And(Is(ws, a, w), Sp.And(Is(ws, 1n+a, Nt.Wd.num{m}), Els.in(rest, ws, 2n+a)))

# the versions us of the block at b, whose first one is at p
def Olds.in(us: List<&2, Old>, +ws: List<&2, Nt.Wd>, +b: Nat, +p: Nat) -> Data:
  match us:
    case Nil{}:
      Is(ws, p, Nt.Wd.num{b})
    case Con{Old{_, m, w}, +rest}:
      +q = {3n+Olds.top(rest, p) : Nat}
      Sp.And(Is(ws, q, Nt.Wd.num{b}), Sp.And(Is(ws, 1n+q, Nt.Wd.num{m}), Sp.And(Is(ws, 2n+q, w), Olds.in(rest, ws, b, p))))

# all marks are p
def Els.marked(es: List<&2, El>, +p: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{El{_, m}, rest}:
      Sp.And({m == p : Nat}, Els.marked(rest, p))

# the marks name the versions
def Marks(us: List<&2, Old>, +es: List<&2, El>, +p: Nat) -> Data:
  match us:
    case Nil{}:
      Els.marked(es, p)
    case Con{Old{+j, +m, +w}, +rest}:
      Sp.And(Hp.Ex(Nt.Wd, x => {Els.get(es, j) == Some{El{x, 3n+Olds.top(rest, p)}} : Maybe<&2, El>}), Marks(rest, Els.set(es, j, El{w, m}), p))

# how many elements and versions the block has
def Blk.fits(b: Blk) -> Data:
  match b:
    case Blk{+k, +es, us}:
      Sp.And(Sp.Le(k, Nt.Flat.depth()), Sp.And({Els.len(es) == Nt.Flat.size(k) : Nat}, Sp.Le(Olds.len(us), Nt.Flat.size(k))))

# the block x is at b
def Blk.in(x: Blk, +ws: List<&2, Nt.Wd>, +b: Nat) -> Data:
  match x:
    case Blk{+k, +es, +us}:
      +n = Nt.Flat.size(k)
      +p = Block.first(n, b)
      Sp.And(Is(ws, b, Nt.Wd.num{Olds.top(us, p)}), Sp.And(Is(ws, 1n+b, Nt.Wd.num{n}), Sp.And(Els.in(es, ws, 2n+b), Olds.in(us, ws, b, p))))

def Blk.fine(x: Blk, +b: Nat) -> Data:
  match x:
    case Blk{+k, +es, +us}:
      Sp.And(Blk.fits(Blk{k, es, us}), Sp.And(Marks(us, es, Block.first(Nt.Flat.size(k), b)), Sp.And(Els.fine(es), Olds.fine(us))))

def Blk.size(x: Blk) -> Nat:
  match x:
    case Blk{k, _, _}:
      Block.size(Nt.Flat.size(k))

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

def Blk.at(x: Blk, +b: Nat, +a: Nat) -> Maybe<&2, List<&2, El>>:
  match x:
    case Blk{k, es, us}:
      Vers.at(us, es, Block.first(Nt.Flat.size(k), b), a)

# the version at a has the elements es
def Dir.sees(+ds: List<&2, Blk>, +a: Nat, +es: List<&2, El>) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Blk, x => Sp.And(Dir.has(ds, b, x), {Blk.at(x, b, a) == Some{es} : Maybe<&2, List<&2, El>>})))

# the end of the memory of arrays
def Flat.end(+f: Nt.Wd) -> Nat:
  Nat.mul(Nt.Flat.pages(f), Nt.Page.words())

# the word f is the memory of arrays with the blocks ds, of at most max pages
def Flat.is(+f: Nt.Wd, +ds: List<&2, Blk>, +max: Nat) -> Data:
  +ws = Nt.Flat.ws(f)
  +pages = Nt.Flat.pages(f)
  +end = Flat.end(f)
  Sp.And(Dir.in(ds, ws), Sp.And(Sp.Alt(Sp.And(Is(ws, 0n, Nt.Wd.num{0n}), {ds == Nil{} : List<&2, Blk>}), Is(ws, 0n, Nt.Wd.num{Dir.end(ds)})),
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
    case Blk{k, +es, +us} Blk{j, +fs, +vs}:
      Sp.And({k == j : Nat}, Olds.after(es, us, vs, fs))

def Blks.after(ds: List<&2, Blk>, xs: List<&2, Blk>) -> Data:
  match ds xs:
    case Nil{} Nil{}:
      Unit
    case Con{x, rest} Con{y, more}:
      Sp.And(Blk.after(x, y), Blks.after(rest, more))
    case _ _:
      Empty

# xs has the versions of ds, and perhaps new blocks and versions
def Dir.after(+ds: List<&2, Blk>, xs: List<&2, Blk>) -> Data:
  match xs:
    case Nil{}:
      Blks.after(ds, Nil{})
    case Con{+x, +rest}:
      Sp.Alt(Blks.after(ds, Con{x, rest}), Dir.after(ds, rest))

# Arrays
# ------

def El.wd(e: Maybe<&2, El>) -> Nt.Wd:
  match e:
    case Some{El{w, _}}:
      w
    case None{}:
      Nt.Wd.none{}

def Leaf.tree(w: Nt.Wd) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.leaf(), 1n}, True{}, Sp.Tree.con{Sp.Tree.leaf{w}, Sp.Tree.nil{}}}

def Node.tree(x: Sp.Tree, y: Sp.Tree) -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.ctor{Sl.Name.node(), 2n}, True{}, Sp.Tree.con{x, Sp.Tree.con{y, Sp.Tree.nil{}}}}

# the tree of 2^k elements from the element s on
def Els.tree(k: Nat, +s: Nat, +es: List<&2, El>) -> Sp.Tree:
  match k:
    case 0n:
      Leaf.tree(El.wd(Els.get(es, s)))
    case 1n+(+p):
      Node.tree(Els.tree(p, s, es), Els.tree(p, Nat.add(Nt.Flat.size(p), s), es))

# the word arr{a, s, k} stands for the tree z
def Arr(+ds: List<&2, Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree) -> Data:
  Hp.Ex(List<&2, El>, es => Sp.And(Dir.sees(ds, a, es), Sp.And(Sp.Le(Nat.add(Nt.Flat.size(k), s), Els.len(es)), Sp.And({Nt.Flat.is_at(k, s) == True{} : Bool}, {z == Els.tree(k, s, es) : Sp.Tree}))))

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
