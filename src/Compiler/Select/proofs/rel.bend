# Selection: what the words of a run stand for
# ============================================
#
# A word holds a tree (gc_spec.bend: Holds), and each value and each stack of frames of
# Flow has one tree. The runs meet where a function is called: there, the words that it gets
# hold the trees of Flow's values and frames.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./terms.bend as Te
import ../../../Shared/proofs/kit.bend as Ki

# Trees
# -----

# the words xs of a cell of the kind t; d: it is Data
def Cell.tree(t: Nt.Cell, d: Bool, xs: Gc.Tree) -> Gc.Tree:
  Gc.Tree.cell{t, d, xs}

def Pair.trees(x: Gc.Tree, y: Gc.Tree) -> Gc.Tree:
  Gc.Tree.con{x, Gc.Tree.con{y, Gc.Tree.nil{}}}

# a constructor k of the n values with the trees xs
def Ctor.tree(n: Nat, k: List<&2, Word(8n)>, d: Bool, xs: Gc.Tree) -> Gc.Tree:
  match n:
    case 0n:
      Gc.Tree.leaf{Nt.Wd.ctor{k}}
    case 1n+p:
      Cell.tree(Nt.Cell.ctor{k, 1n+p}, d, xs)

# a function or a thunk of the code f that captured the n values with the trees xs; w: the
# word for no values
def Held.tree(n: Nat, w: Nt.Wd, t: Nt.Cell, f: Nt.Fn, xs: Gc.Tree) -> Gc.Tree:
  match n:
    case 0n:
      Gc.Tree.leaf{w}
    case 1n+p:
      Cell.tree(t, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+p, f}}, xs})

# a list of the value with the tree x and the list b, whose tree is y: a list of one
# value is this value
def List.tree(b: Fl.Val, x: Gc.Tree, y: Gc.Tree) -> Gc.Tree:
  match b:
    case Fl.Val.nil{}:
      x
    case _:
      Cell.tree(Nt.Cell.con{}, False{}, Pair.trees(x, y))

# the tree of the value v; in: the list of those of the values of the list v
def Val.tree(v: Fl.Val, in: Bool) -> Gc.Tree:
  match v in:
    case Fl.Val.con{a, b} True{}:
      Gc.Tree.con{Val.tree(a, False{}), Val.tree(b, in)}
    case Fl.Val.nil{} True{}:
      Gc.Tree.nil{}
    case Fl.Val.con{a, +b} False{}:
      List.tree(b, Val.tree(a, in), Val.tree(b, in))
    case Fl.Val.tup{+q, +a, +b} _:
      Cell.tree(Nt.Cell.pair{q}, Fl.Val.is_data(v), Pair.trees(Val.tree(a, False{}), Val.tree(b, False{})))
    case Fl.Val.ctor{+k, +vs} _:
      Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(v), Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      Held.tree(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Val.tree(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      Held.tree(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Val.tree(vs, True{}))
    case v0 _:
      Gc.Tree.leaf{Sl.Wd.of(v0)}

def tree.con(a: Fl.Val, b: Fl.Val) -> Gc.Tree:
  Val.tree(Fl.Val.con{a, b}, True{})


def count.tree(vs: Fl.Val) -> Nat:
  Gc.Tree.count(Val.tree(vs, True{}))


def words.tree(vs1: Fl.Val) -> Nat:
  Gc.Tree.words(Val.tree(vs1, True{}))

def add.length(+vs1: Fl.Val) -> Nat:
  Nat.add(Fl.Val.length(vs1), Nat.add(Fl.Val.length(vs1), words.tree(vs1)))


def tree.exp(n3: Nat, +f1: Nt.Fn, vs1: Fl.Val) -> Gc.Tree:
  Held.tree(n3, Nt.Wd.exp{f1}, Nt.Cell.exp{}, f1, Val.tree(vs1, True{}))


def tree.fun(n2: Nat, +f1: Nt.Fn, vs1: Fl.Val) -> Gc.Tree:
  Held.tree(n2, Nt.Wd.fun{f1}, Nt.Cell.fun{}, f1, Val.tree(vs1, True{}))


def tree.is_data(n: Nat, k0: List<&2, Word(8n)>, u: Fl.Val, vs0: Fl.Val) -> Gc.Tree:
  Ctor.tree(n, k0, Fl.Val.is_data(u), Val.tree(vs0, True{}))


# the tree of the value v
def Tree.of(v: Fl.Val) -> Gc.Tree:
  Val.tree(v, False{})

def words.of(vs1: Fl.Val) -> Nat:
  Gc.Tree.words(Tree.of(Fl.Val.chain(vs1)))


def trees.of(a0: Fl.Val, b0: Fl.Val) -> Gc.Tree:
  Pair.trees(Tree.of(a0), Tree.of(b0))


# the frames fs, the first one on top. At the bottom is the one that ends the turn
def Frames.tree(fs: List<&2, Fl.Frame>) -> Gc.Tree:
  match fs:
    case Nil{}:
      Cell.tree(Nt.Cell.frame{}, False{}, Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}))
    case Con{Fl.Frame{f, +vs}, rest}:
      Cell.tree(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Frames.tree(rest), Val.tree(vs, True{})}})

def words.tree2(fs: List<&2, Fl.Frame>) -> Nat:
  Gc.Tree.words(Frames.tree(fs))


# Blocks
# ------

def Trees.append(xs: Gc.Tree, ys: Gc.Tree) -> Gc.Tree:
  match xs:
    case Gc.Tree.con{x, rest}:
      Gc.Tree.con{x, Trees.append(rest, ys)}
    case _:
      ys

# the words after the argument of a function: a dead one comes with one word more
def Flag.trees(d: Bool, k: Gc.Tree) -> Gc.Tree:
  match d:
    case False{}:
      Gc.Tree.con{k, Gc.Tree.nil{}}
    case True{}:
      Pair.trees(k, Gc.Tree.leaf{Nt.Wd.nil{}})

# the trees of the words that the function of the block f is called with, which gets the
# values vs in the way w, on the frames fs
def Block.trees(w: Fl.Way, +f: Nt.Fn, vs: Fl.Val, +fs: List<&2, Fl.Frame>) -> Gc.Tree:
  match w vs:
    case Fl.Way.run{} vs0:
      Trees.append(Val.tree(vs0, True{}), Gc.Tree.con{Frames.tree(fs), Gc.Tree.nil{}})
    case Fl.Way.fun{d} Fl.Val.con{x, cs}:
      Gc.Tree.con{Tree.of(Fl.Val.fun{f, cs}), Gc.Tree.con{Tree.of(x), Flag.trees(d, Frames.tree(fs))}}
    case Fl.Way.exp{} vs0:
      Pair.trees(Tree.of(Fl.Val.exp{f, vs0}), Frames.tree(fs))
    case Fl.Way.frame{} Fl.Val.con{v, hs}:
      Pair.trees(Tree.of(v), Frames.tree(Con{Fl.Frame{f, hs}, fs}))
    case _ _:
      Gc.Tree.nil{}

# Values
# ------

# where a value stands
type Place is Data:
  Place.value{}
  # the list of the values that a code captured, or of an environment: any values
  Place.held{}
  # the list of the fields of a constructor: values of terms
  Place.fields{}

# v is what the checked steps of Flow make: the entries of a list, the components of a pair
# and the fields of a constructor are values of terms, the numbers fit, and a constructor
# has less than 16 fields
def Val.is_good(v: Fl.Val, p: Place) -> Bool:
  match v p:
    case Fl.Val.con{+a, b} Place.value{}:
      Fl.Val.is_term(a) && Val.is_good(a, p) && Val.is_good(b, p)
    case Fl.Val.con{a, b} Place.held{}:
      Val.is_good(a, Place.value{}) && Val.is_good(b, p)
    case Fl.Val.con{+a, b} Place.fields{}:
      Fl.Val.is_term(a) && Val.is_good(a, Place.value{}) && Val.is_good(b, p)
    case Fl.Val.nil{} _:
      True{}
    case _ Place.held{}:
      False{}
    case _ Place.fields{}:
      False{}
    case Fl.Val.tup{_, +a, +b} _:
      Fl.Val.is_term(a) && Fl.Val.is_term(b) && Val.is_good(a, Place.value{}) && Val.is_good(b, Place.value{})
    case Fl.Val.ctor{_, +vs} _:
      Te.is_lt.of2(vs) && Val.is_good(vs, Place.fields{})
    case Fl.Val.nat{n} _:
      Nt.Nat.fits(n)
    case Fl.Val.word{n, _} _:
      Nat.is_le(n, 32n)
    case Fl.Val.fun{_, vs} _:
      Val.is_good(vs, Place.held{})
    case Fl.Val.exp{_, vs} _:
      Val.is_good(vs, Place.held{})
    case _ _:
      True{}

def is_good.con(c: Fl.Val) -> Bool:
  Val.is_good(Fl.Val.con{c, Fl.Val.nil{}}, Place.fields{})


def is_good.held(vs: Fl.Val) -> Bool:
  Val.is_good(vs, Place.held{})


def is_good.fields(vs1: Fl.Val) -> Bool:
  Val.is_good(vs1, Place.fields{})


def is_good.value(v: Fl.Val) -> Bool:
  Val.is_good(v, Place.value{})

def Yes.is_term(-a: Fl.Val) -> Data:
  Ki.Yes(Fl.Val.is_term(a) && is_good.value(a))


def Frames.are_good(fs: List<&2, Fl.Frame>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Fl.Frame{_, vs}, rest}:
      Val.is_good(vs, Place.held{}) && Frames.are_good(rest)
