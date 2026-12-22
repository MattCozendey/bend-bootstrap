# Selection: what the words of a run stand for
# ============================================
#
# A word holds a tree (gc_spec.bend: Holds), and each value and each stack of frames of
# Flow has one tree. The runs meet where a block starts: there, the words that its function
# is called with hold the trees of the block's values and frames.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc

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
      Gc.Tree.con{Val.tree(a, False{}), Val.tree(b, True{})}
    case Fl.Val.nil{} True{}:
      Gc.Tree.nil{}
    case Fl.Val.con{a, +b} False{}:
      List.tree(b, Val.tree(a, False{}), Val.tree(b, False{}))
    case Fl.Val.tup{+q, +a, +b} _:
      Cell.tree(Nt.Cell.pair{q}, Fl.Val.is_data(Fl.Val.tup{q, a, b}), Pair.trees(Val.tree(a, False{}), Val.tree(b, False{})))
    case Fl.Val.ctor{+k, +vs} _:
      Ctor.tree(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      Held.tree(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Val.tree(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      Held.tree(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Val.tree(vs, True{}))
    case v0 _:
      Gc.Tree.leaf{Sl.Wd.of(v0)}

# the frames fs, the first one on top. At the bottom is the one that ends the turn
def Frames.tree(fs: List<&2, Fl.Frame>) -> Gc.Tree:
  match fs:
    case Nil{}:
      Cell.tree(Nt.Cell.frame{}, False{}, Pair.trees(Gc.Tree.leaf{Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}}, Gc.Tree.leaf{Nt.Wd.none{}}))
    case Con{Fl.Frame{f, +vs}, rest}:
      Cell.tree(Nt.Cell.frame{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(vs), f}}, Gc.Tree.con{Frames.tree(rest), Val.tree(vs, True{})}})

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
      Gc.Tree.con{Val.tree(Fl.Val.fun{f, cs}, False{}), Gc.Tree.con{Val.tree(x, False{}), Flag.trees(d, Frames.tree(fs))}}
    case Fl.Way.exp{} vs0:
      Pair.trees(Val.tree(Fl.Val.exp{f, vs0}, False{}), Frames.tree(fs))
    case Fl.Way.frame{} Fl.Val.con{v, hs}:
      Pair.trees(Val.tree(v, False{}), Frames.tree(Con{Fl.Frame{f, hs}, fs}))
    case _ _:
      Gc.Tree.nil{}

# Values
# ------

# v is what the checked steps of Flow make: the entries of a list, the components of a pair
# and the fields of a constructor are values of terms, the numbers fit, and a constructor
# has less than 16 fields. in: v is a list of values that a code captured, which can be
# any values
def Val.is_good(v: Fl.Val, in: Bool) -> Bool:
  match v in:
    case Fl.Val.con{+a, b} False{}:
      Fl.Val.is_term(a) && Val.is_good(a, False{}) && Val.is_good(b, False{})
    case Fl.Val.con{a, b} True{}:
      Val.is_good(a, False{}) && Val.is_good(b, True{})
    case Fl.Val.tup{_, +a, +b} _:
      Fl.Val.is_term(a) && Fl.Val.is_term(b) && Val.is_good(a, False{}) && Val.is_good(b, False{})
    case Fl.Val.ctor{_, +vs} _:
      Nat.is_lt(Fl.Val.length(vs), 16n) && Val.is_good(vs, False{})
    case Fl.Val.nat{n} _:
      Nt.Nat.fits(n)
    case Fl.Val.word{n, _} _:
      Nat.is_le(n, 32n)
    case Fl.Val.fun{_, vs} _:
      Val.is_good(vs, True{})
    case Fl.Val.exp{_, vs} _:
      Val.is_good(vs, True{})
    case _ _:
      True{}
