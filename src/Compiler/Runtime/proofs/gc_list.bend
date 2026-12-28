# collector: lists of trees
# =========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp

def Tree.app(xs: Sp.Tree, ys: Sp.Tree) -> Sp.Tree:
  match xs:
    case Sp.Tree.con{x, rest}:
      Sp.Tree.con{x, Tree.app(rest, ys)}
    case Sp.Tree.nil{}:
      ys
    case Sp.Tree.leaf{_}:
      ys
    case Sp.Tree.cell{_, _, _}:
      ys

def count.app(xs: Sp.Tree, +ys: Sp.Tree) -> {Sp.Tree.count(Tree.app(xs, ys)) == Nat.add(Sp.Tree.count(xs), Sp.Tree.count(ys)) : Nat}:
  match xs:
    case Sp.Tree.con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(Tree.app(rest, ys)), Nat.add(Sp.Tree.count(rest), Sp.Tree.count(ys)), count.app(rest, ys))
    case Sp.Tree.nil{}:
      {==}
    case Sp.Tree.leaf{_}:
      {==}
    case Sp.Tree.cell{_, _, _}:
      {==}

# the words of the cells of two lists; xs is a list since words hold it
def words.app(xs: Sp.Tree, +ys: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Sp.Holds.list(xs, m, new, old, a)) ->
  {Sp.Tree.words(Tree.app(xs, ys)) == Nat.add(Sp.Tree.words(xs), Sp.Tree.words(ys)) : Nat}:
  match xs h:
    case Sp.Tree.con{+x, +rest} Tuple{_, t}:
      Equal.trans(Nat, Nat.add(Sp.Tree.words(x), Sp.Tree.words(Tree.app(rest, ys))), Nat.add(Sp.Tree.words(x), Nat.add(Sp.Tree.words(rest), Sp.Tree.words(ys))), Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(rest)), Sp.Tree.words(ys)),
        Equal.cong(Nat, Nat, n => Nat.add(Sp.Tree.words(x), n), Sp.Tree.words(Tree.app(rest, ys)), Nat.add(Sp.Tree.words(rest), Sp.Tree.words(ys)), words.app(rest, ys, m, new, old, 1n+a, t)),
        Equal.sym(Nat, Nat.add(Nat.add(Sp.Tree.words(x), Sp.Tree.words(rest)), Sp.Tree.words(ys)), Nat.add(Sp.Tree.words(x), Nat.add(Sp.Tree.words(rest), Sp.Tree.words(ys))), K.add.assoc(Sp.Tree.words(x), Sp.Tree.words(rest), Sp.Tree.words(ys))))
    case Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:

# a list, and the next one past it
def holds.app(xs: Sp.Tree, +ys: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +b: Nat, +e: {Nat.add(Sp.Tree.count(xs), a) == b : Nat}, h: Sp.Holds.list(xs, m, new, old, a), g: Sp.Holds.list(ys, m, new, old, b)) ->
  Sp.Holds.list(Tree.app(xs, ys), m, new, old, a):
  match xs h:
    case Sp.Tree.con{+x, +rest} Tuple{w, t}:
      (w, holds.app(rest, ys, m, new, old, 1n+a, b, Equal.trans(Nat, Nat.add(Sp.Tree.count(rest), 1n+a), 1n+Nat.add(Sp.Tree.count(rest), a), b, K.add.succ(Sp.Tree.count(rest), a), e), t, g))
    case Sp.Tree.nil{} _:
      %Equal.sym(Nat, a, b, e) : Sp.Holds.list(ys, m, new, old, _)
      g
    case Sp.Tree.leaf{_} t:
      match t:
    case Sp.Tree.cell{_, _, _} t:
      match t:

def len.words(k: Nat, +m: List<&2, Nt.Wd>, +a: Nat) -> {List.length(&2, Nt.Wd, Hp.Mem.words(k, m, a)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, Hp.Mem.words(p, m, 1n+a)), p, len.words(p, m, 1n+a))

# words that were copied to a place
def words.put(+k: Nat, +m: List<&2, Nt.Wd>, +a: Nat, +n: List<&2, Nt.Wd>, +b: Nat) -> {Hp.Mem.words(k, Nt.Mem.put(Hp.Mem.words(k, m, a), n, b), b) == Hp.Mem.words(k, m, a) : List<&2, Nt.Wd>}:
  +ws = Hp.Mem.words(k, m, a)
  %len.words(k, m, a) : {Hp.Mem.words(_, Nt.Mem.put(ws, n, b), b) == ws : List<&2, Nt.Wd>}
  Hp.put.words(ws, n, b)

# a list whose words are now at b in n
def list.put(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +b: Nat, keeps: Hp.Keeps(m, new, old, n, new2, old2),
  same: {Hp.Mem.words(Sp.Tree.count(xs), n, b) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : List<&2, Nt.Wd>}, h: Sp.Holds.list(xs, m, new, old, a)) -> Sp.Holds.list(xs, n, new2, old2, b):
  Hp.holds.words(xs, n, new2, old2, b, (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(Sp.Tree.count(xs), n, b), Hp.Mem.words(Sp.Tree.count(xs), m, a), same) : Sp.Holds.all(xs, n, new2, old2, _);
    Hp.keep.all(xs, m, new, old, n, new2, old2, keeps, Hp.Mem.words(Sp.Tree.count(xs), m, a), Hp.words.hold(xs, m, new, old, a, h)) : Sp.Holds.all(xs, n, new2, old2, Hp.Mem.words(Sp.Tree.count(xs), n, b))))
