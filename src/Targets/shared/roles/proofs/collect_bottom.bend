# roles: the bottom frame over a collection
# =========================================
#
# It is in no space, so what its word holds is in the words 2 and 3 alone. A collection of a role keeps these words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

def Head() -> Nt.Wd:
  Nt.Wd.hdr{2n, Nt.Fn.rt{Sl.Rt.done()}}

# the tree of no frames (Re.Frames.tree of rel.bend), and its word (Ts.Turn.frame of turn_spec.bend)
def Two(+x: Sp.Tree, +y: Sp.Tree) -> Sp.Tree:
  Sp.Tree.con{x, Sp.Tree.con{y, Sp.Tree.nil{}}}

def Trees() -> Sp.Tree:
  Two(Sp.Tree.leaf{Head()}, Sp.Tree.leaf{Nt.Wd.none{}})

def Frame() -> Sp.Tree:
  Sp.Tree.cell{Nt.Cell.frame{}, False{}, Trees()}

def Place() -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}}

def Words(+m: Ws()) -> Data:
  Sp.And({Nt.Mem.get(m, 2n) == Head() : Nt.Wd}, {Nt.Mem.get(m, 3n) == Nt.Wd.none{} : Nt.Wd})

# FACT: with these words the bottom frame is there, whatever the cells are
def make(+m: Ws(), +new: Spots(), +old: Spots(), h: Words(m)) -> Ah.Holds(Frame(), m, new, old, Place()):
  (+e0, +e1) = h
  Inl{Hk.cell.out(Nt.Cell.frame{}, False{}, Trees(), m, new, old, Rt.Bottom.frame(), False{},
    ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, 2n), Head(), e0) : {Nt.Op.size.of(Nt.Cell.frame{}, _) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}; {==} : {Nt.Op.size.of(Nt.Cell.frame{}, Nt.Mem.get(m, 2n)) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}), ({==},
      Inr{Inr{({==}, ({==}, ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m, 2n), Head(), e0), ({==}, (Equal.sym(Nt.Wd, Nt.Mem.get(m, 3n), Nt.Wd.none{}, e1), ({==}, Unit{})))))))}})))}

def four.old(+y: Rt.Layout, +fine: Sp.Layout.fine(y)) -> Sp.Le(4n, Rt.Layout.old(y)):
  K.le.trans(4n, Rt.Layout.start(y), Rt.Layout.old(y), Mj.fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))

# no cell is at 2
def is.nil(s: Spots()) -> Bool:
  match s:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def new.not(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, new: Spots(), +old: Spots(), fit: Sp.Regs.fit(y, r, new, old), g: Sp.Spots.has(new, 2n, 2n)) -> Empty:
  match r new fit g:
    case Sp.Regs{+hp, _, _, _, _, _, _, _} +new Inl{Tuple{_, Tuple{f, _}}} g:
      K.ff(Empty, K.le.trans(4n, Rt.Layout.start(y), 2n, Mj.fine.start(y, fine), Wr.has.start(new, Rt.Layout.start(y), hp, 2n, 2n, f, g)))
    case Sp.Regs{_, _, _, _, _, _, _, _} Nil{} Inr{_} g:
      g
    case Sp.Regs{_, _, _, _, _, _, _, _} Con{+c, +rest} Inr{Tuple{_, Tuple{e, _}}} _:
      K.ff(Empty, Equal.cong(Spots(), Bool, s => is.nil(s), Con{c, rest}, Nil{}, e))

def far.not(+old: Spots(), +lo: Nat, +hi: Nat, +b: Nat, +four: Sp.Le(4n, lo), h: Sp.Spots.aged(old, lo, hi, b), g: Sp.Spots.has(old, 2n, 2n)) -> Empty:
  K.ff(Empty, K.le.trans(4n, lo, 2n, four, L.fst(Sp.Le(lo, 2n), Sp.Le(4n, hi), Wr.aged.has(old, lo, hi, b, 2n, 2n, {==}, h, g))))

def old.not(+y: Rt.Layout, +fine: Sp.Layout.fine(y), r: Sp.Regs, -new: Spots(), +old: Spots(), fit: Sp.Regs.fit(y, r, new, old), g: Sp.Spots.has(old, 2n, 2n)) -> Empty:
  match r fit g:
    case Sp.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{f, _}}}}} g:
      far.not(old, Rt.Layout.old(y), top, Sp.Wd.place(from), four.old(y, fine), Wr.old.aged(from, to, old, Rt.Layout.old(y), top, f), g)
    case Sp.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{f, _}}}} g:
      far.not(old, Rt.Layout.old(y), hp, Sp.Wd.place(from), four.old(y, fine), Wr.old.aged(from, to, old, Rt.Layout.old(y), hp, f), g)

def cell.words(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +m: Ws(), +new: Spots(), +old: Spots(), +fit: Sp.Regs.fit(y, r, new, old), h: Sp.Holds(Sp.Tree.cell{Nt.Cell.frame{}, False{}, Trees()}, m, new, old, Place())) -> Words(m):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inl{Tuple{g, _}}}}}}:
      Empty.absurd(Words(m), new.not(y, fine, r, new, old, fit, g))
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{Inl{Tuple{g, _}}}}}}}:
      Empty.absurd(Words(m), old.not(y, fine, r, new, old, fit, g))
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{a, Tuple{_, Tuple{b, _}}}}}}}}}}}}:
      (Equal.sym(Nt.Wd, Head(), Nt.Mem.get(m, 2n), a), Equal.sym(Nt.Wd, Nt.Wd.none{}, Nt.Mem.get(m, 3n), b))

# no array stands for a part of it
def rep.two(+ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, ys: Sp.Tree, r: A.Rep(ds, Two(Sp.Tree.leaf{v}, Sp.Tree.leaf{w}), ys)) -> {ys == Two(Sp.Tree.leaf{v}, Sp.Tree.leaf{w}) : Sp.Tree}:
  match ys r:
    case Sp.Tree.con{+a, Sp.Tree.con{+b, Sp.Tree.nil{}}} Tuple{p, Tuple{q, _}}:
      %Equal.sym(Sp.Tree, a, Sp.Tree.leaf{v}, Ah.rep.leaf(ds, v, a, p)) : {Sp.Tree.con{_, Sp.Tree.con{b, Sp.Tree.nil{}}} == Two(Sp.Tree.leaf{v}, Sp.Tree.leaf{w}) : Sp.Tree}
      %Equal.sym(Sp.Tree, b, Sp.Tree.leaf{w}, Ah.rep.leaf(ds, w, b, q)) : {Sp.Tree.con{Sp.Tree.leaf{v}, Sp.Tree.con{_, Sp.Tree.nil{}}} == Two(Sp.Tree.leaf{v}, Sp.Tree.leaf{w}) : Sp.Tree}
      {==}
    case Sp.Tree.nil{} e:
      match e:
    case Sp.Tree.leaf{_} e:
      match e:
    case Sp.Tree.cell{_, _, _} e:
      match e:
    case Sp.Tree.con{_, Sp.Tree.nil{}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.con{_, Sp.Tree.con{_, _}}} Tuple{_, Tuple{_, e}}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.con{_, Sp.Tree.leaf{_}}} Tuple{_, Tuple{_, e}}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.con{_, Sp.Tree.cell{_, _, _}}} Tuple{_, Tuple{_, e}}:
      match e:

def words.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +m: Ws(), +new: Spots(), +old: Spots(), +fit: Sp.Regs.fit(y, r, new, old), h: Ah.Cell(Nt.Cell.frame{}, False{}, Trees(), m, new, old, Place())) -> Words(m):
  match h:
    case Inl{p}:
      cell.words(y, fine, r, m, new, old, fit, p)
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{rep, p}}}}}:
      cell.words(y, fine, r, m, new, old, fit, (%rep.two(ds, Head(), Nt.Wd.none{}, ys, rep) : Sp.Holds(Sp.Tree.cell{Nt.Cell.frame{}, False{}, _}, m, new, old, Place()); p))

# FACT: and it has these words
def words(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +r: Sp.Regs, +m: Ws(), +new: Spots(), +old: Spots(), +fit: Sp.Regs.fit(y, r, new, old), h: Ah.Holds(Frame(), m, new, old, Place())) -> Words(m):
  words.of(y, fine, r, m, new, old, fit, Ah.solid(Nt.Cell.frame{}, False{}, Trees(), m, new, old, Place(), {==}, h))
