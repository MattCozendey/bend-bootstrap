# One cell of a lane that is known by its address
# ===============================================
#
# What a word holds says which tree is there, and not at which cell. For the frames that wait at the start of a function the machine compares pointers, so here is one frame that is known by its word: in each tree that the
# memory holds, a frame with dp others below it is the word wb. At.keep: it stays so while the cells stay. The bottom frame is a frame too, so there are as many frames as Frames.tree has cells.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_keep.bend as Kp
import ./gc_sim.bend as Sm
import ./lane_shown.bend as Sh
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

def is_frame(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      True{}
    case _:
      False{}

def More(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      1n+n
    case False{}:
      0n

# how many frames the tree z is, with those below it: the second word of a frame is the next one
def Depth(z: Sp.Tree) -> Nat:
  match z:
    case Sp.Tree.cell{t, _, xs}:
      More(is_frame(t), Depth(xs))
    case Sp.Tree.con{_, Sp.Tree.con{k, _}}:
      Depth(k)
    case _:
      0n

def If(b: Bool, +w: Nt.Wd, +wb: Nt.Wd) -> Data:
  match b:
    case True{}:
      {w == wb : Nt.Wd}
    case False{}:
      Unit

# each frame of the tree x at p with dp others below it is the word wb
def At(x: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), p: Sp.At) -> Data:
  match x p:
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w}:
      Sp.And(If(Nat.is_eq(1n+dp, Depth(Sp.Tree.cell{t, d, xs})), w, wb), At(xs, dp, wb, m, Sp.At.list{Sm.ptr.adr(w)}))
    case Sp.Tree.con{x0, xs} Sp.At.list{+a}:
      Sp.And(At(x0, dp, wb, m, Sp.At.word{Nt.Mem.get(m, a)}), At(xs, dp, wb, m, Sp.At.list{1n+a}))
    case _ _:
      Unit

def All(xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), ws: Words()) -> Data:
  match xs ws:
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(At(x, dp, wb, m, Sp.At.word{w}), All(rest, dp, wb, m, more))
    case _ _:
      Unit

# What stays
# ----------

def Kept(+xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +n: Words(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+new2: Spots() -> @+old2: Spots() -> Hp.Keeps(m, new, old, n, new2, old2) ->
    @+a: Nat -> Kp.Same(xs, m, n, Sp.At.list{a}) -> Sh.Sees.at(xs, m, new, old, ks, Sp.At.list{a}) -> At(xs, dp, wb, m, Sp.At.list{a}) -> At(xs, dp, wb, n, Sp.At.list{a})

# the words of a bottom frame are no cells
def leaves(xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +n: Words(), +a: Nat, h: Sp.Holds.leaves(xs, m, a)) -> At(xs, dp, wb, n, Sp.At.list{a}):
  match xs h:
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.con{Sp.Tree.leaf{_}, +rest} Tuple{_, Tuple{_, r}}:
      (Unit{}, leaves(rest, dp, wb, m, n, 1n+a, r))
    case Sp.Tree.con{Sp.Tree.nil{}, _} e:
      match e:
    case Sp.Tree.con{Sp.Tree.con{_, _}, _} e:
      match e:
    case Sp.Tree.con{Sp.Tree.cell{_, _, _}, _} e:
      match e:
    case Sp.Tree.leaf{_} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} _:
      Unit{}

def cell.where(+t: Nt.Cell, +xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +a: Nat,
  wh: Sh.Where(t, xs, m, new, old, ks, a), +ka: At(xs, dp, wb, m, Sp.At.list{a}), ih: Kept(xs, dp, wb, m, n, ks)) -> At(xs, dp, wb, n, Sp.At.list{a}):
  match keeps wh:
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inl{Tuple{+has, sees}}:
      ih(new)(old)(new2)(old2)((sn, (so, (mn, (mo, sb)))))(a)(Kp.same.at(new, m, n, a, Sp.Tree.count(xs), sn, has))(sees)(ka)
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inr{Inl{Tuple{+has, sees}}}:
      ih(Nil{})(Sp.Spots.gen(old, a))(Nil{})(Sp.Spots.gen(old2, a))((Unit{}, (Kp.same.gen(old, a, m, n, so), (Kp.more.refl(Nil{}), (Kp.more.gen(old, old2, mo, a), sb)))))(a)(Kp.same.at(old, m, n, a, Sp.Tree.count(xs), so, has))(sees)(ka)
    case Tuple{+sn, Tuple{+so, Tuple{+mn, Tuple{+mo, +sb}}}} Inr{Inr{Inl{Tuple{+has, Tuple{_, sees}}}}}:
      ih(Nil{})(Nil{})(Nil{})(Nil{})((Unit{}, (Unit{}, (Kp.more.refl(Nil{}), (Kp.more.refl(Nil{}), sb)))))(a)(Kp.same.at(ks, m, n, a, Sp.Tree.count(xs), ss, has))(sees)(ka)
    case _ Inr{Inr{Inr{Tuple{_, Tuple{_, Tuple{_, lv}}}}}}:
      leaves(xs, dp, wb, m, n, a, lv)

def cell.keep(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd,
  c: Sh.Cell.of(t, d, xs, m, new, old, ks, w), +kids: At(xs, dp, wb, m, Sp.At.list{Sm.ptr.adr(w)}), ih: Kept(xs, dp, wb, m, n, ks)) -> At(xs, dp, wb, n, Sp.At.list{Sm.ptr.adr(w)}):
  (+a, (+o, (+e, (_, (_, wh))))) = c
  +ea = {Equal.cong(Nt.Wd, Nat, v => Sm.ptr.adr(v), w, Nt.Wd.ptr{t, d, a, o}, e) : {Sm.ptr.adr(w) == a : Nat}}
  +ka = {(%ea : At(xs, dp, wb, m, Sp.At.list{_}); kids) : At(xs, dp, wb, m, Sp.At.list{a})}
  %Equal.sym(Nat, Sm.ptr.adr(w), a, ea) : At(xs, dp, wb, n, Sp.At.list{_})
  cell.where(t, xs, dp, wb, m, new, old, ks, n, new2, old2, keeps, ss, a, wh, ka, ih)

# FACT
def keep(x: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), +keeps: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), p: Sp.At, same: Kp.Same(x, m, n, p),
  h: Sh.Sees.at(x, m, new, old, ks, p), k: At(x, dp, wb, m, p)) -> At(x, dp, wb, n, p):
  match x p same h k:
    case Sp.Tree.leaf{_} _ _ _ _:
      Unit{}
    case Sp.Tree.nil{} _ _ _ _:
      Unit{}
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} _ _ _:
      Unit{}
    case Sp.Tree.con{_, _} Sp.At.word{_} _ _ _:
      Unit{}
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} _ h0 Tuple{l, kids}:
      (l, cell.keep(t, d, xs, dp, wb, m, new, old, ks, n, new2, old2, keeps, ss, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, h0), kids,
        +new0 => +old0 => +new3 => +old3 => k0 => +a => s0 => h1 => m0 => keep(xs, dp, wb, m, new0, old0, ks, n, new3, old3, k0, ss, Sp.At.list{a}, s0, h1, m0)))
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} +s Tuple{hz, ht} Tuple{kz, kt}:
      +c = Sp.Tree.count(xs)
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Kp.words.first(1n+c, m, n, a, K.le.of_zero(c), s)) : At(z, dp, wb, n, Sp.At.word{_});
        keep(z, dp, wb, m, new, old, ks, n, new2, old2, keeps, ss, Sp.At.word{Nt.Mem.get(m, a)}, Unit{}, hz, kz)),
        keep(xs, dp, wb, m, new, old, ks, n, new2, old2, keeps, ss, Sp.At.list{1n+a}, Kp.words.rest(c, m, n, a, s), ht, kt))

# the words of a list
def words(xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +a: Nat, h: All(xs, dp, wb, m, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> At(xs, dp, wb, m, Sp.At.list{a}):
  match xs h:
    case Sp.Tree.con{+x, +rest} Tuple{p, q}:
      (p, words(rest, dp, wb, m, 1n+a, q))
    case Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.leaf{_} _:
      Unit{}
    case Sp.Tree.cell{_, _, _} _:
      Unit{}
