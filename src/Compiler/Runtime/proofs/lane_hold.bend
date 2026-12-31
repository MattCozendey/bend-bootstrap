# collector of a lane: what its words hold in another memory, and lists of roots
# ==============================================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ./gc_words.bend as W
import ./gc_list.bend as Li
import ./gc_went.bend as Gw
import ./gc_sim.bend as Sm
import ./gc_kept.bend as Ke
import ./arr_spec.bend as A
import ./lane_shown.bend as Sh

def Spots() -> Data:
  List<&2, Sp.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# The same words in another memory
# --------------------------------

def Bottom(+m: Words(), +n: Words()) -> Data:
  {Hp.Mem.words(2n, n, Rt.Bottom.frame()) == Hp.Mem.words(2n, m, Rt.Bottom.frame()) : Words()}

# all cells have the same words
def Same(+new: Spots(), +old: Spots(), +ks: Spots(), +m: Words(), +n: Words()) -> Data:
  Sp.And(Hp.Spots.same(new, m, n), Sp.And(Hp.Spots.same(old, m, n), Sp.And(Hp.Spots.same(ks, m, n), Bottom(m, n))))

def Holds(+xs: Sp.Tree, +m: Words(), +n: Words(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+s: Same(new, old, ks, m, n) -> @+a: Nat -> {Hp.Mem.words(Sp.Tree.count(xs), n, a) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : Words()} -> Sh.Sees.list(xs, m, new, old, ks, a) -> Sh.Sees.list(xs, n, new, old, ks, a)

def hold.in(+t: Nt.Cell, +xs: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), s: Same(new, old, ks, m, n), +a: Nat, +size: {Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)),
  wh: Sh.Where(t, xs, m, new, old, ks, a), ih: Holds(xs, m, n, ks)) -> Sh.Cell.in(t, xs, n, new, old, ks, a):
  (+sn, (+so, (+sk, +bot))) = s
  match wh:
    case Inl{(+has, kids)}:
      +w = Kp.same.at(new, m, n, a, Sp.Tree.count(xs), sn, has)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inl{(has, ih(new, old, (sn, (so, (sk, bot))), a, w, kids))}))
    case Inr{Inl{(+has, kids)}}:
      +w = Kp.same.at(old, m, n, a, Sp.Tree.count(xs), so, has)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inr{Inl{(has, ih(Nil{}, Sp.Spots.gen(old, a), (Unit{}, (Kp.same.gen(old, a, m, n, so), (sk, bot))), a, w, kids))}}))
    case Inr{Inr{Inl{(+has, (b, kids))}}}:
      +w = Kp.same.at(ks, m, n, a, Sp.Tree.count(xs), sk, has)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inr{Inr{Inl{(has, (b, ih(Nil{}, Nil{}, (Unit{}, (Unit{}, (sk, bot))), a, w, kids)))}}}))
    case Inr{Inr{Inr{(f, (+e, (+c, ls)))}}}:
      +w = Kp.bottom.same(Sp.Tree.count(xs), a, m, n, c, e, bot)
      (Kp.size.keep(t, Sp.Tree.count(xs), m, n, a, some, w, size), (some, Inr{Inr{Inr{(f, (e, (c, Kp.leaves.keep(xs, m, n, a, w, ls))))}}}))

def hold.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +s: Same(new, old, ks, m, n), +w: Nt.Wd, +v: Nt.Wd, +ev: {v == w : Nt.Wd}, h: Sh.Cell.of(t, d, xs, m, new, old, ks, w), ih: Holds(xs, m, n, ks)) ->
  Sh.Sees.at(Sp.Tree.cell{t, d, xs}, n, new, old, ks, Sp.At.word{v}):
  (+a, (+o, (+e, (size, (some, wh))))) = h
  Sh.cell.out(t, d, xs, n, new, old, ks, a, o, v, Equal.trans(Nt.Wd, v, w, Nt.Wd.ptr{t, d, a, o}, ev, e), hold.in(t, xs, m, n, new, old, ks, s, a, size, some, wh, ih))

def hold.leaf(+x: Nt.Wd, +w: Nt.Wd, +v: Nt.Wd, ev: {v == w : Nt.Wd}, h: Sp.And({x == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool})) -> Sp.And({x == v : Nt.Wd}, {Sp.Wd.is_plain(v) == True{} : Bool}):
  %Equal.sym(Nt.Wd, v, w, ev) : Sp.And({x == _ : Nt.Wd}, {Sp.Wd.is_plain(_) == True{} : Bool})
  h

# LEMMA: what the word at p holds in m, the same word at q holds in n
def hold(x: Sp.Tree, +m: Words(), +n: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +s: Same(new, old, ks, m, n), p: Sp.At, q: Sp.At, l: Gw.Link(x, m, n, p, q), h: Sh.Sees.at(x, m, new, old, ks, p)) -> Sh.Sees.at(x, n, new, old, ks, q):
  match x p q l h:
    case Sp.Tree.leaf{+v0} Sp.At.word{+w} Sp.At.word{+v} e g:
      hold.leaf(v0, w, v, e, g)
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+w} Sp.At.word{+v} +e g:
      hold.cell(t, d, xs, m, n, new, old, ks, s, w, v, e, Sh.cell.inv(t, d, xs, m, new, old, ks, w, g), +new1 => +old1 => +s1 => +a => e0 => h0 => hold(xs, m, n, new1, old1, ks, s1, Sp.At.list{a}, Sp.At.list{a}, e0, h0))
    case Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Sp.At.list{+b} +e Tuple{g, gs}:
      +k = Sp.Tree.count(xs)
      (hold(z, m, n, new, old, ks, s, Sp.At.word{Nt.Mem.get(m, a)}, Sp.At.word{Nt.Mem.get(n, b)}, W.same.first(k, m, a, n, b, e), g), hold(xs, m, n, new, old, ks, s, Sp.At.list{1n+a}, Sp.At.list{1n+b}, W.same.rest(k, m, a, n, b, e), gs))
    case _ Sp.At.word{_} Sp.At.list{_} l0 _:
      match l0:
    case _ Sp.At.list{_} Sp.At.word{_} l0 _:
      match l0:
    case Sp.Tree.nil{} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.At.word{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.leaf{_} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} Sp.At.list{_} _ h0:
      match h0:

# A word that is a number is no cell
# ----------------------------------

def num.no(-G: Type, z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +j: Nat, h: Sh.Sees.at(z, m, new, old, ks, Sp.At.word{Nt.Wd.num{j}})) -> G:
  match z h:
    case Sp.Tree.leaf{_} Tuple{_, p}:
      K.ff(G, p)
    case Sp.Tree.cell{_, _, _} h0:
      match h0:
    case Sp.Tree.nil{} h0:
      match h0:
    case Sp.Tree.con{_, _} h0:
      match h0:

def mark.no(-G: Type, xs: Sp.Tree, +m: Words(), +ks: Spots(), +w: Nat, +a: Nat, +j: Nat, +e: {w == a : Nat}, one: {1n == Sp.Tree.count(xs) : Nat}, hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, h: Sh.Sees.list(xs, m, Nil{}, Nil{}, ks, a)) -> G:
  match xs one h:
    case Sp.Tree.con{+z, _} _ Tuple{g, _}:
      num.no(G, z, m, Nil{}, Nil{}, ks, j, (%hj : Sh.Sees.at(z, m, Nil{}, Nil{}, ks, Sp.At.word{_}); %Equal.sym(Nat, w, a, e) : Sh.Sees.at(z, m, Nil{}, Nil{}, ks, Sp.At.word{Nt.Mem.get(m, _)}); g))
    case Sp.Tree.nil{} e0 _:
      K.zero.succ(G, 0n, Equal.sym(Nat, 1n, 0n, e0))
    case Sp.Tree.leaf{_} e0 _:
      K.zero.succ(G, 0n, Equal.sym(Nat, 1n, 0n, e0))
    case Sp.Tree.cell{_, _, _} e0 _:
      K.zero.succ(G, 0n, Equal.sym(Nat, 1n, 0n, e0))

def Lesses(+xs: Sp.Tree, +m: Words(), +ks: Spots(), +w: Nat) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> Sh.Sees.list(xs, m, new, old, Con{Sp.Spot{w, 1n}, ks}, a) -> Sh.Sees.list(xs, m, new, old, ks, a)

def less.where(+t: Nt.Cell, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nat, +j: Nat, +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, +a: Nat, wh: Sh.Where(t, xs, m, new, old, Con{Sp.Spot{w, 1n}, ks}, a), ih: Lesses(xs, m, ks, w)) -> Sh.Where(t, xs, m, new, old, ks, a):
  match wh:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, old, a, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(has, ih(Nil{}, Sp.Spots.gen(old, a), a, kids))}}
    case Inr{Inr{Inl{(Inl{(+e, one)}, (_, kids))}}}:
      mark.no(Sh.Where(t, xs, m, new, old, ks, a), xs, m, Con{Sp.Spot{w, 1n}, ks}, w, a, j, e, one, hj, kids)
    case Inr{Inr{Inl{(Inr{has}, (b, kids))}}}:
      Inr{Inr{Inl{(has, (b, ih(Nil{}, Nil{}, a, kids)))}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def less.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nat, +j: Nat, +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, +v: Nt.Wd, h: Sh.Cell.of(t, d, xs, m, new, old, Con{Sp.Spot{w, 1n}, ks}, v), ih: Lesses(xs, m, ks, w)) -> Sh.Sees.at(Sp.Tree.cell{t, d, xs}, m, new, old, ks, Sp.At.word{v}):
  (+a, (+o, (e, (size, (some, wh))))) = h
  Sh.cell.out(t, d, xs, m, new, old, ks, a, o, v, e, (size, (some, less.where(t, xs, m, new, old, ks, w, j, hj, a, wh, ih))))

# LEMMA: no word points to the number at w, so it is no shown cell that one needs
def less(x: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nat, +j: Nat, +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, p: Sp.At, h: Sh.Sees.at(x, m, new, old, Con{Sp.Spot{w, 1n}, ks}, p)) -> Sh.Sees.at(x, m, new, old, ks, p):
  match x p h:
    case Sp.Tree.leaf{_} Sp.At.word{_} g:
      g
    case Sp.Tree.cell{+t, +d, +xs} Sp.At.word{+v} g:
      less.cell(t, d, xs, m, new, old, ks, w, j, hj, v, Sh.cell.inv(t, d, xs, m, new, old, Con{Sp.Spot{w, 1n}, ks}, v, g), +new1 => +old1 => +a => h0 => less(xs, m, new1, old1, ks, w, j, hj, Sp.At.list{a}, h0))
    case Sp.Tree.nil{} Sp.At.list{_} _:
      Unit{}
    case Sp.Tree.con{+z, +xs} Sp.At.list{+a} Tuple{g, gs}:
      (less(z, m, new, old, ks, w, j, hj, Sp.At.word{Nt.Mem.get(m, a)}, g), less(xs, m, new, old, ks, w, j, hj, Sp.At.list{1n+a}, gs))
    case Sp.Tree.leaf{_} Sp.At.list{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} Sp.At.list{_} g:
      match g:
    case Sp.Tree.nil{} Sp.At.word{_} g:
      match g:
    case Sp.Tree.con{_, _} Sp.At.word{_} g:
      match g:

# Two lists of roots
# ------------------

def sum.next(+k: Nat, +a: Nat, +b: Nat, e: {Nat.add(1n+k, a) == b : Nat}) -> {Nat.add(k, 1n+a) == b : Nat}:
  Equal.trans(Nat, Nat.add(k, 1n+a), 1n+Nat.add(k, a), b, K.add.succ(k, a), e)

def sees.app(xs: Sp.Tree, +ys: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +b: Nat, +e: {Nat.add(Sp.Tree.count(xs), a) == b : Nat}, h: Sh.Sees.list(xs, m, new, old, ks, a), g: Sh.Sees.list(ys, m, new, old, ks, b)) -> Sh.Sees.list(Li.Tree.app(xs, ys), m, new, old, ks, a):
  match xs h:
    case Sp.Tree.con{+x, +rest} Tuple{w, t}:
      (w, sees.app(rest, ys, m, new, old, ks, 1n+a, b, sum.next(Sp.Tree.count(rest), a, b, e), t, g))
    case Sp.Tree.nil{} _:
      %Equal.sym(Nat, a, b, e) : Sh.Sees.list(ys, m, new, old, ks, _)
      g
    case Sp.Tree.leaf{_} t:
      match t:
    case Sp.Tree.cell{_, _, _} t:
      match t:

# a list: no leaf or cell in place of the end
def Lists(xs: Sp.Tree) -> Data:
  match xs:
    case Sp.Tree.con{_, rest}:
      Lists(rest)
    case Sp.Tree.nil{}:
      Unit
    case Sp.Tree.leaf{_}:
      Empty
    case Sp.Tree.cell{_, _, _}:
      Empty

def sees.split(xs: Sp.Tree, +ys: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, +b: Nat, +e: {Nat.add(Sp.Tree.count(xs), a) == b : Nat}, li: Lists(xs), h: Sh.Sees.list(Li.Tree.app(xs, ys), m, new, old, ks, a)) -> Sp.And(Sh.Sees.list(xs, m, new, old, ks, a), Sh.Sees.list(ys, m, new, old, ks, b)):
  match xs li h:
    case Sp.Tree.con{+x, +rest} l0 Tuple{w, t}:
      +r = sees.split(rest, ys, m, new, old, ks, 1n+a, b, sum.next(Sp.Tree.count(rest), a, b, e), l0, t)
      ((w, L.fst(Sh.Sees.list(rest, m, new, old, ks, 1n+a), Sh.Sees.list(ys, m, new, old, ks, b), r)), L.snd(Sh.Sees.list(rest, m, new, old, ks, 1n+a), Sh.Sees.list(ys, m, new, old, ks, b), r))
    case Sp.Tree.nil{} _ t:
      (Unit{}, (%e : Sh.Sees.list(ys, m, new, old, ks, _); t))
    case Sp.Tree.leaf{_} l0 _:
      match l0:
    case Sp.Tree.cell{_, _, _} l0 _:
      match l0:

def went.split(xs: Sp.Tree, +ys: Sp.Tree, +ss: Gw.Steps(), +m: Words(), +n: Words(), +a: Nat, +b: Nat, +c: Nat, +d: Nat, +e: {Nat.add(Sp.Tree.count(xs), a) == b : Nat}, +f: {Nat.add(Sp.Tree.count(xs), c) == d : Nat}, li: Lists(xs), h: Gw.Went.at(Li.Tree.app(xs, ys), ss, m, Sp.At.list{a}, n, Sp.At.list{c})) ->
  Sp.And(Gw.Went.at(xs, ss, m, Sp.At.list{a}, n, Sp.At.list{c}), Gw.Went.at(ys, ss, m, Sp.At.list{b}, n, Sp.At.list{d})):
  match xs li h:
    case Sp.Tree.con{+x, +rest} l0 Tuple{w, t}:
      +k = Sp.Tree.count(rest)
      +r = {went.split(rest, ys, ss, m, n, 1n+a, b, 1n+c, d, sum.next(k, a, b, e), sum.next(k, c, d, f), l0, t) : Sp.And(Gw.Went.at(rest, ss, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+c}), Gw.Went.at(ys, ss, m, Sp.At.list{b}, n, Sp.At.list{d}))}
      ((w, L.fst(Gw.Went.at(rest, ss, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+c}), Gw.Went.at(ys, ss, m, Sp.At.list{b}, n, Sp.At.list{d}), r)), L.snd(Gw.Went.at(rest, ss, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+c}), Gw.Went.at(ys, ss, m, Sp.At.list{b}, n, Sp.At.list{d}), r))
    case Sp.Tree.nil{} _ t:
      (Unit{}, (%e : Gw.Went.at(ys, ss, m, Sp.At.list{_}, n, Sp.At.list{d}); %f : Gw.Went.at(ys, ss, m, Sp.At.list{a}, n, Sp.At.list{_}); t))
    case Sp.Tree.leaf{_} l0 _:
      match l0:
    case Sp.Tree.cell{_, _, _} l0 _:
      match l0:

# Trees that stand for each other
# -------------------------------

# they have the same cells
def went.sims(xs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +ss: Gw.Steps(), +m: Words(), p: Sp.At, +n: Words(), q: Sp.At, s: Ke.Sims(xs, ys, ds, es), h: Gw.Went.at(ys, ss, m, p, n, q)) -> Gw.Went.at(xs, ss, m, p, n, q):
  match xs ys p q s h:
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.word{_} _ _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.At.list{_} Sp.At.list{_} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} Sp.At.list{+a} Sp.At.list{+b} Tuple{s0, s1} Tuple{h0, h1}:
      (went.sims(x, y, ds, es, ss, m, Sp.At.word{Nt.Mem.get(m, a)}, n, Sp.At.word{Nt.Mem.get(n, b)}, s0, h0), went.sims(rest, more, ds, es, ss, m, Sp.At.list{1n+a}, n, Sp.At.list{1n+b}, s1, h1))
    case Sp.Tree.cell{_, _, +ks} Sp.Tree.cell{_, _, +js} Sp.At.word{+w} Sp.At.word{+v} Tuple{_, Tuple{_, s0}} Tuple{e, h0}:
      (e, went.sims(ks, js, ds, es, ss, m, Sp.At.list{Sm.ptr.adr(w)}, n, Sp.At.list{Sm.ptr.adr(v)}, s0, h0))
    case Sp.Tree.leaf{_} Sp.Tree.nil{} _ _ s0 _:
      match s0:
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} _ _ s0 _:
      match s0:
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} _ _ s0 _:
      match s0:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} _ _ s0 _:
      match s0:
    case Sp.Tree.nil{} Sp.Tree.con{_, _} _ _ s0 _:
      match s0:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} _ _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} _ _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} _ _ s0 _:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} _ _ s0 _:
      match s0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{_} _ _ s0 _:
      match s0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} _ _ s0 _:
      match s0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} _ _ s0 _:
      match s0:
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} Sp.At.list{_} _ _ h0:
      match h0:
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} Sp.At.word{_} Sp.At.list{_} _ h0:
      match h0:
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.At.word{_} _ _ h0:
      match h0:
    case Sp.Tree.nil{} Sp.Tree.nil{} Sp.At.list{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.Tree.con{_, _} Sp.At.word{_} _ _ h0:
      match h0:
    case Sp.Tree.con{_, _} Sp.Tree.con{_, _} Sp.At.list{_} Sp.At.word{_} _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.cell{_, _, _} Sp.At.list{_} _ _ h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Sp.Tree.cell{_, _, _} Sp.At.word{_} Sp.At.list{_} _ h0:
      match h0:

# as xs before zs, ys is one list before another one
def Parts(+xs: Sp.Tree, +zs: Sp.Tree, +ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>) -> Data:
  Hp.Ex(Sp.Tree, y1 => Hp.Ex(Sp.Tree, y2 => Sp.And({ys == Li.Tree.app(y1, y2) : Sp.Tree}, Sp.And(Lists(y1), Sp.And(Ke.Sims(xs, y1, ds, es), Ke.Sims(zs, y2, ds, es))))))

def parts.con(+x: Sp.Tree, +rest: Sp.Tree, +zs: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, s: Ke.Sims(x, y, ds, es), h: Parts(rest, zs, more, ds, es)) -> Parts(Sp.Tree.con{x, rest}, zs, Sp.Tree.con{y, more}, ds, es):
  (+y1, (+y2, (e, (li, (s1, s2))))) = h
  (Sp.Tree.con{y, y1}, (y2, (Equal.cong(Sp.Tree, Sp.Tree, t => Sp.Tree.con{y, t}, more, Li.Tree.app(y1, y2), e), (li, ((s, s1), s2)))))

def sims.split(xs: Sp.Tree, +zs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, li: Lists(xs), s: Ke.Sims(Li.Tree.app(xs, zs), ys, ds, es)) -> Parts(xs, zs, ys, ds, es):
  match xs ys li s:
    case Sp.Tree.con{+x, +rest} Sp.Tree.con{+y, +more} l0 Tuple{s0, s1}:
      parts.con(x, rest, zs, y, more, ds, es, s0, sims.split(rest, zs, more, ds, es, l0, s1))
    case Sp.Tree.nil{} +y0 _ s0:
      (Sp.Tree.nil{}, (y0, ({==}, (Unit{}, (Unit{}, s0)))))
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} _ s0:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} _ s0:
      match s0:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} _ s0:
      match s0:
    case Sp.Tree.leaf{_} _ l0 _:
      match l0:
    case Sp.Tree.cell{_, _, _} _ l0 _:
      match l0:

def valid.app(xs: Sp.Tree, +zs: Sp.Tree, +ds: List<&2, A.Blk>, li: Lists(xs), h: Ke.Valid(xs, ds), g: Ke.Valid(zs, ds)) -> Ke.Valid(Li.Tree.app(xs, zs), ds):
  match xs li h:
    case Sp.Tree.con{_, +rest} l0 Tuple{v, t}:
      (v, valid.app(rest, zs, ds, l0, t, g))
    case Sp.Tree.nil{} _ _:
      g
    case Sp.Tree.leaf{_} l0 _:
      match l0:
    case Sp.Tree.cell{_, _, _} l0 _:
      match l0:
