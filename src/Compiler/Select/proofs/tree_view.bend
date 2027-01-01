# selection: an array as the runtime sees it
# ==========================================
#
# The word of an array is a flat array, or it is none. A flat one has the size and the elements
# that Flow finds in the array.

import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_num.bend as An2
import ../../Runtime/proofs/arr_node.bend as An
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_node.bend as Nd
import ./sim_make.bend as Mk
import ./walk_val.bend as W
import ./walk_fast.bend as Fa
import ./tree_spec.bend as Ts
import ./tree_num.bend as Tn
import ./tree_flow.bend as Tf
import ../../../Shared/proofs/nums.bend as Nu

# Two views
# ---------

def Flat(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => K.P2(Nd.Flats(x, h, ds), Hp.Ex(Nat, p => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => K.P2({w == Nt.Wd.arr{p, s, k, u} : Nt.Wd},
    Hp.Ex(A.Sh, sh => Hp.Ex(List<&2, A.Row()>, es => Hp.Ex(Lf.Leaf<Fl.Val>, t => Fa.Opened(v, ds, p, s, k, sh, es, t)))))))))))

# w is not a flat array
def Deep(+w: Nt.Wd) -> Data:
  {Nt.Test.run(Nt.Test.arr{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}

def View(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +w: Nt.Wd) -> Data:
  Gc.Alt(Deep(w), Flat(x, h, v, w))

def view.of(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), q: An.Shape(ds, w, Re.Tree.of(v))) -> View(x, h, v, w):
  match q:
    case Inl{no}:
      Inl{no}
    case Inr{Tuple{+p, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{ew, arr}}}}}}:
      Inr{(ds, (f, (p, (s, (k, (u, (ew, Fa.open(x, h, ds, f, v, term, good, p, s, k, arr))))))))}

def view.at(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> View(x, h, v, w):
  view.of(x, h, v, term, good, w, ds, f, Nd.shape.here(h, Re.Tree.of(v), w, ds, Ss.Fix.max(x), Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), Mk.tree.whole(v), holds))

def view.ds(+x: Ss.Fix, +h: Ss.Here, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), i: Hp.Ex(List<&2, A.Blk>, ds => Nd.Flats(x, h, ds))) -> View(x, h, v, w):
  match i:
    case Tuple{+ds, f}:
      view.at(x, h, v, term, good, w, holds, ds, f)

def view(+x: Ss.Fix, +h: Ss.Here, live: Ss.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> View(x, h, v, w):
  view.ds(x, h, v, term, good, w, holds, Nd.flats(x, h, live))

# The size
# --------

def word.fit(u: U32) -> {Maybe.bind(&2, Nt.Wd, Nt.Wd, Some{Nt.Number.wd(Nt.Number.u32{u})}, w => Nt.Wd.fit(w)) == Some{Ts.Wu(u)} : Maybe<&2, Nt.Wd>}:
  match u:
    case U32{_}:
      {==}

# the runtime's count of a flat array
def count(+p: Nat, +s: Nat, +k: Nat, +u: Bool, +y: Nt.Wd) -> {Nt.Op.run(Nt.Op.count{}, Nt.Wd.arr{p, s, k, u}, y) == Some{Tn.Wn(W.Size(k))} : Maybe<&2, Nt.Wd>}:
  word.fit(U.U(W.Size(k)))

def depth(k: Nat, t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t))) -> {Fl.Val.depth(W.Tr.val(t)) == Some{k} : Maybe<&2, Nat>}:
  match k t:
    case 0n Lf.Leaf.one{+e}:
      {==}
    case 1n+(+p) Lf.Leaf.two{+a, +b}:
      %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(W.Tr.val(a)), Some{p}, depth(p, a, K.and.l(W.Tr.is(p, a), W.Tr.is(p, b), ist))) : {Fl.Depth.node(True{}, _) == Some{1n+p} : Maybe<&2, Nat>}
      {==}
    case 0n Lf.Leaf.two{+a, +b}:
      K.ff({Fl.Val.depth(W.Tr.val(Lf.Leaf.two{a, b})) == Some{0n} : Maybe<&2, Nat>}, ist)
    case 1n+(+p) Lf.Leaf.one{+e}:
      K.ff({Fl.Val.depth(W.Tr.val(Lf.Leaf.one{e})) == Some{1n+p} : Maybe<&2, Nat>}, ist)

def size.lt(+k: Nat, +le: Gc.Le(k, Nu.n31())) -> {Fl.Size.of(Some{k}) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Bool, Nat.is_lt(k, Nu.n32()), True{}, K.le.lt(k, Nu.n32(), le)) : {Fl.Val.when(_, Some{W.Num(W.Size(k))}) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}
  {==}

def deep.lt(+k: Nat, le: Gc.Le(k, Nt.Flat.depth())) -> Gc.Le(k, Nu.n31()):
  K.le.trans(k, Nt.Flat.depth(), Nu.n31(), le, {==})

def size(+k: Nat, +t: Lf.Leaf<Fl.Val>, +ist: Ss.T(W.Tr.is(k, t)), +le: Gc.Le(k, Nu.n31())) -> {Fl.Val.size(W.Tr.val(t)) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Nat>, Fl.Val.depth(W.Tr.val(t)), Some{k}, depth(k, t, ist)) : {Fl.Size.of(_) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}
  size.lt(k, le)

def size.flat(+v: Fl.Val, +ds: List<&2, A.Blk>, +p: Nat, +s: Nat, +k: Nat, +sh: A.Sh, +es: List<&2, A.Row()>, +t: Lf.Leaf<Fl.Val>, o: Fa.Opened(v, ds, p, s, k, sh, es, t)) -> {Fl.Val.size(v) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}:
  match o:
    case Tuple{_, Tuple{_, Tuple{deep, Tuple{_, Tuple{ea, Tuple{ist, _}}}}}}:
      %Equal.sym(Fl.Val, v, W.Tr.val(t), ea) : {Fl.Val.size(_) == Some{W.Num(W.Size(k))} : Maybe<&2, Fl.Val>}
      size(k, t, ist, deep.lt(k, deep))

# a size is a U32
def Sized(m: Maybe<&2, Fl.Val>) -> Data:
  Gc.Alt({m == None{} : Maybe<&2, Fl.Val>}, Hp.Ex(U32, u => {m == Some{Fl.Val.u32{u}} : Maybe<&2, Fl.Val>}))

def sized.when(b: Bool, +u: U32) -> Sized(Fl.Val.when(b, Some{Fl.Val.u32{u}})):
  match b:
    case True{}:
      Inr{(u, {==})}
    case False{}:
      Inl{{==}}

def sized.of(d: Maybe<&2, Nat>) -> Sized(Fl.Size.of(d)):
  match d:
    case Some{+k}:
      sized.when(Nat.is_lt(k, Nu.n32()), U.U(W.Size(k)))
    case None{}:
      Inl{{==}}

def sized(+v: Fl.Val) -> Sized(Fl.Val.size(v)):
  sized.of(Fl.Val.depth(v))
