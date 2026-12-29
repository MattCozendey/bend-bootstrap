import Base
import ../../../Shared/leaf.bend as Lf
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./rows_base.bend as Rs

# What stays when a check ends
# ============================
#
# The facts of all defs, the heads of the book and the defs speak of terms with no bit 31: so of the rows that stay

# the parts of two numbers with no bit 31
type Old2<-a: U32, -b: U32> is Data:
  Old2{na: {Mg.Ref.is_new(a) == False{} : Bool}, nb: {Mg.Ref.is_new(b) == False{} : Bool}}

def old2(+a: U32, +b: U32, h: {Mg.Ref.is_new(U32.or(a, b)) == False{} : Bool}) -> Old2<a, b>:
  +h1 : {Bool.or(Mg.Ref.is_new(a), Mg.Ref.is_new(b)) == False{} : Bool} = (%Rs.new_or(a, b) : {_ == False{} : Bool}; h)
  Old2{Rs.or_l(Mg.Ref.is_new(a), Mg.Ref.is_new(b), h1), Rs.or_r(Mg.Ref.is_new(a), Mg.Ref.is_new(b), h1)}

def Old2.na(-a: U32, -b: U32, o: Old2<a, b>) -> {Mg.Ref.is_new(a) == False{} : Bool}:
  match o:
    case Old2{x, _}:
      x

def Old2.nb(-a: U32, -b: U32, o: Old2<a, b>) -> {Mg.Ref.is_new(b) == False{} : Bool}:
  match o:
    case Old2{_, x}:
      x

def factw_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<N, ds, St.Base(w), x>:
  match p:
    case St.FactW.none{e}:
      St.FactW.none{e}
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, q, q2, tr, +nn}:
      +o = old2(t, r, nn)
      St.FactW.is{s, t, r, e, nz, T, R, Rs.is_base(k, M, N, w, rows, ok, t, T, pt, Old2.na(t, r, o)), Rs.is_base(k, M, N, w, rows, ok, r, R, pr, Old2.nb(t, r, o)), q, q2, tr, nn}
    case St.FactW.lost{s, +t, +r, e, nz, u, +nn}:
      St.FactW.lost{s, t, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, t, u, Old2.na(t, r, old2(t, r, nn))), nn}

def facts_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<N, ds, St.Base(w), x>:
  match p:
    case St.FactS.none{e}:
      St.FactS.none{e}
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, q, q2, +nn}:
      +o = old2(a, b, nn)
      St.FactS.is{s, a, b, r, e, nz, A, B, Rs.is_base(k, M, N, w, rows, ok, a, A, pa, Old2.na(a, b, o)), Rs.is_base(k, M, N, w, rows, ok, b, B, pb, Old2.nb(a, b, o)), q, q2, nn}
    case St.FactS.lost{s, +a, +b, r, e, nz, u, +nn}:
      St.FactS.lost{s, a, b, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, a, u, Old2.na(a, b, old2(a, b, nn))), nn}
    case St.FactS.lost_b{s, +a, +b, r, e, nz, u, +nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, b, u, Old2.nb(a, b, old2(a, b, nn))), nn}

def factws_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -a: Lf.Leaf<S.Weak>, p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N, ds, St.Base(w), h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, factw_base(k, M, N, ds, w, rows, ok, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factws_base(k, M, N, ds, w, rows, ok, xs, l1), factws_base(k, M, N, ds, w, rows, ok, ys, l2), e}

def factss_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Lf.Leaf<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -a: Lf.Leaf<S.Same>, p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N, ds, St.Base(w), h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, facts_base(k, M, N, ds, w, rows, ok, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factss_base(k, M, N, ds, w, rows, ok, xs, l1), factss_base(k, M, N, ds, w, rows, ok, ys, l2), e}

# The heads of the book
# ---------------------

def leaf_val(-T: Data, t: Lf.Leaf<T>, x: T) -> T:
  match t:
    case Lf.Leaf.one{v}:
      v
    case Lf.Leaf.two{_, _}:
      x

def is_leaf(-T: Data, t: Lf.Leaf<T>) -> Bool:
  match t:
    case Lf.Leaf.one{_}:
      True{}
    case Lf.Leaf.two{_, _}:
      False{}

def tree_l(-T: Data, t: Lf.Leaf<T>, d: Lf.Leaf<T>) -> Lf.Leaf<T>:
  match t:
    case Lf.Leaf.one{_}:
      d
    case Lf.Leaf.two{xs, _}:
      xs

def tree_r(-T: Data, t: Lf.Leaf<T>, d: Lf.Leaf<T>) -> Lf.Leaf<T>:
  match t:
    case Lf.Leaf.one{_}:
      d
    case Lf.Leaf.two{_, ys}:
      ys

def all_leaf(-T: Data, -P: T -> Data, +x: T, p: Ar.All<T, P, Lf.Leaf.one{x}>) -> P(x):
  match p:
    case Ar.All.leaf{+x2, px, +e}:
      (%Equal.sym(T, x, x2, Equal.cong(Lf.Leaf<T>, T, t => leaf_val(T, t, x), Lf.Leaf.one{x}, Lf.Leaf.one{x2}, e)) : P(_); px)
    case Ar.All.node{xs, ys, l, r, e}:
      Ar.no(P(x), Equal.sym(Bool, True{}, False{}, Equal.cong(Lf.Leaf<T>, Bool, t => is_leaf(T, t), Lf.Leaf.one{x}, Lf.Leaf.two{xs, ys}, e)))

def all_l(-T: Data, -P: T -> Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, p: Ar.All<T, P, Lf.Leaf.two{xs, ys}>) -> Ar.All<T, P, xs>:
  match p:
    case Ar.All.leaf{x, px, e}:
      Ar.no(Ar.All<T, P, xs>, Equal.cong(Lf.Leaf<T>, Bool, t => is_leaf(T, t), Lf.Leaf.two{xs, ys}, Lf.Leaf.one{x}, e))
    case Ar.All.node{+xs2, +ys2, l, r, +e}:
      (%Equal.sym(Lf.Leaf<T>, xs, xs2, Equal.cong(Lf.Leaf<T>, Lf.Leaf<T>, t => tree_l(T, t, xs), Lf.Leaf.two{xs, ys}, Lf.Leaf.two{xs2, ys2}, e)) : Ar.All<T, P, _>; l)

def all_r(-T: Data, -P: T -> Data, +xs: Lf.Leaf<T>, +ys: Lf.Leaf<T>, p: Ar.All<T, P, Lf.Leaf.two{xs, ys}>) -> Ar.All<T, P, ys>:
  match p:
    case Ar.All.leaf{x, px, e}:
      Ar.no(Ar.All<T, P, ys>, Equal.cong(Lf.Leaf<T>, Bool, t => is_leaf(T, t), Lf.Leaf.two{xs, ys}, Lf.Leaf.one{x}, e))
    case Ar.All.node{+xs2, +ys2, l, r, +e}:
      (%Equal.sym(Lf.Leaf<T>, ys, ys2, Equal.cong(Lf.Leaf<T>, Lf.Leaf<T>, t => tree_r(T, t, ys), Lf.Leaf.two{xs, ys}, Lf.Leaf.two{xs2, ys2}, e)) : Ar.All<T, P, _>; r)

def head_base(-k: Bool, -w: Mg.Rows, +x: S.Head, h: St.HeadOk<k, w, 1, x>, nr: {Mg.Ref.is_new(S.Head.ref(x, 1)) == False{} : Bool}) -> St.HeadOk<k, St.Base(w), 1, x>:
  match h:
    case St.HeadOk.old{g2, r, e, lt}:
      St.HeadOk.old{g2, r, e, lt}
    case St.HeadOk.now{+r, +e, p}:
      St.HeadOk.now{r, e, Rs.num_base(k, w, r, p, (%e : {Mg.Ref.is_new(S.Head.ref(_, 1)) == False{} : Bool}; nr))}

def heads_base(-k: Bool, -w: Mg.Rows, +a: Lf.Leaf<S.Head>, +p: Ar.All<S.Head, h => St.HeadOk<k, w, 1, h>, a>, +o: Ar.All<S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, a>) -> Ar.All<S.Head, h => St.HeadOk<k, St.Base(w), 1, h>, a>:
  match a:
    case Lf.Leaf.one{+x}:
      Ar.All.leaf{x, head_base(k, w, x, all_leaf(S.Head, h => St.HeadOk<k, w, 1, h>, x, p), all_leaf(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, x, o)), {==}}
    case Lf.Leaf.two{+xs, +ys}:
      Ar.All.node{xs, ys,
        heads_base(k, w, xs, all_l(S.Head, h => St.HeadOk<k, w, 1, h>, xs, ys, p), all_l(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, xs, ys, o)),
        heads_base(k, w, ys, all_r(S.Head, h => St.HeadOk<k, w, 1, h>, xs, ys, p), all_r(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, xs, ys, o)), {==}}

# The rows of the book
# --------------------

def base_nil.at(nw: Bool, +i: U32, +m: U32, +a: U32, +b: U32, +c: U32, +t: Mg.Rows, en: {Mg.Ref.is_new(i) == nw : Bool}, h: {Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)) == 0n : Nat}, r: {St.Nc(t) == 0n : Nat} -> {St.Base(t) == t : Mg.Rows}) -> {Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}) == Con{Mg.Ent{i, m, a, b, c}, t} : Mg.Rows}:
  match nw:
    case True{}:
      K.ff({St.Base(t) == Con{Mg.Ent{i, m, a, b, c}, t} : Mg.Rows}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+St.Nc(t), 0n, h))
    case False{}:
      Equal.cong(Mg.Rows, Mg.Rows, z => Con{Mg.Ent{i, m, a, b, c}, z}, St.Base(t), t, r(h))

def base_nil(+w: Mg.Rows, h: {St.Nc(w) == 0n : Nat}) -> {St.Base(w) == w : Mg.Rows}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      base_nil.at(Mg.Ref.is_new(i), i, m, a, b, c, t, {==}, h, g => base_nil(t, g))

def ext_at(nw: Bool, +i: U32, +m: U32, +b: U32, +c: U32, +d: U32, +t: Mg.Rows, -a: Mg.Rows, p: Mg.Ext<a, St.Base(t)>) -> Mg.Ext<a, Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, b, c, d}, St.Base(t)})>:
  match nw:
    case True{}:
      p
    case False{}:
      Mg.Ext.more{Mg.Ent{i, m, b, c, d}, St.Base(t), p, {==}}

def ext_con(+h: Mg.Ent, +t: Mg.Rows, -a: Mg.Rows, p: Mg.Ext<a, St.Base(t)>) -> Mg.Ext<a, St.Base(Con{h, t})>:
  match h:
    case Mg.Ent{+i, +m, +b, +c, +d}:
      ext_at(Mg.Ref.is_new(i), i, m, b, c, d, t, a, p)

def ext_base(-a: Mg.Rows, -b: Mg.Rows, x: Mg.Ext<a, b>) -> Mg.Ext<St.Base(a), St.Base(b)>:
  match x:
    case Mg.Ext.same{eq}:
      Mg.Ext.same{Equal.cong(Mg.Rows, Mg.Rows, St.Base, b, a, eq)}
    case Mg.Ext.more{+h, +t, p, eq}:
      %Equal.sym(Mg.Rows, b, Con{h, t}, eq) : Mg.Ext<St.Base(a), St.Base(_)>
      ext_con(h, t, St.Base(a), ext_base(a, t, p))

# the same comparisons, in a world with other facts
def sames_fo(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, -x2: St.World, es: {St.World.same(x2) == St.World.same(x) : Lf.Leaf<S.Same>}, fo: St.Facts<ds, x2>, p: St.Sames<N, ds, w, g, m, x>) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, _}:
      St.Sames{xs, ys, Equal.trans(Lf.Leaf<S.Same>, St.World.same(x2), St.World.same(x), Lf.Leaf.two{xs, ys}, es, e), sx, sy, near, far, fo}
