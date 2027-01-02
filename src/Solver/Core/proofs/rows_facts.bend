import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../store.bend as S
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./rows_base.bend as Rs
import ../../../Shared/proofs/split.bend as By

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

def factw_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: S.Weak, p: St.FactW<N, ds, w, x>) -> St.FactW<N, ds, St.Base(w), x>:
  match p:
    case St.FactW.none{_}:
      p
    case St.FactW.is{s, +t, +r, e, nz, +T, +R, pt, pr, q, q2, tr, +nn}:
      +o = old2(t, r, nn)
      St.FactW.is{s, t, r, e, nz, T, R, Rs.is_base(k, M, N, w, rows, ok, t, T, pt, Old2.na(t, r, o)), Rs.is_base(k, M, N, w, rows, ok, r, R, pr, Old2.nb(t, r, o)), q, q2, tr, nn}
    case St.FactW.lost{s, +t, +r, e, nz, u, +nn}:
      St.FactW.lost{s, t, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, t, u, Old2.na(t, r, old2(t, r, nn))), nn}

def facts_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -x: S.Same, p: St.FactS<N, ds, w, x>) -> St.FactS<N, ds, St.Base(w), x>:
  match p:
    case St.FactS.none{_}:
      p
    case St.FactS.is{s, +a, +b, r, e, nz, +A, +B, pa, pb, q, q2, +nn}:
      +o = old2(a, b, nn)
      St.FactS.is{s, a, b, r, e, nz, A, B, Rs.is_base(k, M, N, w, rows, ok, a, A, pa, Old2.na(a, b, o)), Rs.is_base(k, M, N, w, rows, ok, b, B, pb, Old2.nb(a, b, o)), q, q2, nn}
    case St.FactS.lost{s, +a, +b, r, e, nz, u, +nn}:
      St.FactS.lost{s, a, b, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, a, u, Old2.na(a, b, old2(a, b, nn))), nn}
    case St.FactS.lost_b{s, +a, +b, r, e, nz, u, +nn}:
      St.FactS.lost_b{s, a, b, r, e, nz, Rs.unmeant_base(k, M, N, w, rows, ok, b, u, Old2.nb(a, b, old2(a, b, nn))), nn}

def factws_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -a: Ar.Tree<S.Weak>, p: Ar.All<S.Weak, h => St.FactW<N, ds, w, h>, a>) -> Ar.All<S.Weak, h => St.FactW<N, ds, St.Base(w), h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, factw_base(k, M, N, ds, w, rows, ok, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factws_base(k, M, N, ds, w, rows, ok, xs, l1), factws_base(k, M, N, ds, w, rows, ok, ys, l2), e}

def factss_base(-k: Bool, +M: Nat, -N: Mg.Names, -ds: List<&2, Bk.Def>, +w: Mg.Rows, +rows: Ar.Tree<S.Row>, +ok: St.Rows.Ok(k, M, w, w, rows), -a: Ar.Tree<S.Same>, p: Ar.All<S.Same, h => St.FactS<N, ds, w, h>, a>) -> Ar.All<S.Same, h => St.FactS<N, ds, St.Base(w), h>, a>:
  match p:
    case Ar.All.leaf{+x, px, e}:
      Ar.All.leaf{x, facts_base(k, M, N, ds, w, rows, ok, x, px), e}
    case Ar.All.node{+xs, +ys, l1, l2, e}:
      Ar.All.node{xs, ys, factss_base(k, M, N, ds, w, rows, ok, xs, l1), factss_base(k, M, N, ds, w, rows, ok, ys, l2), e}

def is_leaf(-T: Data, t: Ar.Tree<T>) -> Bool:
  match t:
    case Ar.Leaf{_}:
      True{}
    case Ar.Node{_, _}:
      False{}

def all_leaf(-T: Data, -P: T -> Data, +x: T, p: Ar.All<T, P, Ar.Leaf{x}>) -> P(x):
  match p:
    case Ar.All.leaf{+x2, px, +e}:
      (%Equal.sym(T, x, x2, Equal.cong(Ar.Tree<T>, T, t => {\{Ar.Leaf: v => v; \{Ar.Node: _ => _ => x; \{}}} : @t2: Ar.Tree<T> -> T}(t), Ar.Leaf{x}, Ar.Leaf{x2}, e)) : P(_); px)
    case Ar.All.node{xs, ys, _, _, e}:
      Ar.no(P(x), Equal.sym(Bool, True{}, False{}, Equal.cong(Ar.Tree<T>, Bool, t => is_leaf(T, t), Ar.Leaf{x}, Ar.Node{xs, ys}, e)))

def all_l(-T: Data, -P: T -> Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, p: Ar.All<T, P, Ar.Node{xs, ys}>) -> Ar.All<T, P, xs>:
  match p:
    case Ar.All.leaf{x, _, e}:
      Ar.no(Ar.All<T, P, xs>, Equal.cong(Ar.Tree<T>, Bool, t => is_leaf(T, t), Ar.Node{xs, ys}, Ar.Leaf{x}, e))
    case Ar.All.node{+xs2, +ys2, l, _, +e}:
      (%Equal.sym(Ar.Tree<T>, xs, xs2, Equal.cong(Ar.Tree<T>, Ar.Tree<T>, t => {\{Ar.Leaf: _ => xs; \{Ar.Node: xs3 => _ => xs3; \{}}} : @t2: Ar.Tree<T> -> Ar.Tree<T>}(t), Ar.Node{xs, ys}, Ar.Node{xs2, ys2}, e)) : Ar.All<T, P, _>; l)

def all_r(-T: Data, -P: T -> Data, +xs: Ar.Tree<T>, +ys: Ar.Tree<T>, p: Ar.All<T, P, Ar.Node{xs, ys}>) -> Ar.All<T, P, ys>:
  match p:
    case Ar.All.leaf{x, _, e}:
      Ar.no(Ar.All<T, P, ys>, Equal.cong(Ar.Tree<T>, Bool, t => is_leaf(T, t), Ar.Node{xs, ys}, Ar.Leaf{x}, e))
    case Ar.All.node{+xs2, +ys2, _, r, +e}:
      (%Equal.sym(Ar.Tree<T>, ys, ys2, Equal.cong(Ar.Tree<T>, Ar.Tree<T>, t => {\{Ar.Leaf: _ => ys; \{Ar.Node: _ => ys3 => ys3; \{}}} : @t2: Ar.Tree<T> -> Ar.Tree<T>}(t), Ar.Node{xs, ys}, Ar.Node{xs2, ys2}, e)) : Ar.All<T, P, _>; r)

def heads_base(-k: Bool, -w: Mg.Rows, +a: Ar.Tree<S.Head>, +p: Ar.All<S.Head, h => St.HeadOk<k, w, 1, h>, a>, +o: Ar.All<S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, a>) -> Ar.All<S.Head, h => St.HeadOk<k, St.Base(w), 1, h>, a>:
  match a:
    case Ar.Leaf{+x}:
      Ar.All.leaf{x, {\{St.HeadOk.old: +w3122 => +w3123 => +w3124 => +w3125 => St.HeadOk.old{w3122, w3123, w3124, w3125}; \{St.HeadOk.now: +r => +e => p2 => St.HeadOk.now{r, e, Rs.num_base(k, w, r, p2, (%e : {Mg.Ref.is_new(S.Head.ref(_, 1)) == False{} : Bool}; all_leaf(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, x, o)))}; \{}}} : @h2: St.HeadOk<k, w, 1, x> -> St.HeadOk<k, St.Base(w), 1, x>}(all_leaf(S.Head, h => St.HeadOk<k, w, 1, h>, x, p)), {==}}
    case Ar.Node{+xs, +ys}:
      Ar.All.node{xs, ys,
        heads_base(k, w, xs, all_l(S.Head, h => St.HeadOk<k, w, 1, h>, xs, ys, p), all_l(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, xs, ys, o)),
        heads_base(k, w, ys, all_r(S.Head, h => St.HeadOk<k, w, 1, h>, xs, ys, p), all_r(S.Head, h => {Mg.Ref.is_new(S.Head.ref(h, 1)) == False{} : Bool}, xs, ys, o)), {==}}

def base_nil(+w: Mg.Rows, h: {St.Nc(w) == 0n : Nat}) -> {St.Base(w) == w : Mg.Rows}:
  match w:
    case Nil{}:
      {==}
    case Con{Mg.Ent{+i, +m, +a, +b, +c}, +t}:
      By.bool.of(Mg.Ref.is_new(i), nw => @h2: {Bool.pick(Nat, nw, 1n+St.Nc(t), St.Nc(t)) == 0n : Nat} -> {Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, a, b, c}, St.Base(t)}) == Con{Mg.Ent{i, m, a, b, c}, t} : Mg.Rows}, en => h2 => K.ff({St.Base(t) == Con{Mg.Ent{i, m, a, b, c}, t} : Mg.Rows}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+St.Nc(t), 0n, h2)), en => h2 => Equal.cong(Mg.Rows, Mg.Rows, z => Con{Mg.Ent{i, m, a, b, c}, z}, St.Base(t), t, base_nil(t, h2)))(h)

def ext_base(-a: Mg.Rows, -b: Mg.Rows, x: Mg.Ext<a, b>) -> Mg.Ext<St.Base(a), St.Base(b)>:
  match x:
    case Mg.Ext.same{eq}:
      Mg.Ext.same{Equal.cong(Mg.Rows, Mg.Rows, St.Base, b, a, eq)}
    case Mg.Ext.more{+h, +t, +p, eq}:
      %Equal.sym(Mg.Rows, b, Con{h, t}, eq) : Mg.Ext<St.Base(a), St.Base(_)>
      {\{Mg.Ent: +i => +m => +b2 => +c => +d => By.bool(Mg.Ref.is_new(i), nw => Mg.Ext<St.Base(a), Bool.pick(Mg.Rows, nw, St.Base(t), Con{Mg.Ent{i, m, b2, c, d}, St.Base(t)})>, ext_base(a, t, p), Mg.Ext.more{Mg.Ent{i, m, b2, c, d}, St.Base(t), ext_base(a, t, p), {==}}); \{}} : @+h2: Mg.Ent -> Mg.Ext<St.Base(a), St.Base(Con{h2, t})>}(h)

# the same comparisons, in a world with other facts
def sames_fo(-N: Mg.Names, -ds: List<&2, Bk.Def>, -w: Mg.Rows, -g: U32, -m: St.M, -x: St.World, -x2: St.World, es: {St.World.same(x2) == St.World.same(x) : Ar.Tree<S.Same>}, fo: St.Facts<ds, x2>, p: St.Sames<N, ds, w, g, m, x>) -> St.Sames<N, ds, w, g, m, x2>:
  match p:
    case St.Sames{+xs, +ys, e, sx, sy, near, far, _}:
      St.Sames{xs, ys, Equal.trans(Ar.Tree<S.Same>, St.World.same(x2), St.World.same(x), Ar.Node{xs, ys}, es, e), sx, sy, near, far, fo}
