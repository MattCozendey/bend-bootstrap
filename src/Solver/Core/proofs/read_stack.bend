import Base
import ../../../Book/impl.bend as Bk
import ../store.bend as S
import ./array.bend as Ar
import ./meaning.bend as Mg
import ./state.bend as St
import ./read_keep.bend as Rk
import ./read_seek.bend as Se
import ./read_names.bend as Rn
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# The stack of the reader
# =======================
#
# Each number on it stands for the item of the compiler's reader at the same place.

# one number on the stack, and what is under it
type Top<-st: List<&2, U32>, -F: U32 -> Data, -G: List<&2, U32> -> Data> is Data:
  Top{x: U32, rest: List<&2, U32>, e: {st == Con{x, rest} : List<&2, U32>}, p: F(x), r: G(rest)}

def Qu(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

# a natural counts to LEVELS at most
def Cap(n: Nat) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.min(U32.inc(Cap(p)), S.LEVELS())

type Tm<-N: Mg.Names, -w: Mg.Rows, -x: U32, -T: Bk.Term> is Data:
  Tm{p: Mg.Is<N, w, x, T>, o: Bo.False(Mg.Ref.is_new(x))}

type Ls<-N: Mg.Names, -w: Mg.Rows, -x: U32, -ks: List<&2, Mg.Name>> is Data:
  Ls{p: Mg.Labs<N, w, Mg.Idx(x), ks>, c: Bo.True(S.Ref.is_closed(x)), o: Bo.False(Mg.Ref.is_new(x))}

def Fl(o: Bool) -> U32:
  match o:
    case False{}:
      0
    case True{}:
      1

def Sk(its: List<&2, Bk.Item>, -st: List<&2, U32>, -N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -l: Se.Lts) -> Data:
  match its:
    case Nil{}:
      Ar.Both<{st == Nil{} : List<&2, U32>}, {ds == Nil{} : Ctx.Defs()}>
    case Con{Bk.Item.quan{q}, its}:
      Top<st, x => {x == Qu(q) : U32}, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.nat{n}, its}:
      Top<st, x => {x == Cap(n) : U32}, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.name{k}, its}:
      Top<st, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.names{ks}, its}:
      Top<st, x => Ls<N, w, x, ks>, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.bool{b}, its}:
      Top<st, x => {x == Fl(b) : U32}, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.term{T}, its}:
      Top<st, x => Tm<N, w, x, T>, r => Sk(its, r, N, ds, w, l)>
    case Con{Bk.Item.def{Bk.Def{k, T, v, o}}, its}:
      Top<st, x => {x == Fl(o) : U32}, r => Top<r, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>>>
    case Con{Bk.Item.defs{es}, its}:
      Ar.Both<{st == [0] : List<&2, U32>}, Ar.Both<{es == ds : Ctx.Defs()}, {its == Nil{} : List<&2, Bk.Item>}>>

# The stack when the core grows
# -----------------------------

def top_map(-F: U32 -> Data, -F2: U32 -> Data, -G: List<&2, U32> -> Data, -G2: List<&2, U32> -> Data, -st: List<&2, U32>, f: @+x: U32 -> F(x) -> F2(x), g: @-r: List<&2, U32> -> G(r) -> G2(r), t: Top<st, F, G>) -> Top<st, F2, G2>:
  match t:
    case Top{+x, +rest, e, p, r}:
      Top{x, rest, e, f(x, p), g(rest, r)}

def tm_rows(-N: Mg.Names, -w: Mg.Rows, -w2: Mg.Rows, x: Mg.Ext<w, w2>, -t: U32, -T: Bk.Term, p: Tm<N, w, t, T>) -> Tm<N, w2, t, T>:
  match p:
    case Tm{p, o}:
      Tm{Mg.Is.up(N, w, w2, x, t, T, p), o}

def ls_rows(-N: Mg.Names, -w: Mg.Rows, -w2: Mg.Rows, x: Mg.Ext<w, w2>, -t: U32, -ks: List<&2, Mg.Name>, p: Ls<N, w, t, ks>) -> Ls<N, w2, t, ks>:
  match p:
    case Ls{p, c, o}:
      Ls{Mg.Labs.up(N, w, w2, x, Mg.Idx(t), ks, p), c, o}

def tm_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, +t: U32, -T: Bk.Term, p: Tm<N, w, t, T>) -> Tm<Rk.Named(N, k), w, t, T>:
  match p:
    case Tm{p, o}:
      Tm{Rk.is_named(N, no, k, w, t, T, p), o}

def ls_named(-N: Mg.Names, no: St.NamesOk<N>, -k: Mg.Name, -w: Mg.Rows, -t: U32, -ks: List<&2, Mg.Name>, p: Ls<N, w, t, ks>) -> Ls<Rk.Named(N, k), w, t, ks>:
  match p:
    case Ls{p, c, o}:
      Ls{Rk.labs_named(N, no, k, w, Mg.Idx(t), ks, p), c, o}

def at_sub(-l: Se.Lts, -l2: Se.Lts, s: Se.Sub<l, l2>, -i: U32, -k: Mg.Name, a: Rn.At<l, i, k>) -> Rn.At<l2, i, k>:
  match a:
    case Rn.At{b, p, n, in}:
      Rn.At{b, p, n, Se.in_sub(l, l2, Se.Lt{i, b, p, n, k}, s, in)}

def sk_rows(its: List<&2, Bk.Item>, -st: List<&2, U32>, -N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -l: Se.Lts, -w2: Mg.Rows, +e: Mg.Ext<w, w2>, s: Sk(its, st, N, ds, w, l)) -> Sk(its, st, N, ds, w2, l):
  match its:
    case Nil{}:
      s
    case Con{Bk.Item.quan{+q}, +its}:
      top_map(x => {x == Qu(q) : U32}, x => {x == Qu(q) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => p, r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.nat{+n}, +its}:
      top_map(x => {x == Cap(n) : U32}, x => {x == Cap(n) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => p, r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.name{+k}, +its}:
      top_map(x => Rn.At<l, x, k>, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => p, r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.names{+ks}, +its}:
      top_map(x => Ls<N, w, x, ks>, x => Ls<N, w2, x, ks>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => ls_rows(N, w, w2, e, x, ks, p), r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.bool{+b}, +its}:
      top_map(x => {x == Fl(b) : U32}, x => {x == Fl(b) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => p, r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.term{+T}, +its}:
      top_map(x => Tm<N, w, x, T>, x => Tm<N, w2, x, T>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), st, x => p => tm_rows(N, w, w2, e, x, T, p), r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), s)
    case Con{Bk.Item.def{Bk.Def{+k, +T, +v, +o}}, +its}:
      top_map(x => {x == Fl(o) : U32}, x => {x == Fl(o) : U32}, r => Top<r, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>>, r => Top<r, x => Tm<N, w2, x, v>, r => Top<r, x => Tm<N, w2, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w2, l)>>>, st, x => p => p, r0 => t0 => top_map(x => Tm<N, w, x, v>, x => Tm<N, w2, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>, r => Top<r, x => Tm<N, w2, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w2, l)>>, r0, x => p => tm_rows(N, w, w2, e, x, v, p), r1 => t1 => top_map(x => Tm<N, w, x, T>, x => Tm<N, w2, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w2, l)>, r1, x => p => tm_rows(N, w, w2, e, x, T, p), r2 => t2 => top_map(x => Rn.At<l, x, k>, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w2, l), r2, x => p => p, r => t => sk_rows(its, r, N, ds, w, l, w2, e, t), t2), t1), t0), s)
    case Con{Bk.Item.defs{es}, its}:
      s

def sk_named(its: List<&2, Bk.Item>, -st: List<&2, U32>, -N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -l: Se.Lts, +no: St.NamesOk<N>, -k0: Mg.Name, s: Sk(its, st, N, ds, w, l)) -> Sk(its, st, Rk.Named(N, k0), ds, w, l):
  match its:
    case Nil{}:
      s
    case Con{Bk.Item.quan{+q}, +its}:
      top_map(x => {x == Qu(q) : U32}, x => {x == Qu(q) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => p, r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.nat{+n}, +its}:
      top_map(x => {x == Cap(n) : U32}, x => {x == Cap(n) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => p, r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.name{+k}, +its}:
      top_map(x => Rn.At<l, x, k>, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => p, r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.names{+ks}, +its}:
      top_map(x => Ls<N, w, x, ks>, x => Ls<Rk.Named(N, k0), w, x, ks>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => ls_named(N, no, k0, w, x, ks, p), r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.bool{+b}, +its}:
      top_map(x => {x == Fl(b) : U32}, x => {x == Fl(b) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => p, r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.term{+T}, +its}:
      top_map(x => Tm<N, w, x, T>, x => Tm<Rk.Named(N, k0), w, x, T>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), st, x => p => tm_named(N, no, k0, w, x, T, p), r => t => sk_named(its, r, N, ds, w, l, no, k0, t), s)
    case Con{Bk.Item.def{Bk.Def{+k, +T, +v, +o}}, +its}:
      top_map(x => {x == Fl(o) : U32}, x => {x == Fl(o) : U32}, r => Top<r, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>>, r => Top<r, x => Tm<Rk.Named(N, k0), w, x, v>, r => Top<r, x => Tm<Rk.Named(N, k0), w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, Rk.Named(N, k0), ds, w, l)>>>, st, x => p => p, r0 => t0 => top_map(x => Tm<N, w, x, v>, x => Tm<Rk.Named(N, k0), w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>, r => Top<r, x => Tm<Rk.Named(N, k0), w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, Rk.Named(N, k0), ds, w, l)>>, r0, x => p => tm_named(N, no, k0, w, x, v, p), r1 => t1 => top_map(x => Tm<N, w, x, T>, x => Tm<Rk.Named(N, k0), w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, Rk.Named(N, k0), ds, w, l)>, r1, x => p => tm_named(N, no, k0, w, x, T, p), r2 => t2 => top_map(x => Rn.At<l, x, k>, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, Rk.Named(N, k0), ds, w, l), r2, x => p => p, r => t => sk_named(its, r, N, ds, w, l, no, k0, t), t2), t1), t0), s)
    case Con{Bk.Item.defs{es}, its}:
      s

def sk_sub(its: List<&2, Bk.Item>, -st: List<&2, U32>, -N: Mg.Names, -ds: Ctx.Defs(), -w: Mg.Rows, -l: Se.Lts, -l2: Se.Lts, +e: Se.Sub<l, l2>, s: Sk(its, st, N, ds, w, l)) -> Sk(its, st, N, ds, w, l2):
  match its:
    case Nil{}:
      s
    case Con{Bk.Item.quan{+q}, +its}:
      top_map(x => {x == Qu(q) : U32}, x => {x == Qu(q) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => p, r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.nat{+n}, +its}:
      top_map(x => {x == Cap(n) : U32}, x => {x == Cap(n) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => p, r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.name{+k}, +its}:
      top_map(x => Rn.At<l, x, k>, x => Rn.At<l2, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => at_sub(l, l2, e, x, k, p), r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.names{+ks}, +its}:
      top_map(x => Ls<N, w, x, ks>, x => Ls<N, w, x, ks>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => p, r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.bool{+b}, +its}:
      top_map(x => {x == Fl(b) : U32}, x => {x == Fl(b) : U32}, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => p, r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.term{+T}, +its}:
      top_map(x => Tm<N, w, x, T>, x => Tm<N, w, x, T>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), st, x => p => p, r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), s)
    case Con{Bk.Item.def{Bk.Def{+k, +T, +v, +o}}, +its}:
      top_map(x => {x == Fl(o) : U32}, x => {x == Fl(o) : U32}, r => Top<r, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>>, r => Top<r, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l2, x, k>, r => Sk(its, r, N, ds, w, l2)>>>, st, x => p => p, r0 => t0 => top_map(x => Tm<N, w, x, v>, x => Tm<N, w, x, v>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>>, r => Top<r, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l2, x, k>, r => Sk(its, r, N, ds, w, l2)>>, r0, x => p => p, r1 => t1 => top_map(x => Tm<N, w, x, T>, x => Tm<N, w, x, T>, r => Top<r, x => Rn.At<l, x, k>, r => Sk(its, r, N, ds, w, l)>, r => Top<r, x => Rn.At<l2, x, k>, r => Sk(its, r, N, ds, w, l2)>, r1, x => p => p, r2 => t2 => top_map(x => Rn.At<l, x, k>, x => Rn.At<l2, x, k>, r => Sk(its, r, N, ds, w, l), r => Sk(its, r, N, ds, w, l2), r2, x => p => at_sub(l, l2, e, x, k, p), r => t => sk_sub(its, r, N, ds, w, l, l2, e, t), t2), t1), t0), s)
    case Con{Bk.Item.defs{es}, its}:
      s
