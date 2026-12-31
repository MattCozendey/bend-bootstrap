# After a collection: what the lane holds
# =======================================
#
# A collection of a lane says what became of the roots, with the arrays in them (Landed of ../../../../Compiler/Runtime/proofs/lane_back.bend). Here this is what the state of the lanes says: the call has its words (S.Holds.all),
# and the lane still watches the first frames of those that it noted (Halted.watched of lanes_now.bend).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as Lh
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lane_roots.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T
import ./lanes_halt_moves.bend as Hm
import ./lanes_halt_frames.bend as F

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# The words of a call
# -------------------

def one(+es: Blks(), +m: Words(), +cs: Spots(), +ks: Spots(), +dir: Ah.Dir.of(m, es), +z: Gc.Tree, +y: Gc.Tree, +w: Nt.Wd, r: A.Rep(es, z, y), g: Sh.Sees.at(y, m, Nil{}, cs, ks, Gc.At.word{w})) -> S.Holds(m, S.Lay{Nil{}, cs}, ks, z, w):
  Inr{(es, (dir, (y, (r, Hm.holds(y, m, Nil{}, cs, ks, Gc.At.word{w}, g)))))}

# LEMMA: the words hold the trees that the trees with arrays stand for
def all(zs: Gc.Tree, ys: Gc.Tree, ws: Words(), +es: Blks(), +m: Words(), +cs: Spots(), +ks: Spots(), +dir: Ah.Dir.of(m, es), r: A.Rep(es, zs, ys), g: Lc.Sees.all(ys, m, Nil{}, cs, ks, ws)) -> S.Holds.all(m, S.Lay{Nil{}, cs}, ks, zs, ws):
  match zs ys ws r g:
    case Gc.Tree.nil{} Gc.Tree.nil{} Nil{} _ _:
      Unit{}
    case Gc.Tree.con{+z, +zs1} Gc.Tree.con{+y, +rest} Con{+w, +more} Tuple{r0, r1} Tuple{g0, g1}:
      (one(es, m, cs, ks, dir, z, y, w, r0, g0), all(zs1, rest, more, es, m, cs, ks, dir, r1, g1))
    case Gc.Tree.nil{} Gc.Tree.nil{} Con{_, _} _ e:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.con{_, _} Nil{} _ e:
      match e:
    case _ Gc.Tree.leaf{_} _ _ e:
      match e:
    case _ Gc.Tree.cell{_, _, _} _ _ e:
      match e:
    case Gc.Tree.nil{} Gc.Tree.con{_, _} _ e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} _ e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.nil{} _ e _:
      match e:
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} _ e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} _ e _:
      match e:
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} _ e _:
      match e:

# The watched frames
# ------------------

# the first ones that the lane noted
def Noted.take(k: Nat, xs: List<&2, S.Noted>) -> List<&2, S.Noted>:
  match k xs:
    case 1n+p Con{x, rest}:
      Con{x, Noted.take(p, rest)}
    case _ _:
      Nil{}

def take.fewer(k: Nat, xs: List<&2, S.Noted>) -> Gc.Le(List.length(&2, S.Noted, Noted.take(k, xs)), List.length(&2, S.Noted, xs)):
  match k xs:
    case 1n+p Con{x, rest}:
      take.fewer(p, rest)
    case 0n +xs:
      K.le.of_zero(List.length(&2, S.Noted, xs))
    case 1n+_ Nil{}:
      {==}

def noted.frames(k: Nat, xs: List<&2, S.Noted>) -> {T.Frames(Noted.take(k, xs)) == Lc.take(k, T.Frames(xs)) : Gc.Tree}:
  match k xs:
    case 0n +ys:
      {==}
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{S.Noted{+f, +fs}, +rest}:
      Lr.con.eq(Re.Frames.tree(Con{f, fs}), T.Frames(Noted.take(p, rest)), Lc.take(p, T.Frames(rest)), noted.frames(p, rest))

def noted.fine(k: Nat, xs: List<&2, S.Noted>, +c: Ss.Call, +j: Nat, h: N.Noted.fine(xs, c, j)) -> N.Noted.fine(Noted.take(k, xs), c, j):
  match k xs h:
    case 0n +ys _:
      Unit{}
    case 1n+p Nil{} _:
      Unit{}
    case 1n+p Con{S.Noted{+f, +fs}, +rest} Tuple{a, r}:
      (a, noted.fine(p, rest, c, 1n+List.length(&2, Fl.Frame, fs), r))

def noted.at(k: Nat, xs: List<&2, S.Noted>, +m: Words(), +y: S.Lay, +ks: Spots(), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(S.Watched.noted(xs), m, y, ks, a, w, n)) -> N.Watched.at(S.Watched.noted(Noted.take(k, xs)), m, y, ks, a, w, n):
  match k xs h:
    case 0n +ys _:
      Unit{}
    case 1n+p Nil{} _:
      Unit{}
    case 1n+p Con{S.Noted{+f, +fs}, +rest} Tuple{g, r}:
      (g, noted.at(p, rest, m, y, ks, 1n+a, w, n, r))

# LEMMA: they are where they were, in the new memory. zs, ys: what stands for their trees before and after it
def watched(xs: List<&2, S.Frames()>, zs: Gc.Tree, ys: Gc.Tree, +ds: Blks(), +es: Blks(), +fs: S.Frames(), +ss: Gw.Steps(), +m: Words(), +y0: S.Lay, +k0: Spots(), +ks: Spots(), +w: Nt.Wd, +m1: Words(), +v: Nt.Wd, +cs: Spots(), +dir: Ah.Dir.of(m1, es), +a: Nat,
  h: N.Watched.at(xs, m, y0, k0, a, w, List.length(&2, Fl.Frame, fs)), r: A.Rep(ds, T.Trees(xs), zs), q: A.Rep(es, T.Trees(xs), ys), g: Gw.Went.at(zs, ss, m, Gc.At.list{a}, m1, Gc.At.list{a}), s: Sh.Sees.list(ys, m1, Nil{}, cs, ks, a), +mv: F.Moved(ds, fs, ss, m, ks, w, m1, v)) ->
  N.Watched.at(xs, m1, S.Lay{Nil{}, cs}, ks, a, v, List.length(&2, Fl.Frame, fs)):
  match xs zs ys h r q g s:
    case Nil{} _ _ _ _ _ _ _:
      Unit{}
    case Con{+x, +rest} Gc.Tree.con{+z, +zs1} Gc.Tree.con{+y, +ys1} Tuple{Tuple{_, Tuple{+le, +e}}, h1} Tuple{+r0, r1} Tuple{q0, q1} Tuple{g0, g1} Tuple{s0, s1}:
      +n = List.length(&2, Fl.Frame, fs)
      +i = Nat.sub(n, List.length(&2, Fl.Frame, x))
      ((one(es, m1, cs, ks, dir, Re.Frames.tree(x), y, Nt.Mem.get(m1, a), q0, s0), (le, Equal.trans(Nt.Wd, Nt.Mem.get(m1, a), Gw.Steps.word(ss, Nt.Mem.get(m, a)), N.Frame.down(i, m1, v), Equal.sym(Nt.Wd, Gw.Steps.word(ss, Nt.Mem.get(m, a)), Nt.Mem.get(m1, a), F.went.word(ds, x, ss, m, Nt.Mem.get(m, a), m1, Nt.Mem.get(m1, a), z, r0, g0)),
          (%Equal.sym(Nt.Wd, Nt.Mem.get(m, a), N.Frame.down(i, m, w), e) : {Gw.Steps.word(ss, _) == N.Frame.down(i, m1, v) : Nt.Wd}; F.moved.down(i, fs, ds, ss, m, ks, w, m1, v, K.sub.le(n, List.length(&2, Fl.Frame, x)), mv))))),
        watched(rest, zs1, ys1, ds, es, fs, ss, m, y0, k0, ks, w, m1, v, cs, dir, 1n+a, h1, r1, q1, g1, s1, mv))
    case Con{_, _} Gc.Tree.nil{} _ _ e _ _ _:
      match e:
    case Con{_, _} Gc.Tree.leaf{_} _ _ e _ _ _:
      match e:
    case Con{_, _} Gc.Tree.cell{_, _, _} _ _ e _ _ _:
      match e:
    case Con{_, _} Gc.Tree.con{_, _} Gc.Tree.nil{} _ _ e _ _:
      match e:
    case Con{_, _} Gc.Tree.con{_, _} Gc.Tree.leaf{_} _ _ e _ _:
      match e:
    case Con{_, _} Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} _ _ e _ _:
      match e:

# From the end of a collection
# ----------------------------

def lists.con(+rest: Gc.Tree, +vs: Words(), h: Gc.And(Lh.Lists(rest), {Gc.Tree.count(rest) == List.length(&2, Nt.Wd, vs) : Nat})) -> Gc.And(Lh.Lists(rest), {1n+Gc.Tree.count(rest) == 1n+List.length(&2, Nt.Wd, vs) : Nat}):
  (a, e) = h
  (a, Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(rest), List.length(&2, Nt.Wd, vs), e))

def lists.went(xs: Gc.Tree, +ss: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words(), h: Lc.Went.all(xs, ss, m, ws, n, vs)) -> Gc.And(Lh.Lists(xs), {Gc.Tree.count(xs) == List.length(&2, Nt.Wd, vs) : Nat}):
  match xs ws vs h:
    case Gc.Tree.nil{} Nil{} Nil{} _:
      (Unit{}, {==})
    case Gc.Tree.con{_, +rest} Con{_, more} Con{_, +vs1} Tuple{_, g}:
      lists.con(rest, vs1, lists.went(rest, ss, m, more, n, vs1, g))
    case Gc.Tree.nil{} Con{_, _} _ e:
      match e:
    case Gc.Tree.nil{} Nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} _ e:
      match e:
    case Gc.Tree.con{_, _} Con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ _ e:
      match e:

def lists.sees(xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), vs: Words(), h: Lc.Sees.all(xs, m, new, old, ks, vs)) -> Gc.And(Lh.Lists(xs), {Gc.Tree.count(xs) == List.length(&2, Nt.Wd, vs) : Nat}):
  match xs vs h:
    case Gc.Tree.nil{} Nil{} _:
      (Unit{}, {==})
    case Gc.Tree.con{_, +rest} Con{_, +vs1} Tuple{_, g}:
      lists.con(rest, vs1, lists.sees(rest, m, new, old, ks, vs1, g))
    case Gc.Tree.nil{} Con{_, _} e:
      match e:
    case Gc.Tree.con{_, _} Nil{} e:
      match e:
    case Gc.Tree.leaf{_} _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ e:
      match e:

# what is known before it: ys and zs stand for the trees of the call and of the watched frames; new and old: the cells that the lane had. And after it: ys1 and zs1
def Known(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree) -> Data:
  Gc.And(Gc.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), Gc.Le(List.length(&2, S.Noted, xs), 24n))), Gc.And(Gc.And(A.Rep(ds, Ss.Call.trees(c), ys), Lc.Sees.all(ys, m, new, old, ks, ws)), Gc.And(A.Rep(ds, T.Frames(xs), zs),
    Gc.And(N.Noted.fine(xs, c, 0n), N.Watched.at(S.Watched.noted(xs), m, S.Lay{new, old}, k0, 1n+P.First(base), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)))))))

def Ended(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree) -> Data:
  Gc.And(Ke.Flat.kept(Nt.Mem.get(m1, Nt.Flat.at()), max, ds, Li.Tree.app(ys, Lc.Keep(x, ys, zs)), Li.Tree.app(ys1, zs1)),
    Gc.And(Gc.And(Lc.Went.all(ys, ss, m, ws, m1, vs), Gw.Went.at(Lc.Keep(x, ys, zs), ss, m, Gc.At.list{1n+P.First(base)}, m1, Gc.At.list{1n+P.First(base)})),
      Gc.And(Gc.And(Lc.Sees.all(ys1, m1, Nil{}, cs, ks, vs), Sh.Sees.list(zs1, m1, Nil{}, cs, ks, 1n+P.First(base))), Gc.And(Cd.Marks(m1, P.First(base), Gc.Tree.count(zs1), x), {x == 0n : Nat}))))

# the arrays es after it, and what stands for the trees then
def Stands(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree, +es: Blks()) -> Data:
  Gc.And(Ah.Dir.of(m1, es), Gc.And(A.Rep(es, Ss.Call.trees(c), ys1), Gc.And(A.Rep(es, T.Frames(Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)), zs1), {Gc.Tree.count(zs1) == List.length(&2, S.Noted, Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs)) : Nat})))

# zs is a list, as it stands for one
def rep.list(zs: Gc.Tree, ys: Gc.Tree, +ds: Blks(), r: A.Rep(ds, zs, ys), h: Lh.Lists(zs)) -> Lh.Lists(ys):
  match zs ys r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.con{_, +zs1} Gc.Tree.con{_, +ys1} Tuple{_, r1} h1:
      rep.list(zs1, ys1, ds, r1, h1)
    case Gc.Tree.nil{} Gc.Tree.con{_, _} e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.leaf{_} e _:
      match e:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} e _:
      match e:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} e _:
      match e:
    case Gc.Tree.leaf{_} _ _ e:
      match e:
    case Gc.Tree.cell{_, _, _} _ _ e:
      match e:

def trees.list(xs: List<&2, S.Frames()>) -> Lh.Lists(T.Trees(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      trees.list(rest)

def stands.of(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree, +es: Blks(), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +f1: A.Flat.is(Nt.Mem.get(m1, Nt.Flat.at()), es, max), +r: A.Rep(ds, Ss.Call.trees(c), ys), +q: A.Rep(ds, T.Frames(xs), zs), s: Gc.And(Ke.Sims(ys, ys1, ds, es), Ke.Sims(Lc.Keep(x, ys, zs), zs1, ds, es))) -> Stands(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, es):
  (s0, +s1) = s
  +f0 = Nt.Mem.get(m, Nt.Flat.at())
  +k = Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs))
  +xk = Noted.take(k, xs)
  +fk = {(%Equal.sym(Gc.Tree, T.Frames(xk), Lc.take(k, T.Frames(xs)), noted.frames(k, xs)) : A.Rep(ds, _, Lc.take(k, zs)); Lr.rep.take(k, T.Frames(xs), zs, ds, q)) : A.Rep(ds, T.Frames(xk), Lc.take(k, zs))}
  (Ah.dir.in(m1, es, max, most, f1), (Ah.kept.rep(max, most, f0, ds, es, Ss.Call.trees(c), ys, ys1, Pu.call(c), fl, r, s0), (Ah.kept.rep(max, most, f0, ds, es, T.Frames(xk), Lc.take(k, zs), zs1, T.trees.pure(S.Watched.noted(xk)), fl, fk, s1),
    Equal.trans(Nat, Gc.Tree.count(zs1), Gc.Tree.count(Lc.take(k, zs)), List.length(&2, S.Noted, xk), Lr.sims.count(Lc.take(k, zs), zs1, ds, es, rep.list(T.Frames(xk), Lc.take(k, zs), ds, fk, trees.list(S.Watched.noted(xk))), s1),
      Equal.sym(Nat, List.length(&2, S.Noted, xk), Gc.Tree.count(Lc.take(k, zs)), Equal.trans(Nat, List.length(&2, S.Noted, xk), Gc.Tree.count(T.Frames(xk)), Gc.Tree.count(Lc.take(k, zs)), T.frames.count(xk), T.rep.count(ds, T.Frames(xk), Lc.take(k, zs), fk)))))))

def split.of(+ds: Blks(), +es: Blks(), +ys: Gc.Tree, +ys1: Gc.Tree, +zs: Gc.Tree, +zs1: Gc.Tree, +vs: Words(), a: Gc.And(Lh.Lists(ys), {Gc.Tree.count(ys) == List.length(&2, Nt.Wd, vs) : Nat}), b: Gc.And(Lh.Lists(ys1), {Gc.Tree.count(ys1) == List.length(&2, Nt.Wd, vs) : Nat}), h: Ke.Sims(Li.Tree.app(ys, zs), Li.Tree.app(ys1, zs1), ds, es)) -> Gc.And(Ke.Sims(ys, ys1, ds, es), Ke.Sims(zs, zs1, ds, es)):
  (a0, a1) = a
  (b0, b1) = b
  Lr.split(ys, ys1, zs, zs1, ds, es, a0, b0, Equal.trans(Nat, Gc.Tree.count(ys1), List.length(&2, Nt.Wd, vs), Gc.Tree.count(ys), b1, Equal.sym(Nat, Gc.Tree.count(ys), List.length(&2, Nt.Wd, vs), a1)), h)

def room.of(+m1: Words(), +base: Nat, +x: Nat, +n: Nat, +k: Nat, +s: S.Space, +e0: {Nat.sub(S.Space.watch(s, 0n), 1n) == P.First(base) : Nat}, +e1: {S.Space.watch(s, 958n) == Nat.add(959n, P.First(base)) : Nat}, +ec: {n == k : Nat}, mk: Cd.Marks(m1, P.First(base), n, x), +le: {x == 0n : Nat}, +fk: Gc.Le(k, 24n)) -> Gc.And(N.Room.now(m1, s, k), N.Room.keeps(m1, s, 0n)):
  (a, +b) = mk
  +w : {Nt.Mem.get(m1, S.Space.watch(s, 958n)) == Nt.Wd.num{0n} : Nt.Wd} = (%le : {Nt.Mem.get(m1, S.Space.watch(s, 958n)) == Nt.Wd.num{_} : Nt.Wd}; %Equal.sym(Nat, S.Space.watch(s, 958n), Nat.add(959n, P.First(base)), e1) : {Nt.Mem.get(m1, _) == Nt.Wd.num{x} : Nt.Wd}; b)
  (((%ec : {Nt.Mem.get(m1, Nat.sub(S.Space.watch(s, 0n), 1n)) == Nt.Wd.num{_} : Nt.Wd}; %Equal.sym(Nat, Nat.sub(S.Space.watch(s, 0n), 1n), P.First(base), e0) : {Nt.Mem.get(m1, _) == Nt.Wd.num{n} : Nt.Wd}; a),
    (0n, (w, ({==}, fk)))), w)

def first.back(+base: Nat, +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n) == P.First(base) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.sub(base, 959n), 0n), 1n+P.First(base), T.watch.first(base, lb)) : {Nat.sub(_, 1n) == P.First(base) : Nat}
  K.sub.zero(P.First(base))

# LEMMA: after a collection the lane holds the words of its call, and it still watches the first frames
def after.of(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree, +start: Nat, +lim: Nat, +od: Nat, +rg: Gc.Regs, +es: Blks(), h: Known(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1), e: Ended(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1), st: Stands(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, es)) -> Gc.And(S.Holds.all(m1, S.Lay{Nil{}, cs}, ks, Ss.Call.trees(c), vs), N.Halted.watched(c, N.Call.word(c, vs), Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), m1, ks, S.Space{start, lim, base, od, rg, S.Lay{Nil{}, cs}})):
  ((_, (+lb, +fw)), ((+r, +s), (+q, (+nf, +wt)))) = h
  (_, ((+g, +gz), ((+s1, +sz), (+mk, +le)))) = e
  (+dir, (+r1, (+q1, +ec))) = st
  +k = Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs))
  +xk = Noted.take(k, xs)
  +fs = S.Call.frames(c)
  +qk = {(%Equal.sym(Gc.Tree, T.Frames(xk), Lc.take(k, T.Frames(xs)), noted.frames(k, xs)) : A.Rep(ds, _, Lc.take(k, zs)); Lr.rep.take(k, T.Frames(xs), zs, ds, q)) : A.Rep(ds, T.Frames(xk), Lc.take(k, zs))}
  +mv = F.call(c, ds, ss, m, new, old, ks, ws, m1, vs, ys, (r, (s, g)))
  (all(Ss.Call.trees(c), ys1, vs, es, m1, cs, ks, dir, r1, s1), (noted.fine(k, xs, c, 0n, nf), (room.of(m1, base, x, Gc.Tree.count(zs1), List.length(&2, S.Noted, xk), S.Space{start, lim, base, od, rg, S.Lay{Nil{}, cs}}, first.back(base, lb), T.watch.last(base, lb), ec, mk, le, K.le.trans(List.length(&2, S.Noted, xk), List.length(&2, S.Noted, xs), 24n, take.fewer(k, xs), fw)),
    (%Equal.sym(Nat, Nat.add(Nat.sub(base, 959n), 0n), 1n+P.First(base), T.watch.first(base, lb)) : N.Watched.at(S.Watched.noted(xk), m1, S.Lay{Nil{}, cs}, ks, _, N.Call.word(c, vs), List.length(&2, Fl.Frame, fs));
     watched(S.Watched.noted(xk), Lc.take(k, zs), zs1, ds, es, fs, ss, m, S.Lay{new, old}, k0, ks, N.Call.word(c, ws), m1, N.Call.word(c, vs), cs, dir, 1n+P.First(base), noted.at(k, xs, m, S.Lay{new, old}, k0, 1n+P.First(base), N.Call.word(c, ws), List.length(&2, Fl.Frame, fs), wt), qk, q1, gz, sz, mv)))))

def after.kept(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree, +start: Nat, +lim: Nat, +od: Nat, +rg: Gc.Regs, +h: Known(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1), +e: Ended(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +r: A.Rep(ds, Ss.Call.trees(c), ys), +q: A.Rep(ds, T.Frames(xs), zs), +g: Lc.Went.all(ys, ss, m, ws, m1, vs), +s1: Lc.Sees.all(ys1, m1, Nil{}, cs, ks, vs),
  f: Ke.Flat.kept(Nt.Mem.get(m1, Nt.Flat.at()), max, ds, Li.Tree.app(ys, Lc.Keep(x, ys, zs)), Li.Tree.app(ys1, zs1))) -> Gc.And(S.Holds.all(m1, S.Lay{Nil{}, cs}, ks, Ss.Call.trees(c), vs), N.Halted.watched(c, N.Call.word(c, vs), Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), m1, ks, S.Space{start, lim, base, od, rg, S.Lay{Nil{}, cs}})):
  (+es, (+f1, +sm)) = f
  after.of(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, start, lim, od, rg, es, h, e, stands.of(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, es, fl, f1, r, q, split.of(ds, es, ys, ys1, Lc.Keep(x, ys, zs), zs1, vs, lists.went(ys, ss, m, ws, m1, vs, g), lists.sees(ys1, m1, Nil{}, cs, ks, vs, s1), sm)))

def after(+c: Ss.Call, +ds: Blks(), +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +m: Words(), +m1: Words(), +new: Spots(), +old: Spots(), +k0: Spots(), +ks: Spots(), +cs: Spots(), +ws: Words(), +vs: Words(), +base: Nat, +x: Nat, +ss: Gw.Steps(), +xs: List<&2, S.Noted>, +ys: Gc.Tree, +zs: Gc.Tree, +ys1: Gc.Tree, +zs1: Gc.Tree, +start: Nat, +lim: Nat, +od: Nat, +rg: Gc.Regs, h: Known(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1), e: Ended(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1)) -> Gc.And(S.Holds.all(m1, S.Lay{Nil{}, cs}, ks, Ss.Call.trees(c), vs), N.Halted.watched(c, N.Call.word(c, vs), Noted.take(Cd.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(zs)), xs), m1, ks, S.Space{start, lim, base, od, rg, S.Lay{Nil{}, cs}})):
  ((+fl, +lb), ((+r, +s), (+q, +wt))) = h
  (+f, ((+g, +gz), ((+s1, +sz), +mk))) = e
  after.kept(c, ds, max, most, m, m1, new, old, k0, ks, cs, ws, vs, base, x, ss, xs, ys, zs, ys1, zs1, start, lim, od, rg, ((fl, lb), ((r, s), (q, wt))), (f, ((g, gz), ((s1, sz), mk))), fl, r, q, g, s1, f)
