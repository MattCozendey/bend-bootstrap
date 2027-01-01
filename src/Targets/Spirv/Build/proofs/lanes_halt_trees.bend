# The collection of a stop, from what the state between two dispatches says
# =========================================================================
#
# Halted.memory of lanes_now.bend says what the memory holds when the first lane collects in a stop: the words of the call and the watched frames hold their trees, for which flat arrays may
# stand. collect.stop of Compiler/Runtime/proofs/lane_stopped.bend asks for the trees with these arrays in them. Here: the first gives the second, so the collection of the stop does what it says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Cr
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Ga
import ../../../../Compiler/Runtime/proofs/lane_halted.bend as Hd
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_enter_control.bend as Cc
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_halt_places.bend as P

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# One text
# --------

def bare.same(x: Gc.Tree) -> {S.Tree.is_bare(x) == Sh.Tree.is_bare(x) : Bool}:
  match x:
    case Gc.Tree.leaf{_}:
      {==}
    case Gc.Tree.cell{_, _, xs}:
      bare.same(xs)
    case Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{+y, +rest}:
      %Equal.sym(Bool, S.Tree.is_bare(y), Sh.Tree.is_bare(y), bare.same(y)) : {Bool.and(_, S.Tree.is_bare(rest)) == Bool.and(Sh.Tree.is_bare(y), Sh.Tree.is_bare(rest)) : Bool}
      %Equal.sym(Bool, S.Tree.is_bare(rest), Sh.Tree.is_bare(rest), bare.same(rest)) : {Bool.and(Sh.Tree.is_bare(y), _) == Bool.and(Sh.Tree.is_bare(y), Sh.Tree.is_bare(rest)) : Bool}
      {==}

def Kids(+xs: Gc.Tree, +m: Words(), +ks: Spots()) -> Type:
  @+new: Spots() -> @+old: Spots() -> @+a: Nat -> S.Holds.at(xs, m, new, old, ks, Gc.At.list{a}) -> Sh.Sees.list(xs, m, new, old, ks, a)

# where the words of a cell are, for Holds.at of lanes_state.bend
def Where(+u: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat) -> Data:
  +n = Gc.Tree.count(xs)
  Gc.Alt(Gc.And(Gc.Spots.has(new, a, n), S.Holds.at(xs, m, new, old, ks, Gc.At.list{a})),
    Gc.Alt(Gc.And(Gc.Spots.has(old, a, n), S.Holds.at(xs, m, Nil{}, Gc.Spots.gen(old, a), ks, Gc.At.list{a})),
      Gc.Alt(Gc.And(Gc.Spots.has(ks, a, n), Gc.And(S.Yes(S.Tree.is_bare(xs)), S.Holds.at(xs, m, Nil{}, Nil{}, ks, Gc.At.list{a}))),
        Gc.And({u == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({n == 2n : Nat}, Gc.Holds.leaves(xs, m, a)))))))

def sees.where(+u: Nt.Cell, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Where(u, xs, m, new, old, ks, a), ih: Kids(xs, m, ks)) -> Sh.Where(u, xs, m, new, old, ks, a):
  match h:
    case Inl{(has, kids)}:
      Inl{(has, ih(new, old, a, kids))}
    case Inr{Inl{(has, kids)}}:
      Inr{Inl{(has, ih(Nil{}, Gc.Spots.gen(old, a), a, kids))}}
    case Inr{Inr{Inl{(has, (bare, kids))}}}:
      Inr{Inr{Inl{(has, ((%bare.same(xs) : {_ == True{} : Bool}; bare), ih(Nil{}, Nil{}, a, kids)))}}}
    case Inr{Inr{Inr{f}}}:
      Inr{Inr{Inr{f}}}

def sees.cell(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), w: Nt.Wd, h: S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{w}), ih: Kids(xs, m, ks)) ->
  Sh.Sees.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{w}):
  Nv.wd.at.f(0n, Data, w,
    u => S.Holds.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{u}), _ => Empty,
    u => Q => Q -> Kids(xs, m, ks) -> Sh.Sees.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{u}),
    +u => e0 => _ => Empty.absurd(Sh.Sees.at(Gc.Tree.cell{t, d, xs}, m, new, old, ks, Gc.At.word{u}), e0),
    {==},
    +u => +e => +a => +o => \{Tuple: p => \{Tuple: q => \{Tuple: size => \{Tuple: some => wh => ih0 => (p, (q, (size, (some, sees.where(u, xs, m, new, old, ks, a, wh, ih0))))); \{}}; \{}}; \{}}; \{}})(h)(ih)

# LEMMA: a word that holds a tree for the lanes holds it for the collector of a lane
def sees(x: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), p: Gc.At, h: S.Holds.at(x, m, new, old, ks, p)) -> Sh.Sees.at(x, m, new, old, ks, p):
  match x p h:
    case Gc.Tree.leaf{_} Gc.At.word{_} g:
      g
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w} g:
      sees.cell(t, d, xs, m, new, old, ks, w, g, +new1 => +old1 => +a => h0 => sees(xs, m, new1, old1, ks, Gc.At.list{a}, h0))
    case Gc.Tree.nil{} Gc.At.list{_} _:
      Unit{}
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a} Tuple{g, gs}:
      (sees(z, m, new, old, ks, Gc.At.word{Nt.Mem.get(m, a)}, g), sees(xs, m, new, old, ks, Gc.At.list{1n+a}, gs))
    case Gc.Tree.leaf{_} Gc.At.list{_} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.At.list{_} g:
      match g:
    case Gc.Tree.nil{} Gc.At.word{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.At.word{_} g:
      match g:

# The trees with the arrays in them
# ---------------------------------

# the word w holds y, which is z with arrays for some parts
def One(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +z: Gc.Tree, +w: Nt.Wd) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(A.Rep(ds, z, y), Sh.Sees.at(y, m, new, old, ks, Gc.At.word{w})))

def one(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dir: Ah.Dir.of(m, ds), +z: Gc.Tree, +w: Nt.Wd, h: S.Holds(m, S.Lay{new, old}, ks, z, w)) -> One(ds, m, new, old, ks, z, w):
  match h:
    case Inl{g}:
      (z, (Ah.rep.refl(ds, z), sees(z, m, new, old, ks, Gc.At.word{w}, g)))
    case Inr{(+es, (+dir2, (+y, (+rep, g))))}:
      (y, ((%Ah.dir.of.same(m, es, ds, dir2, dir) : A.Rep(_, z, y); rep), sees(y, m, new, old, ks, Gc.At.word{w}, g)))

# as Holds.all: the words ws, which are in no memory
def Many(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +zs: Gc.Tree, +ws: Words()) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And(A.Rep(ds, zs, ys), C.Sees.all(ys, m, new, old, ks, ws)))

def many.con(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +x: Gc.Tree, +rest: Gc.Tree, +w: Nt.Wd, +more: Words(), h: One(ds, m, new, old, ks, x, w), g: Many(ds, m, new, old, ks, rest, more)) -> Many(ds, m, new, old, ks, Gc.Tree.con{x, rest}, Con{w, more}):
  (+y, (r1, s1)) = h
  (+ys, (r2, s2)) = g
  (Gc.Tree.con{y, ys}, ((r1, r2), (s1, s2)))

def many(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dir: Ah.Dir.of(m, ds), zs: Gc.Tree, ws: Words(), h: S.Holds.all(m, S.Lay{new, old}, ks, zs, ws)) -> Many(ds, m, new, old, ks, zs, ws):
  match zs ws h:
    case Gc.Tree.nil{} Nil{} _:
      (Gc.Tree.nil{}, (Unit{}, Unit{}))
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, gs}:
      many.con(ds, m, new, old, ks, x, rest, w, more, one(ds, m, new, old, ks, dir, x, w, g), many(ds, m, new, old, ks, dir, rest, more, gs))
    case Gc.Tree.nil{} Con{_, _} g:
      match g:
    case Gc.Tree.con{_, _} Nil{} g:
      match g:
    case Gc.Tree.leaf{_} _ g:
      match g:
    case Gc.Tree.cell{_, _, _} _ g:
      match g:

# the trees of the watched frames
def Trees(xs: List<&2, S.Frames()>) -> Gc.Tree:
  match xs:
    case Nil{}:
      Gc.Tree.nil{}
    case Con{fs, rest}:
      Gc.Tree.con{Re.Frames.tree(fs), Trees(rest)}

def Frames(+xs: List<&2, S.Noted>) -> Gc.Tree:
  Trees(S.Watched.noted(xs))

def trees.pure(xs: List<&2, S.Frames()>) -> Ak.Pure(Trees(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{fs, rest}:
      (Pu.frames(fs), trees.pure(rest))

def frames.count(xs: List<&2, S.Noted>) -> {List.length(&2, S.Noted, xs) == Gc.Tree.count(Frames(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Noted{_, _}, rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, S.Noted, rest), Gc.Tree.count(Frames(rest)), frames.count(rest))

def Listed(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +zs: Gc.Tree, +a: Nat) -> Data:
  Hp.Ex(Gc.Tree, ys => Gc.And(A.Rep(ds, zs, ys), Sh.Sees.list(ys, m, new, old, ks, a)))

def listed.con(+ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +x: Gc.Tree, +rest: Gc.Tree, +a: Nat, h: One(ds, m, new, old, ks, x, Nt.Mem.get(m, a)), g: Listed(ds, m, new, old, ks, rest, 1n+a)) -> Listed(ds, m, new, old, ks, Gc.Tree.con{x, rest}, a):
  (+y, (r1, s1)) = h
  (+ys, (r2, s2)) = g
  (Gc.Tree.con{y, ys}, ((r1, r2), (s1, s2)))

def listed(xs: List<&2, S.Frames()>, +ds: Blks(), +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dir: Ah.Dir.of(m, ds), +a: Nat, +w: Nt.Wd, +n: Nat, h: N.Watched.at(xs, m, S.Lay{new, old}, ks, a, w, n)) -> Listed(ds, m, new, old, ks, Trees(xs), a):
  match xs h:
    case Nil{} _:
      (Gc.Tree.nil{}, (Unit{}, Unit{}))
    case Con{+fs, +rest} Tuple{(g, _), gs}:
      listed.con(ds, m, new, old, ks, Re.Frames.tree(fs), Trees(rest), a, one(ds, m, new, old, ks, dir, Re.Frames.tree(fs), Nt.Mem.get(m, a), g), listed(rest, ds, m, new, old, ks, dir, 1n+a, w, n, gs))

# an array stands for one tree, so there are as many
def rep.count(+ds: Blks(), z: Gc.Tree, x: Gc.Tree, h: A.Rep(ds, z, x)) -> {Gc.Tree.count(z) == Gc.Tree.count(x) : Nat}:
  match z x h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.con{_, +zs} Gc.Tree.con{_, +xs} Tuple{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(zs), Gc.Tree.count(xs), rep.count(ds, zs, xs, r))
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.cell{_, _, _} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.con{_, _} g:
      match g:
    case Gc.Tree.nil{} Gc.Tree.leaf{_} g:
      match g:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.nil{} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} g:
      match g:

# The words of the watched frames
# -------------------------------

def sub.next(n: Nat, b: Nat, h: Gc.Le(1n+n, b)) -> {Nat.sub(b, n) == 1n+Nat.sub(b, 1n+n) : Nat}:
  match n b h:
    case 0n 1n+p _:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {1n+p == 1n+_ : Nat}
      {==}
    case 1n+k 1n+p g:
      sub.next(k, p, g)
    case 0n 0n g:
      K.ff({Nat.sub(0n, 0n) == 1n+Nat.sub(0n, 1n) : Nat}, g)
    case 1n+k 0n g:
      K.ff({Nat.sub(0n, 1n+k) == 1n+Nat.sub(0n, 2n+k) : Nat}, g)

def place.next(+base: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.sub(base, 959n) == 1n+P.First(base) : Nat}:
  sub.next(959n, base, K.le.trans(S.Watch.words(), Nat.add(4n, S.Watch.words()), base, L.le.up(4n, S.Watch.words()), h))

def Space(+start: Nat, +lim: Nat, +base: Nat, +o: Nat, +r: Gc.Regs, +new: Spots(), +old: Spots()) -> S.Space:
  S.Space{start, lim, base, o, r, S.Lay{new, old}}

def watch.first(+base: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.add(Nat.sub(base, 959n), 0n) == 1n+P.First(base) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.sub(base, 959n), 0n), Nat.sub(base, 959n), K.add.zero(Nat.sub(base, 959n))) : {_ == 1n+P.First(base) : Nat}
  place.next(base, h)

def watch.last(+base: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.add(Nat.sub(base, 959n), 958n) == Nat.add(959n, P.First(base)) : Nat}:
  %Equal.sym(Nat, Nat.sub(base, 959n), 1n+P.First(base), place.next(base, h)) : {Nat.add(_, 958n) == Nat.add(959n, P.First(base)) : Nat}
  Equal.cong(Nat, Nat, n => 1n+n, Nat.add(P.First(base), 958n), Nat.add(958n, P.First(base)), K.add.comm(P.First(base), 958n))

# LEMMA: the two words of numbers are where the collector looks for them
def marks(+m: Words(), +base: Nat, +n: Nat, +x: Nat, +h: Gc.Le(Nat.add(4n, S.Watch.words()), base), e: {Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd},
  f: {Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Wd.num{x} : Nt.Wd}) -> Lc.Marks(m, P.First(base), n, x):
  ((%K.sub.zero(P.First(base)) : {Nt.Mem.get(m, _) == Nt.Wd.num{n} : Nt.Wd}; %watch.first(base, h) : {Nt.Mem.get(m, Nat.sub(_, 1n)) == Nt.Wd.num{n} : Nt.Wd}; e),
    (%watch.last(base, h) : {Nt.Mem.get(m, _) == Nt.Wd.num{x} : Nt.Wd}; f))

# The collection
# --------------

# what the program and the machine have: the functions of the runtime, few words, and room for a words is asked for
def Program(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +n: Nat, +a: Nat) -> Data:
  Gc.And(Gc.Layout.fine(y), Gc.And(Rv.Wide(y), Gc.And(Gc.And(Gc.Funs.in(W.Funs(y), fs), {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Lc.Collect.fun(n)} : Maybe<&2, Nt.Fun>}), Gc.And(Gc.Le(n, Nu.n40()), Gc.Le(a, U32.to_nat(Gc.Ask.most()))))))

# the engine g has the pages of the registers, and ds are the arrays of m
def Engine(+y: Rt.Layout, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +ds: Blks()) -> Data:
  Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(En.Engine(g), Gc.And(Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)))))

# top: where the old space ended before; x: how many frames fewer than 64 may stay; ys: the trees of the call, zs: those of the watched frames, both with arrays in them
type Got is Data:
  Got{x: Nat, ys: Gc.Tree, zs: Gc.Tree, top: Nat}

def Ended(r: Gc.Regs, +top: Nat) -> Data:
  match r:
    case Gc.Regs{+hp, _, _, _, +top0, _, _, _}:
      Gc.Alt({top0 == top : Nat}, {hp == top : Nat})

def Got.is(e: Got, +ds: Blks(), +c: Ss.Call, +xs: List<&2, S.Noted>, +start: Nat, +z: Nat, +r: Gc.Regs, +m: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), +ws: Words()) -> Data:
  match e:
    case Got{x, ys, zs, +top}:
      Gc.And(Gc.And({x == 0n : Nat}, Gc.And(Ended(r, top), Gc.And(Gc.Le(start, top), Gc.Le(z, top)))), Gc.And(Gc.And(A.Rep(ds, Ss.Call.trees(c), ys), A.Rep(ds, Frames(xs), zs)), C.Sees.all(ys, m, news, olds, shown, ws)))

def Got.goes(+ps: Spots(), +on: Bool, e: Got, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +ws: Words(), +a: Nat, +f: Nt.Fn) -> Type:
  match e:
    case Got{+x, +ys, +zs, +top}:
      Cd.Finished(y, R.Places{start, lim, z}, Hd.None(), shown, us, Hd.After(us, z), Sd.Aim(y, a, z, top, ps, on), fs, P.First(base), x, m, r, g, ws, ys, zs, a, f, ds)

# the words ps are cells or other words between the first nursery and the nursery now, as those of a checkpoint. The collection of a stop at the call c ends as Finished says: the cells that the call and the watched frames need go to z, or the memory is full: then ps
# are as they were, but when the old space was so short that a words and the spare ones have no room behind the moved cells. on: they also stay when the cells move, as they are before the old space of the stop
def Collected(+ps: Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn) -> Type:
  Sigma<&1, &1, Got, e => Sigma<&1, &1, Got.is(e, ds, c, xs, start, z, r, m, news, olds, shown, ws), u => Got.goes(ps, on, e, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f)>>

def Early(on: Bool, +ps: Spots(), +base: Nat, +o: Nat) -> Data:
  match on:
    case True{}:
      Ap.Within(ps, base, o)
    case False{}:
      Unit

def early.high(ps: Spots(), +base: Nat, +o: Nat, +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), h: Ap.Within(ps, base, o)) -> Sh.High(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, _}, r}:
      (K.le.trans(4n, Nat.add(4n, S.Watch.words()), a, {==}, K.le.trans(Nat.add(4n, S.Watch.words()), base, a, far, l)), early.high(rest, base, o, far, r))

def early.out(ps: Spots(), +base: Nat, +o: Nat, +hi: Nat, h: Ap.Within(ps, base, o)) -> W.Outside(ps, o, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{Tuple{_, e}, r}:
      (Inl{e}, early.out(rest, base, o, hi, r))

def lasting(on: Bool, +ps: Spots(), +y: Rt.Layout, +a: Nat, +z: Nat, +top: Nat, +base: Nat, +o: Nat, +hi: Nat, +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), h: Early(on, ps, base, o)) -> Sd.Lasting(Sd.Aim(y, a, z, top, ps, on), o, hi):
  match on h:
    case True{} +w:
      (early.high(ps, base, o, far, w), early.out(ps, base, o, hi, w))
    case False{} _:
      Unit{}

def base.far(+y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r)) -> Gc.Le(Nat.add(4n, S.Watch.words()), base):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (_, (_, ((b4, _), _))) = h
      b4

def base.low(+y: Rt.Layout, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, r: Gc.Regs, h: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r)) -> Gc.Le(base, Rt.Layout.start(y)):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      (_, (_, ((_, (lo, _)), _))) = h
      lo

def engine.dir.go(+m: Words(), +ds: Blks(), +max: Nat, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +p: Nat, h: Gc.And(Gc.Le(p, max), Gc.Le(max, U32.to_nat(Gc.Pages.most())))) -> Ah.Dir.of(m, ds):
  (_, +most) = h
  Ah.dir.in(m, ds, max, most, flat)

def engine.dir(+y: Rt.Layout, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +ds: Blks(), h: Engine(y, m, r, g, ds)) -> Ah.Dir.of(m, ds):
  (_, (ok, (_, +flat))) = h
  engine.dir.go(m, ds, Hp.Eng.max(g), flat, Hp.Eng.pages(g), En.engine.split(g, ok))

def Marked(+m: Words(), +base: Nat, +n: Nat) -> Data:
  Gc.And({Nt.Mem.get(m, Nat.sub(Nat.add(Nat.sub(base, 959n), 0n), 1n)) == Nt.Wd.num{n} : Nt.Wd}, Hp.Ex(Nat, x => Gc.And({Nt.Mem.get(m, Nat.add(Nat.sub(base, 959n), 958n)) == Nt.Wd.num{x} : Nt.Wd}, {x == 0n : Nat})))

def Fitted(+y: Rt.Layout, +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs) -> Data:
  Hp.Ex(Nat, hp0 => Hp.Ex(Nat, l => Hp.Ex(Nat, top0 => Hp.Ex(Nat, end => Hp.Ex(Nt.Wd, next => Hp.Ex(Nat, hp => Hp.Ex(Nat, top => Gc.And({r == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs}, Sd.Fits(y, start, lim, o, z, gaps, hp0, l, top0, end, next, news, olds, hp, top)))))))))

def out.of(ps: Spots(), +lo: Nat, +start: Nat, +hp: Nat, +top: Nat, +st: Gc.Le(start, top), h: Ap.Within(ps, lo, start)) -> Sm.Spots.out(ps, start, hp, top):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, +e}, w}:
      (Inl{e}, (K.le.trans(Nat.add(n, a), start, top, e, st), out.of(rest, lo, start, hp, top, st, w)))

def before.watch(ps: Spots(), +w: Nat, +n: Nat, +lo: Nat, +hi: Nat, +e: Gc.Le(Nat.add(n, w), lo), h: Ap.Within(ps, lo, hi)) -> Hp.Spots.apart(ps, w, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, _}, r}:
      (Inl{K.le.trans(Nat.add(n, w), lo, a, e, l)}, before.watch(rest, w, n, lo, hi, e, r))

def ended.of(+hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +o: Nat, +lim: Nat, +start: Nat, +hp: Nat, +top: Nat, h: Gc.Alt(Gc.And({l == lim : Nat}, Gc.And({hp0 == hp : Nat}, {top0 == top : Nat})), Gc.And({Nat.is_eq(l, lim) == False{} : Bool}, Gc.And({start == hp : Nat}, {hp0 == top : Nat})))) ->
  Ended(Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, top):
  match h:
    case Inl{Tuple{_, Tuple{_, e}}}:
      Inl{e}
    case Inr{Tuple{_, Tuple{_, e}}}:
      Inr{e}

def last.of(+ys: Gc.Tree, +zs: Gc.Tree, +m: Words(), +news: Spots(), +olds: Spots(), +shown: Spots(), +w: Nat, +x: Nat, +ws: Words(), +y: Rt.Layout, +r: Gc.Regs, +g: Hp.Eng, h: C.State(y, Hd.None(), shown, w, x, m, r, g, news, olds, ws, ys, zs)) -> C.Sees.all(ys, m, news, olds, shown, ws):
  (_, (_, (_, (_, (_, (_, s)))))) = h
  s

def collect.end(+ps: Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  +x: Nat, +ys: Gc.Tree, +zs: Gc.Tree, +hp0: Nat, +l: Nat, +top0: Nat, +end: Nat, +next: Nt.Wd, +hp: Nat, +top: Nat, +hx: {x == 0n : Nat}, +ry: A.Rep(ds, Ss.Call.trees(c), ys), +rz: A.Rep(ds, Frames(xs), zs), +er: {r == Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next} : Gc.Regs},
  +fits: Sd.Fits(y, start, lim, o, z, gaps, hp0, l, top0, end, next, news, olds, hp, top), +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: Early(on, ps, base, o),
  +known: Gc.And(C.Asks(y, Hd.None(), fs, Gc.Tree.count(ys), x, a, zs), Gc.And(Sd.Place(y, start, lim, o, z, gaps, shown, us, P.First(base), Ga.Most(g)), C.State(y, Hd.None(), shown, P.First(base), x, m, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, news, olds, ws, ys, zs))), +arrays: C.Arrays(m, g, ys, zs, ds)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (+way, (((+fn, _), ((_, (+ht, (+zt, _))), _)))) = fits
  (+asks, (+place, +state)) = known
  +st = K.le.trans(start, hp, top, Wr.fit.le(news, start, hp, fn), ht)
  +ab = L.le.eq(Nat.add(S.Watch.words(), P.First(base)), base, P.first.back(base, far))
  %Equal.sym(Gc.Regs, r, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, er) : Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, _, us, m, g, ds, c, ws, xs, a, f)
  (Got{x, ys, zs, top}, (((hx, (ended.of(hp0, l, top0, end, next, o, lim, start, hp, top, way), (st, zt))), ((ry, rz), last.of(ys, zs, m, news, olds, shown, P.First(base), x, ws, y, Gc.Regs{hp0, l, Nt.Wd.adr{o}, Nt.Wd.adr{0n}, top0, 0n, end, next}, g, state))), Sd.collect.stop(ps, on, y, start, lim, o, z, gaps, shown, us, fs, P.First(base), x, ys, zs, a, ds, m, g, news, olds, ws, hp0, l, top0, end, next, hp, top, f,
    asks, place, fits, state, arrays, cp, out.of(ps, base, start, hp, top, st, wi), before.watch(ps, P.First(base), S.Watch.words(), base, start, ab, wi), lasting(on, ps, y, a, z, top, base, o, Ga.Most(g), far, ea))))

def collect.go(+ps: Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  prog: Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), eng: Engine(y, m, r, g, ds), +place: Sd.Place(y, start, lim, o, z, gaps, shown, us, P.First(base), Ga.Most(g)), +far: Gc.Le(Nat.add(4n, S.Watch.words()), base), fitted: Fitted(y, news, olds, start, lim, o, z, gaps, r),
  marked: Marked(m, base, List.length(&2, S.Noted, xs)), call: Many(ds, m, news, olds, shown, Ss.Call.trees(c), ws), frames: Listed(ds, m, news, olds, shown, Frames(xs), Nat.add(Nat.sub(base, 959n), 0n)), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: Early(on, ps, base, o)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (+fine, (+wide, ((+funs, +found), (+few, +ask)))) = prog
  (+pg, (+ok, (+pages, +flat))) = eng
  (+hp0, (+l, (+top0, (+end, (+next, (+hp, (+top, (+er, +fits)))))))) = fitted
  (+count, (+x, (+last, +hx))) = marked
  (+ys, (+ry, +sy)) = call
  (+zs, (+rz, +sz)) = frames
  +ny = rep.count(ds, Ss.Call.trees(c), ys, ry)
  +nz = Equal.trans(Nat, List.length(&2, S.Noted, xs), Gc.Tree.count(Frames(xs)), Gc.Tree.count(zs), frames.count(xs), rep.count(ds, Frames(xs), zs, rz))
  +mk = {(%nz : Lc.Marks(m, P.First(base), _, x); marks(m, base, List.length(&2, S.Noted, xs), x, far, count, last)) : Lc.Marks(m, P.First(base), Gc.Tree.count(zs), x)}
  +sz1 = {(%watch.first(base, far) : Sh.Sees.list(zs, m, news, olds, shown, _); sz) : Sh.Sees.list(zs, m, news, olds, shown, 1n+P.First(base))}
  +vy = Ak.rep.valid(ds, Ss.Call.trees(c), ys, Pu.call(c), ry)
  +vz = Ak.rep.valid(ds, Frames(xs), zs, trees.pure(S.Watched.noted(xs)), rz)
  +asks = {(%ny : C.Asks(y, Hd.None(), fs, _, x, a, zs); (fine, (wide, ((funs, found), ((few, ((%Equal.sym(Nat, x, 0n, hx) : Gc.Le(_, 24n); {==}), K.le.trans(C.Kept.most(zs, x), 64n, U32.to_nat(Cr.Many()), Cd.kept.most(zs, x, (%Equal.sym(Nat, x, 0n, hx) : Gc.Le(_, 24n); {==})), {==}))), (Unit{}, ask)))))) : C.Asks(y, Hd.None(), fs, Gc.Tree.count(ys), x, a, zs)}
  +pg1 = {(%er : {Gc.Regs.end(_) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}; pg) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  collect.end(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, us, m, g, ds, c, ws, xs, a, f, x, ys, zs, hp0, l, top0, end, next, hp, top, hx, ry, rz, er, fits, far, cp, wi, ea,
    (asks, (place, (pg1, (ok, (pages, ((Unit{}, Unit{}), (mk, (sz1, sy)))))))), (flat, (vy, vz)))

# LEMMA: the state of a stop gives what the collection needs
def collect(+ps: Spots(), +on: Bool, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  +prog: Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), +eng: Engine(y, m, r, g, ds), +places: N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r), +named: P.Named(us, start, lim, base, o, z, gaps),
  +holds: S.Holds.all(m, S.Lay{news, olds}, shown, Ss.Call.trees(c), ws), watched: N.Halted.watched(c, N.Call.word(c, ws), xs, m, shown, Space(start, lim, base, o, r, news, olds)), +cp: Sh.Cells(ps), +wi: Ap.Within(ps, base, start), +ea: Early(on, ps, base, o)) ->
  Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  (_, (((mark0, _), keeps), +frames)) = watched
  +dir = engine.dir(y, m, r, g, ds, eng)
  collect.go(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, us, m, g, ds, c, ws, xs, a, f, prog, eng,
    P.place(y, shown, news, olds, start, lim, base, o, z, gaps, r, us, Ga.Most(g), places, named), base.far(y, shown, news, olds, start, lim, base, o, z, gaps, r, places), P.fits(y, shown, news, olds, start, lim, base, o, z, gaps, r, places),
    (mark0, (0n, (keeps, {==}))), many(ds, m, news, olds, shown, dir, Ss.Call.trees(c), ws, holds),
    listed(S.Watched.noted(xs), ds, m, news, olds, shown, dir, Nat.add(Nat.sub(base, 959n), 0n), N.Call.word(c, ws), List.length(&2, Fl.Frame, S.Call.frames(c)), frames), cp, wi, ea)

# From the state as it is written down
# ------------------------------------

# the engine of the machine: it has p pages, and may get all that addresses can name. oks: what the host answers
def Eng(+p: Nat, +oks: List<&2, Bool>) -> Hp.Eng:
  Hp.Eng{p, U32.to_nat(Gc.Pages.most()), oks}

# what Counts says of the pages
def counts.le(+v: Mm.Buffers, +p: Nat, h: Ls.Counts(True{}, v, 1, 16n, p)) -> Gc.Le(p, U32.to_nat(Gc.Pages.most())):
  (+q, (+le, (+lt, _))) = h
  K.le.trans(p, q, U32.to_nat(Gc.Pages.most()), le, K.lt.weak(q, Nu.n65536(), lt))

def pages.no(-G: Type, +w: Nat, +a: Nat, +one: Gc.Le(1n, w), e: {0n == Nat.add(w, a) : Nat}) -> G:
  K.ff(G, (%Equal.sym(Nat, 0n, Nat.add(w, a), e) : Gc.Le(1n, _); K.le.trans(1n, w, Nat.add(w, a), one, K.le.add(w, a))))

# so many words are the pages that they are
def pages.eq(p: Nat, q: Nat, +w: Nat, +one: Gc.Le(1n, w), +e: {Nat.mul(p, w) == Nat.mul(q, w) : Nat}) -> {p == q : Nat}:
  match p q:
    case 0n 0n:
      {==}
    case 0n 1n+(+k):
      pages.no({0n == 1n+k : Nat}, w, Nat.mul(k, w), one, e)
    case 1n+(+k) 0n:
      pages.no({1n+k == 0n : Nat}, w, Nat.mul(k, w), one, Equal.sym(Nat, Nat.add(w, Nat.mul(k, w)), 0n, e))
    case 1n+(+k) 1n+(+j):
      +a = Nat.mul(k, w)
      +b = Nat.mul(j, w)
      Equal.cong(Nat, Nat, n => 1n+n, k, j, pages.eq(k, j, w, one, L.le.anti(a, b, L.le.less(w, a, b, L.le.eq(Nat.add(w, a), Nat.add(w, b), e)), L.le.less(w, b, a, L.le.eq(Nat.add(w, b), Nat.add(w, a), Equal.sym(Nat, Nat.add(w, a), Nat.add(w, b), e))))))

# LEMMA: the engine and the arrays of the state are what the collection needs
def engine.of(+y: Rt.Layout, +m: Words(), +r: Gc.Regs, +v: Mm.Buffers, +p: Nat, +oks: List<&2, Bool>, +ds: Blks(), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, U32.to_nat(Gc.Pages.most())), +end: {Gc.Regs.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, +le: Gc.Le(Rt.Layout.pages(y), p), +counts: Ls.Counts(True{}, v, 1, 16n, p)) ->
  Engine(y, m, r, Eng(p, oks), ds):
  (end, ((counts.le(v, p, counts), K.le.refl(U32.to_nat(Gc.Pages.most()))), (le, flat)))

# what the state of a stop leaves open: where the memory is, the registers of the collector, the pages, the blocks of the arrays and the watched frames
type Stop is Data:
  Stop{shown: Spots(), news: Spots(), olds: Spots(), start: Nat, lim: Nat, base: Nat, o: Nat, z: Nat, gaps: Nat, r: Gc.Regs, p: Nat, ds: Blks(), xs: List<&2, S.Noted>, b: Nat, x: U32}

# the spare words have room in the checkpoint
def Roomy(ck: Maybe<&2, Ss.Call>, +y: Rt.Layout, +b: Nat) -> Data:
  match ck:
    case None{}:
      Unit
    case Some{_}:
      Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b)

def sure.room(+y: Rt.Layout, h: Ss.Here, +m: Words(), +a: Nat, +n: Nat, +b: Nat, e: N.Check.sure(y, h, m, a, n, b)) -> Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b):
  match h e:
    case Ss.Here{_, _, _, _, _} Tuple{Tuple{_, Tuple{_, r}}, _}:
      r

def check.room(+bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +m: Words(), +v: Mm.Buffers, ck: Maybe<&2, Ss.Call>, +b: Nat, h: N.Check.at(N.Prog{bs, n, y, top, two, ms}, q, S.Cells{m, Nil{}, Nil{}, Nil{}}, v, ck, b)) -> Roomy(ck, y, b):
  match ck h:
    case None{} _:
      Unit{}
    case Some{_} Tuple{+h0, Tuple{+a, Tuple{_, Tuple{+ws, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, su}}}}}}}}}}}}}:
      sure.room(y, h0, m, a, List.length(&2, Nt.Wd, ws), b, su)

# the rest of the state: where the cells are, the watched frames, the arrays, the room behind the checkpoint, and the shown cells
def Stop.kept(e: Stop, +y: Rt.Layout, +two: Nat, +ck: Maybe<&2, Ss.Call>, +m: Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: Words()) -> Data:
  match e:
    case Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x}:
      Gc.And(N.Halted.places(y, shown, news, olds, start, lim, base, o, z, gaps, r), Gc.And(N.Halted.watched(c, N.Call.word(c, ws), xs, m, shown, Space(start, lim, base, o, r, news, olds)),
        Gc.And(Engine(y, m, r, Eng(p, Nil{}), ds), Gc.And({base == Rt.Layout.start(y) : Nat}, Gc.And(N.Halted.room(ck, two, v, b, x, z), N.Halted.shown(ck, y, shown, m))))))

# the machine has them, and the old space goes from o to z, as the checkpoint asks. The first nursery is before that of one lane
def Stop.is(e: Stop, +y: Rt.Layout, +n: Lr.Nums, +two: Nat, +ck: Maybe<&2, Ss.Call>, +m: Words(), +v: Mm.Buffers) -> Data:
  match e:
    case Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x}:
      Gc.And(Gc.And(Ls.Words(Gc.Regs.words(r), n, v, 0, 8n), Ls.Words(P.Us(start, lim, base, o, z, gaps), n, v, 0, 16n)), Gc.And(Gc.And(Ls.Counts(True{}, v, 1, 16n, p), Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v)),
        Gc.And(Gc.Le(base, Rt.Layout.start(y)), Gc.And(S.Link.is(v, two, G.At.last(), x), Gc.And(N.Halted.from(ck, y, b, x, shown, o, z), Gc.And(N.Halted.past(ck, b, start), Roomy(ck, y, b)))))))

def Stop.goes(e: Stop, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +m: Words(), +c: Ss.Call, +ws: Words(), +a: Nat, +f: Nt.Fn) -> Type:
  match e:
    case Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, _, _}:
      @+ps: Spots() -> @+on: Bool -> @+cp: Sh.Cells(ps) -> @+wi: Ap.Within(ps, base, start) -> @+ea: Early(on, ps, base, o) -> Collected(ps, on, y, fs, shown, news, olds, start, lim, base, z, r, P.Us(start, lim, base, o, z, gaps), m, Eng(p, oks), ds, c, ws, xs, a, f)

def Stopped(+y: Rt.Layout, +n: Lr.Nums, +two: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +ck: Maybe<&2, Ss.Call>, +m: Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: Words(), +a: Nat, +f: Nt.Fn) -> Type:
  Sigma<&1, &1, Stop, e => Sigma<&1, &1, Gc.And(Stop.is(e, y, n, two, ck, m, v), Stop.kept(e, y, two, ck, m, v, c, ws)), u => Stop.goes(e, y, fs, oks, m, c, ws, a, f)>>

# LEMMA: in the state of a stop at the call c, the collection ends as Finished says, whatever the host answers
def stopped(+pl: Spots(), +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +ws: Words(), +m: Words(), +v: Mm.Buffers, +links: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +a: Nat, +f: Nt.Fn,
  +size: Cc.Size(v, links), +prog: Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), a), h: N.Halted.memory(N.Prog{bs, n, y, top, two, ms}, q, c, ck, ws, m, v, pl)) -> Stopped(y, n, two, fs, oks, ck, m, v, c, ws, a, f):
  (+shown, (+news, (+olds, (+r, (+start, (+lim, (+base, (+o, (+z, (+gaps, (+xs, (+b, (+x, ((+places, (+named, (((+flat, _), (+p, (+end, +counts))), ((+ds, +arrays), ((+p2, (+end2, (+le2, _))), _))))), ((+holds, +watched), (+chk, (+last, (+from, (+past, (+eb, (+room, (+shn, _)))))))))))))))))))))) = h
  +same = pages.eq(p2, p, Nt.Page.words(), {==}, Equal.trans(Nat, Nat.mul(p2, Nt.Page.words()), Gc.Regs.end(r), Nat.mul(p, Nt.Page.words()), Equal.sym(Nat, Gc.Regs.end(r), Nat.mul(p2, Nt.Page.words()), end2), end))
  +least = {(%same : Gc.Le(Rt.Layout.pages(y), _); le2) : Gc.Le(Rt.Layout.pages(y), p)}
  (Stop{shown, news, olds, start, lim, base, o, z, gaps, r, p, ds, xs, b, x}, (((P.regs(n, v, links, size, start, lim, base, o, z, gaps, r, named), ((counts, flat), (base.low(y, shown, news, olds, start, lim, base, o, z, gaps, r, places), (last, (from, (past, check.room(bs, n, y, top, two, ms, q, m, v, ck, b, chk))))))),
    (places, (watched, (engine.of(y, m, r, v, p, Nil{}, ds, arrays, end, least, counts), (eb, (room, shn)))))),
    +ps => +on => +cp => +wi => +ea => collect(ps, on, y, fs, shown, news, olds, start, lim, base, o, z, gaps, r, P.Us(start, lim, base, o, z, gaps), m, Eng(p, oks), ds, c, ws, xs, a, f, prog, engine.of(y, m, r, v, p, oks, ds, arrays, end, least, counts), places, P.named(start, lim, base, o, z, gaps), holds, watched, cp, wi, ea)))
