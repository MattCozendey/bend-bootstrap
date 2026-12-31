# The checkpoint in a stop
# ========================
#
# The checkpoint is the words from the old space of one lane up to b, and the bottom frame. A stop that is not the last one of a turn leaves these words where they are, whether it finds memory or not. The last one
# collects them too: then nobody needs the checkpoint any more, but when it finds no memory the program goes back to it. Here: they are as they were then (held.same of lanes_ground_start.bend takes this).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Cd
import ../../../../Compiler/Runtime/proofs/lane_halted.bend as Hd
import ../../../../Compiler/Runtime/proofs/lane_major.bend as Mr
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_stopped.bend as Sd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_enter_control.bend as Cc
import ./lanes_halt_places.bend as P
import ./lanes_halt_trees.bend as T

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Blks() -> Data:
  List<&2, A.Blk>

# the words of the checkpoint that ends at b
def Ground(+y: Rt.Layout, +b: Nat) -> Spots():
  [Gc.Spot{Rt.Layout.old(y), Nat.sub(b, Rt.Layout.old(y))}]

# The statement
# -------------

# they stay, but for the last stop when it has its memory. x: whether it is the last one: 1
def Left(+x: U32, +gd: Spots(), +m: Words(), e: Cd.Out) -> Data:
  match e:
    case Cd.Out.goes{+m1, _, _, _, _, _, _}:
      Gc.Alt({x == 1 : U32}, Sh.Stays(gd, m, m1))
    case Cd.Out.full{+m1, _, _, _}:
      Sh.Stays(gd, m, m1)

# as T.Got.goes, with the checkpoint
def Leaves(e: T.Got, +x: U32, +on: Bool, +gd: Spots(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +ws: Words(), +a: Nat, +f: Nt.Fn) -> Type:
  match e:
    case T.Got{+x1, +ys, +zs, +top}:
      Sigma<&1, &1, Cd.Out, o => Sigma<&1, &1, Gc.And(Cd.Out.is(y, R.Places{start, lim, z}, Hd.None(), shown, us, Hd.After(us, z), Sd.Aim(y, a, z, top, gd, on), P.First(base), x1, m, g, ws, ys, zs, a, ds, o), Left(x, gd, m, o)), u =>
        (@+p: Nat -> Gc.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Gc.Tree.count(ys), ws, a, f, m, r, g, us, fs), Cd.Out.res(o, Hd.After(us, z), p, f, fs)))>>

def Grounded(+x: U32, +on: Bool, +gd: Spots(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn) -> Type:
  Sigma<&1, &1, T.Got, e => Sigma<&1, &1, T.Got.is(e, ds, c, xs, start, z, r, m, news, olds, shown, ws), u => Leaves(e, x, on, gd, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f)>>

# The proof
# ---------

# a stop that is not the last one: the words are before the old space
def left.on(+x: U32, +gd: Spots(), +ks: Spots(), +y: Rt.Layout, +q: R.Places, +us: Words(), +vs: Words(), +f: Bool, +w: Nat, +x1: Nat, +m: Words(), +g: Hp.Eng, +ws: Words(), +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, +ds: Blks(), e: Cd.Out,
  h: Cd.Out.is(y, q, Hd.None(), ks, us, vs, Lm.Aim{f, gd, True{}}, w, x1, m, g, ws, xs, zs, a, ds, e)) -> Left(x, gd, m, e):
  match e h:
    case Cd.Out.goes{+m1, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, b}, _}}}}}, sm}:
      Inr{(sm, b)}
    case Cd.Out.full{_, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}, Tuple{_, sm}}:
      (sm, b)

# in the last one the old space is so long that nothing is refused after the cells have moved
def near.no(-G: Type, +y: Rt.Layout, +top: Nat, +far: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), top), e: {Mr.Near(y, 0n, top, Rt.Layout.old(y)) == True{} : Bool}) -> G:
  K.ff(G, L.le.cycle(top, Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), e, far))

def left.last(+x: U32, +is1: {x == 1 : U32}, +gd: Spots(), +ks: Spots(), +y: Rt.Layout, +q: R.Places, +us: Words(), +vs: Words(), +top: Nat, +far: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), top), +w: Nat, +x1: Nat, +m: Words(), +g: Hp.Eng, +ws: Words(), +xs: Gc.Tree, +zs: Gc.Tree, +ds: Blks(), e: Cd.Out,
  h: Cd.Out.is(y, q, Hd.None(), ks, us, vs, Sd.Aim(y, 0n, Rt.Layout.old(y), top, gd, False{}), w, x1, m, g, ws, xs, zs, 0n, ds, e)) -> Left(x, gd, m, e):
  match e h:
    case Cd.Out.goes{_, _, _, _, _, _, _} _:
      Inl{is1}
    case Cd.Out.full{+m1, _, _, _} Tuple{_, Tuple{Inl{Tuple{_, no}}, _}}:
      near.no(Sh.Stays(gd, m, m1), y, top, far, no)
    case Cd.Out.full{_, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, b}}}}, Tuple{Inr{Tuple{_, sm}}, _}}:
      (sm, b)

def leaves.on(e: T.Got, +x: U32, +gd: Spots(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +ws: Words(), +a: Nat, +f: Nt.Fn,
  h: T.Got.goes(gd, True{}, e, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f)) -> Leaves(e, x, True{}, gd, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f):
  match e h:
    case T.Got{+x1, +ys, +zs, +top} Tuple{+o, Tuple{+ok, runs}}:
      (o, ((ok, left.on(x, gd, shown, y, R.Places{start, lim, z}, us, Hd.After(us, z), Mr.Near(y, a, top, z), P.First(base), x1, m, g, ws, ys, zs, a, ds, o, ok)), runs))

def leaves.last(e: T.Got, +x: U32, +is1: {x == 1 : U32}, +gd: Spots(), +y: Rt.Layout, +b: Nat, +far: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +bs: Gc.Le(b, start), +lim: Nat, +base: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +f: Nt.Fn,
  i: T.Got.is(e, ds, c, xs, start, Rt.Layout.old(y), r, m, news, olds, shown, ws), h: T.Got.goes(gd, False{}, e, y, fs, shown, start, lim, base, Rt.Layout.old(y), r, us, m, g, ds, ws, 0n, f)) -> Leaves(e, x, False{}, gd, y, fs, shown, start, lim, base, Rt.Layout.old(y), r, us, m, g, ds, ws, 0n, f):
  match e i h:
    case T.Got{+x1, +ys, +zs, +top} Tuple{Tuple{_, Tuple{_, Tuple{+st, _}}}, _} Tuple{+o, Tuple{+ok, runs}}:
      +z = Rt.Layout.old(y)
      (o, ((ok, left.last(x, is1, gd, shown, y, R.Places{start, lim, z}, us, Hd.After(us, z), top, K.le.trans(Nat.add(Rt.Layout.spare(y), z), b, top, far, K.le.trans(b, start, top, bs, st)), P.First(base), x1, m, g, ws, ys, zs, ds, o, ok)), runs))

def grounded.on(+x: U32, +gd: Spots(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +z: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +a: Nat, +f: Nt.Fn,
  h: T.Collected(gd, True{}, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f)) -> Grounded(x, True{}, gd, y, fs, shown, news, olds, start, lim, base, z, r, us, m, g, ds, c, ws, xs, a, f):
  match h:
    case Tuple{+e, Tuple{i, t}}:
      (e, (i, leaves.on(e, x, gd, y, fs, shown, start, lim, base, z, r, us, m, g, ds, ws, a, f, t)))

def grounded.last(+x: U32, +is1: {x == 1 : U32}, +gd: Spots(), +y: Rt.Layout, +b: Nat, +far: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +fs: List<&2, Nt.Fun>, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +bs: Gc.Le(b, start), +lim: Nat, +base: Nat, +r: Gc.Regs, +us: Words(), +m: Words(), +g: Hp.Eng, +ds: Blks(), +c: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +f: Nt.Fn,
  h: T.Collected(gd, False{}, y, fs, shown, news, olds, start, lim, base, Rt.Layout.old(y), r, us, m, g, ds, c, ws, xs, 0n, f)) -> Grounded(x, False{}, gd, y, fs, shown, news, olds, start, lim, base, Rt.Layout.old(y), r, us, m, g, ds, c, ws, xs, 0n, f):
  match h:
    case Tuple{+e, Tuple{+i, t}}:
      (e, (i, leaves.last(e, x, is1, gd, y, b, far, fs, shown, news, olds, start, bs, lim, base, r, us, m, g, ds, c, ws, xs, f, i, t)))

# From the state
# --------------

# on: the stop is not the last one
def Stop.leaves(e: T.Stop, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +m: Words(), +c: Ss.Call, +ws: Words(), +f: Nt.Fn) -> Type:
  match e:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x}:
      Sigma<&1, &1, Bool, on => Grounded(x, on, Ground(y, b), y, fs, shown, news, olds, start, lim, base, z, r, P.Us(start, lim, base, o, z, gaps), m, T.Eng(p, oks), ds, c, ws, xs, 0n, f)>

def spare.one(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(1n, Rt.Layout.spare(y)):
  (_, (sp, _)) = fine
  K.le.trans(1n, Fl.Split.room(), Rt.Layout.spare(y), {==}, sp)

def less.one(+s: Nat, +a: Nat, +b: Nat, +one: Gc.Le(1n, s), +far: Gc.Le(Nat.add(s, a), b)) -> Gc.Le(1n, Nat.sub(b, a)):
  +ab = K.le.trans(a, Nat.add(s, a), b, L.le.up(s, a), far)
  L.le.less(a, 1n, Nat.sub(b, a), (%Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, ab)) : Gc.Le(Nat.add(a, 1n), _);
    L.lin([s, a, b], L.P{L.V{1n}, L.C{1n}}, L.V{2n}, [L.F{L.C{1n}, L.V{0n}}, L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (one, (far, Unit{})), {==})))

def ground.cells(k: Nat, +a: Nat, h: Gc.Le(1n, k)) -> Sh.Cells([Gc.Spot{a, k}]):
  match k h:
    case 0n e:
      K.ff(Sh.Cells([Gc.Spot{a, 0n}]), e)
    case 1n+_ _:
      Unit{}

def ground.end(+a: Nat, +b: Nat, +ab: Gc.Le(a, b)) -> Gc.Le(Nat.add(Nat.sub(b, a), a), b):
  %K.add.comm(a, Nat.sub(b, a)) : Gc.Le(_, b)
  %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, ab)) : Gc.Le(_, b)
  K.le.refl(b)

def stop.way(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +m: Words(), +c: Ss.Call, +ws: Words(), +f: Nt.Fn, +shown: Spots(), +news: Spots(), +olds: Spots(), +start: Nat, +lim: Nat, +base: Nat, +o: Nat, +z: Nat, +gaps: Nat, +r: Gc.Regs, +p: Nat, +ds: Blks(), +xs: List<&2, S.Noted>, +b: Nat, +x: U32,
  +far: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), +bs: Gc.Le(b, start), +low: Gc.Le(base, Rt.Layout.old(y)), +cg: Sh.Cells(Ground(y, b)), +gb: Gc.Le(Nat.add(Nat.sub(b, Rt.Layout.old(y)), Rt.Layout.old(y)), b), +wi: Ap.Within(Ground(y, b), base, start),
  way: Gc.Alt(Gc.And({U32.is_eq(x, 1) == False{} : Bool}, {o == b : Nat}), Gc.And({x == 1 : U32}, Gc.And({shown == Nil{} : Spots()}, Gc.And({o == Rt.Layout.start(y) : Nat}, {z == Rt.Layout.old(y) : Nat})))),
  goes: T.Stop.goes(T.Stop{shown, news, olds, start, lim, base, o, z, gaps, r, p, ds, xs, b, x}, y, fs, oks, m, c, ws, 0n, f)) -> Stop.leaves(T.Stop{shown, news, olds, start, lim, base, o, z, gaps, r, p, ds, xs, b, x}, y, fs, oks, m, c, ws, f):
  match way:
    case Inl{Tuple{_, +eo}}:
      (True{}, grounded.on(x, Ground(y, b), y, fs, shown, news, olds, start, lim, base, z, r, P.Us(start, lim, base, o, z, gaps), m, T.Eng(p, oks), ds, c, ws, xs, 0n, f,
        goes(Ground(y, b), True{}, cg, wi, ((low, (%Equal.sym(Nat, o, b, eo) : Gc.Le(Nat.add(Nat.sub(b, Rt.Layout.old(y)), Rt.Layout.old(y)), _); gb)), Unit{}))))
    case Inr{Tuple{+is1, Tuple{_, Tuple{_, +ez}}}}:
      (False{}, (%Equal.sym(Nat, z, Rt.Layout.old(y), ez) : Grounded(x, False{}, Ground(y, b), y, fs, shown, news, olds, start, lim, base, _, r, P.Us(start, lim, base, o, _, gaps), m, T.Eng(p, oks), ds, c, ws, xs, 0n, f);
        grounded.last(x, is1, Ground(y, b), y, b, far, fs, shown, news, olds, start, bs, lim, base, r, P.Us(start, lim, base, o, Rt.Layout.old(y), gaps), m, T.Eng(p, oks), ds, c, ws, xs, f,
          (%ez : T.Collected(Ground(y, b), False{}, y, fs, shown, news, olds, start, lim, base, _, r, P.Us(start, lim, base, o, _, gaps), m, T.Eng(p, oks), ds, c, ws, xs, 0n, f); goes(Ground(y, b), False{}, cg, wi, Unit{})))))

# LEMMA: what a stop leaves of the checkpoint of the call d. It is all there after each stop but the last one of a turn, and also after that one when it finds no memory
def ground(e: T.Stop, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +n: Lr.Nums, +two: Nat, +d: Ss.Call, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +m: Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: Words(), +f: Nt.Fn, has: T.Stop.is(e, y, n, two, Some{d}, m, v),
  goes: T.Stop.goes(e, y, fs, oks, m, c, ws, 0n, f)) -> Stop.leaves(e, y, fs, oks, m, c, ws, f):
  match e has goes:
    case T.Stop{+shown, +news, +olds, +start, +lim, +base, +o, +z, +gaps, +r, +p, +ds, +xs, +b, +x} Tuple{_, Tuple{_, Tuple{+low, Tuple{_, Tuple{way, Tuple{+bs, +fa}}}}}} go:
      +old = Rt.Layout.old(y)
      +ab = K.le.trans(old, Nat.add(Rt.Layout.spare(y), old), b, L.le.up(Rt.Layout.spare(y), old), fa)
      stop.way(y, fs, oks, m, c, ws, f, shown, news, olds, start, lim, base, o, z, gaps, r, p, ds, xs, b, x, fa, bs, K.le.trans(base, Rt.Layout.start(y), old, low, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))),
        ground.cells(Nat.sub(b, old), old, less.one(Rt.Layout.spare(y), old, b, spare.one(y, fine), fa)), ground.end(old, b, ab),
        ((K.le.trans(base, Rt.Layout.start(y), old, low, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))), K.le.trans(Nat.add(Nat.sub(b, old), old), b, start, ground.end(old, b, ab), bs)), Unit{}), way, go)

# From the state as it is written down
# ------------------------------------

def Leaves.at(+y: Rt.Layout, +n: Lr.Nums, +two: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +d: Ss.Call, +m: Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: Words(), +f: Nt.Fn) -> Type:
  Sigma<&1, &1, T.Stop, e => Sigma<&1, &1, Gc.And(T.Stop.is(e, y, n, two, Some{d}, m, v), T.Stop.kept(e, y, two, Some{d}, m, v, c, ws)), u => Stop.leaves(e, y, fs, oks, m, c, ws, f)>>

def leaves.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +n: Lr.Nums, +two: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +d: Ss.Call, +m: Words(), +v: Mm.Buffers, +c: Ss.Call, +ws: Words(), +f: Nt.Fn, h: T.Stopped(y, n, two, fs, oks, Some{d}, m, v, c, ws, 0n, f)) -> Leaves.at(y, n, two, fs, oks, d, m, v, c, ws, f):
  match h:
    case Tuple{+e, Tuple{Tuple{+has, +more}, goes}}:
      (e, ((has, more), ground(e, y, fine, n, two, d, fs, oks, m, v, c, ws, f, has, goes)))

def prog.fine(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +k: Nat, h: T.Program(y, fs, k, 0n)) -> Gc.Layout.fine(y):
  (e, _) = h
  e

# LEMMA: in the state of a stop at the call c, with the checkpoint of the call d, the collection ends as Finished says, and it leaves of the checkpoint what Left says
def leaves(+pl: Spots(), +bs: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +d: Ss.Call, +ws: Words(), +m: Words(), +v: Mm.Buffers, +links: Nat, +fs: List<&2, Nt.Fun>, +oks: List<&2, Bool>, +f: Nt.Fn,
  +size: Cc.Size(v, links), +prog: T.Program(y, fs, Gc.Tree.count(Ss.Call.trees(c)), 0n), h: N.Halted.memory(N.Prog{bs, n, y, top, two, ms}, q, c, Some{d}, ws, m, v, pl)) -> Leaves.at(y, n, two, fs, oks, d, m, v, c, ws, f):
  leaves.of(y, prog.fine(y, fs, Gc.Tree.count(Ss.Call.trees(c)), prog), n, two, fs, oks, d, m, v, c, ws, f, T.stopped(pl, bs, n, y, top, two, ms, q, c, Some{d}, ws, m, v, links, fs, oks, 0n, f, size, prog, h))
