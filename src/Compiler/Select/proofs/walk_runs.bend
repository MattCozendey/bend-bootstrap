# selection: the runs of the functions of arrays
# ==============================================
#
# What Rt.array.get, Rt.array.set and Rt.array.new give, for the heap that Flow's values have.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_steps.bend as Gt
import ../../Runtime/proofs/gc_num.bend as Nu
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_dir.bend as Ad
import ../../Runtime/proofs/arr_tree.bend as At
import ../../Runtime/proofs/arr_state.bend as As
import ../../Runtime/proofs/arr_els.bend as Ae
import ../../Runtime/proofs/arr_cell.bend as Ace
import ../../Runtime/proofs/arr_made.bend as Am
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_copy.bend as Ac
import ../../Runtime/proofs/arr_set.bend as As2
import ../../Runtime/proofs/arr_new.bend as Aw
import ../../Runtime/proofs/arr_node.bend as An
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh
import ./sim_flat.bend as Sf
import ./sim_funs.bend as Sd
import ./sim_node.bend as Nd
import ./sim_row.bend as Sw
import ./rel.bend as Re
import ./sim_make.bend as Sm
import ./walk_row.bend as Rw

# Steps
# -----

def big.of(+m: Nat) -> Gc.Le(1n+Nat.add(m, Nat.add(m, 8n)), Nat.add(64n, Nat.double(Nat.double(m)))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(1n+Nat.add(m, Nat.add(m, 8n)), Nat.add(64n, Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Nu.double.add(Nat.add(m, m))) : Gc.Le(1n+Nat.add(m, Nat.add(m, 8n)), Nat.add(64n, _))
  L.lin([m], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}, L.P{L.C{64n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, Nil{}, Unit{}, {==})

def big(+x: Ss.Fix) -> Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)):
  big.of(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))

def big.less(+x: Ss.Fix) -> Gc.Le(Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)):
  L.lin([Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (big(x), Unit{}), {==})

def small(+x: Ss.Fix) -> Gc.Le(1n+Am.Most(Ss.Fix.max(x)), Nd.Enough(x)):
  L.lin([Am.Most(Ss.Fix.max(x)), Nd.Enough(x)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}, L.V{1n}}], (big(x), Unit{}), {==})

# the facts of the memory of arrays
def flat.now(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: Nd.Flats(x, h, ds)) -> A.Flat.is(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x)):
  %Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Nd.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x))
  Nd.flats.is(x, h, ds, f)

def max.now(-x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Nd.Flats(x, h, ds)) -> {Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}:
  (_, (e, _)) = f
  e

def ten.of(+m: Nat) -> Gc.Le(10n+m, Nat.add(64n, Nat.double(Nat.double(m)))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(10n+m, Nat.add(64n, Nat.double(_)))
  %Equal.sym(Nat, Nat.double(Nat.add(m, m)), Nat.add(Nat.add(m, m), Nat.add(m, m)), Nu.double.add(Nat.add(m, m))) : Gc.Le(10n+m, Nat.add(64n, _))
  L.lin([m], L.P{L.C{10n}, L.V{0n}}, L.P{L.C{64n}, L.P{L.P{L.V{0n}, L.V{0n}}, L.P{L.V{0n}, L.V{0n}}}}, Nil{}, Unit{}, {==})

def steps.get(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Gc.Le(10n+A.Flat.end(Nt.State.flat(Ss.Here.state(h))), Nd.Enough(x)):
  L.lin([A.Flat.end(Nt.State.flat(Ss.Here.state(h))), Am.Most(Ss.Fix.max(x)), Nd.Enough(x)], L.P{L.C{10n}, L.V{0n}}, L.V{2n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{10n}, L.V{1n}}, L.V{2n}}],
    (Am.end.most(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x), flat.now(x, h, ds, f)), (ten.of(Nat.mul(Ss.Fix.max(x), Nt.Page.words())), Unit{})), {==})

# Get
# ---

# the run r of n steps gives the element j of es, whose shape is t
def Gets(+x: Ss.Fix, +h: Ss.Here, +t: A.Sh, +es: List<&2, A.Row()>, +j: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(t, A.Row.or(A.Els.get(es, j))), r))

def gets.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: Ss.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k), holds: Ss.Here.holds(k, z, w), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) ->
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), Ss.Gives(x, Sl.Row.most(), h, z, r)):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def gets.run(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, Sl.Row.most(), h, z, Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.get(), ws, h))) ->
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)), Ss.Gives(x, Sl.Row.most(), h, z, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h))):
  (+w, (+k, (e, (live, (after, holds))))) = g
  gets.later(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h), w, k, live, after, holds, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{Sl.Rt.array.get()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def gets.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +t: A.Sh, +es: List<&2, A.Row()>, +j: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, +sh: Gc.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), es)), g: Ace.Got(t, es, j, Ss.Here.state(h), Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.get(), ws, h))) -> Gets(x, h, t, es, j, n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)):
  (ft, fe) = sh
  (+v, (+ev, reads)) = g
  %Equal.sym(Maybe<&2, A.Row()>, A.Els.get(es, j), Some{v}, ev) : Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)), Ss.Gives(x, Sl.Row.most(), h, A.Row.tree(t, A.Row.or(_)), Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)))
  gets.run(x, h, A.Row.tree(t, v), n, ws, Sw.reads(x, fine, h, live, room, t, v, ft, Ae.fine.get(A.Sh.r(t), es, j, v, fe, ev), Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.get(), ws, h), reads))

def get(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Nat, +s: Nat, +k: Nat, +u: Bool, +i: Nat, +t: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, a, t, es), +sh: Gc.And(A.Sh.fine(t), A.Els.fine(A.Sh.r(t), es)), +lt: Gc.Le(1n+Nat.add(i, s), A.Els.len(es)), +n: Nat) ->
  Gets(x, h, t, es, Nat.add(i, s), n, Ss.Helper.run(x, n, Sl.Rt.array.get(), [Nt.Wd.arr{a, s, k, u}, Nt.Wd.num{i}], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  gets.of(x, fine, h, live, room, t, es, Nat.add(i, s), n, [Nt.Wd.arr{a, s, k, u}, Nt.Wd.num{i}], sh, Ace.get.run(Nd.Enough(x), a, s, k, u, i, ds, t, es, Ss.Fix.max(x), st, Ss.Fix.fs(x), Sd.get.found(x), As.flat.cap(fl, ds, Ss.Fix.max(x), Nd.flats.most(x, h, ds, f), flat.now(x, h, ds, f)), flat.now(x, h, ds, f), sees, lt, Sw.roomy(x, fine, h, live, room), steps.get(x, h, ds, f)))

# Set and new
# -----------

# the heap k after a function of arrays, which are xs now
def Next(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(Ss.Here.live(x, k), Ss.Here.after(0n, h, k))

# a run that gives no array, or a new one that stands for z
def Tried(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => K.P2(Next(x, h, k), Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)} : Nt.Res}, Hp.Ex(Nat, a => Hp.Ex(Nat, j => K.P2({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, Ss.Here.state(k)} : Nt.Res}, Ss.Here.holds(k, z, Nt.Wd.arr{a, 0n, j, True{}})))))))

def tried.none(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, a: Sf.After(x, h, t, ds)) -> Tried(x, h, z, r):
  match a:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, _}}}}:
      (k, ((live, after), Inl{(%et : {r == Nt.Res.ret{Nt.Wd.none{}, _} : Nt.Res}; e)}))

def tried.some(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, e: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, arr: A.Arr(xs, a, 0n, j, z), f: Sf.After(x, h, t, xs)) -> Tried(x, h, z, r):
  match f:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, dir}}}}:
      (k, ((live, after), Inr{(a, (j, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; e), Nd.arr.holds(k, z, xs, a, 0n, j, True{}, dir, arr))))}))

def tried(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +z: Gc.Tree, +r: Nt.Res, t: Am.Tries(ds, Ss.Fix.max(x), Ss.Here.state(h), r, j, z)) -> Tried(x, h, z, r):
  match t:
    case Inl{Tuple{+t, Tuple{e, Tuple{mv, to}}}}:
      tried.none(x, h, t, ds, z, r, e, Sf.goes(x, fine, h, live, t, ds, ds, Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), mv, to, Ad.after.refl(ds)))
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}:
      tried.some(x, h, t, xs, z, r, a, j, e, arr, Sf.goes(x, fine, h, live, t, ds, xs, Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), mv, to, more))

# the same for any number of steps
def Tries(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), Tried(x, h, z, r))

def later.none(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(x, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)})) -> Tries(x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(k, (next, Inl{e}))}
    case Inr{m}:
      Inl{m}

def later.some(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(x, h, k), +a: Nat, +j: Nat, holds: Ss.Here.holds(k, z, Nt.Wd.arr{a, 0n, j, True{}}), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, Ss.Here.state(k)})) -> Tries(x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(k, (next, Inr{(a, (j, (e, holds)))}))}
    case Inr{m}:
      Inl{m}

def tries.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Tried(x, h, z, Ss.Helper.run(x, Nd.Enough(x), u, ws, h))) -> Tries(x, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  match g:
    case Tuple{+k, Tuple{+next, Inl{e}}}:
      later.none(x, h, z, n, Ss.Helper.run(x, n, u, ws, h), k, next, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Ss.Here.state(k), e))
    case Tuple{+k, Tuple{+next, Inr{Tuple{+a, Tuple{+j, Tuple{e, +holds}}}}}}:
      later.some(x, h, z, n, Ss.Helper.run(x, n, u, ws, h), k, next, a, j, holds, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.arr{a, 0n, j, True{}}, Ss.Here.state(k), e))

# the tree of the row that Rt.array.shape finds in w is that of the value v
def made.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +v: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +j: Nat, +m: Aw.Act, +r: Nt.Res, g: Aw.Made(w, ds, Ss.Fix.max(x), Ss.Here.state(h), r, j, m)) -> Tried(x, h, Aw.Act.tree(m, j, Re.Tree.of(v)), r):
  match g:
    case Inl{e}:
      (h, ((live, Sh.after.refl(h)), Inl{e}))
    case Inr{Tuple{+t, Tuple{+u, Tuple{Tuple{el, row}, tr}}}}:
      %Equal.sym(Gc.Tree, Re.Tree.of(v), A.Row.tree(t, u), Rw.tree.row(x, fine, h, live, Re.Tree.of(v), Sm.tree.whole(v), w, holds, t, u, row, el)) : Tried(x, h, Aw.Act.tree(m, j, _), r)
      tried(x, fine, h, live, ds, f, j, Aw.Act.tree(m, j, A.Row.tree(t, u)), r, tr)

def set(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Nat, +s: Nat, +k: Nat, +u: Bool, +i: Nat, +v: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +known: Ash.Known(Ss.Here.state(h), w), +t: A.Sh, +es: List<&2, A.Row()>, +sees: A.Dir.sees(ds, a, t, es), +good: As2.Set.good(t, k, i, s, es), +n: Nat) ->
  Tries(x, h, At.Tree.put(k, i, Re.Tree.of(v), A.Els.tree(t, k, s, es)), n, Ss.Helper.run(x, n, Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k, u}, Nt.Wd.num{i}, w], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  +r = Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k, u}, Nt.Wd.num{i}, w], h)
  tries.later(x, h, At.Tree.put(k, i, Re.Tree.of(v), A.Els.tree(t, k, s, es)), n, Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k, u}, Nt.Wd.num{i}, w], made.of(x, fine, h, live, ds, f, v, w, holds, k, Aw.Act.put{i, A.Els.tree(t, k, s, es)}, r,
    As2.set.run(Nd.Enough(x), a, s, k, u, i, w, ds, t, es, Ss.Fix.max(x), st, fl, Ss.Fix.fs(x), Sd.set.found(x), Nd.flats.most(x, h, ds, f), {==}, max.now(x, h, ds, f), flat.now(x, h, ds, f), good, sees, known, big(x))))

def new(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +v: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +known: Ash.Known(Ss.Here.state(h), w), +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +n: Nat) ->
  Tries(x, h, At.Tree.all(j, Re.Tree.of(v)), n, Ss.Helper.run(x, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  +r = Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)
  tries.later(x, h, At.Tree.all(j, Re.Tree.of(v)), n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], made.of(x, fine, h, live, ds, f, v, w, holds, j, Aw.Act.all{}, r,
    Aw.new.run(Nd.Enough(x), j, w, ds, Ss.Fix.max(x), st, fl, Ss.Fix.fs(x), Sd.new.found(x), Nd.flats.most(x, h, ds, f), {==}, max.now(x, h, ds, f), flat.now(x, h, ds, f), deep, known, big.less(x))))
