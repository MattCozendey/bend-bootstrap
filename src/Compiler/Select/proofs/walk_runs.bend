# selection: the runs of the functions of arrays
# ==============================================
#
# What Rt.array.get, Rt.array.set and Rt.array.new give, for the heap that Flow's values have.

import Base
import ../../shared/wasm/kit.bend as K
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
import ../../Runtime/proofs/arr_get.bend as Ag
import ../../Runtime/proofs/arr_made.bend as Am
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

# Steps
# -----

def big.of(+m: Nat) -> Gc.Le(1n+Nat.add(m, Nat.add(m, 8n)), Nat.add(64n, Nat.double(m))):
  %Equal.sym(Nat, Nat.double(m), Nat.add(m, m), Nu.double.add(m)) : Gc.Le(1n+Nat.add(m, Nat.add(m, 8n)), Nat.add(64n, _))
  L.lin([m], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}, L.P{L.C{64n}, L.P{L.V{0n}, L.V{0n}}}, Nil{}, Unit{}, {==})

def big(+x: Ss.Fix) -> Gc.Le(1n+Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)):
  big.of(Nat.mul(Ss.Fix.max(x), Nt.Page.words()))

def big.less(+x: Ss.Fix) -> Gc.Le(Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)):
  L.lin([Ac.Steps(Ss.Fix.max(x)), Nd.Enough(x)], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (big(x), Unit{}), {==})

def small(+x: Ss.Fix) -> Gc.Le(1n+Am.Most(Ss.Fix.max(x)), Nd.Enough(x)):
  L.lin([Am.Most(Ss.Fix.max(x)), Nd.Enough(x)], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}, L.V{1n}}], (big(x), Unit{}), {==})

def one(+x: Ss.Fix) -> Gc.Le(1n, Nd.Enough(x)):
  L.lin([Am.Most(Ss.Fix.max(x)), Nd.Enough(x)], L.C{1n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{8n}}}}, L.V{1n}}], (big(x), Unit{}), {==})

# the facts of the memory of arrays
def flat.now(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: Nd.Flats(x, h, ds)) -> A.Flat.is(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x)):
  %Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Nd.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x))
  Nd.flats.is(x, h, ds, f)

def max.now(-x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Nd.Flats(x, h, ds)) -> {Gc.State.max(Ss.Here.state(h)) == Ss.Fix.max(x) : Nat}:
  (_, (e, _)) = f
  e

def steps.get(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds)) -> Gc.Le(1n+A.Flat.end(Nt.State.flat(Ss.Here.state(h))), Nd.Enough(x)):
  L.lin([A.Flat.end(Nt.State.flat(Ss.Here.state(h))), Am.Most(Ss.Fix.max(x)), Nd.Enough(x)], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}],
    (Am.end.most(Nt.State.flat(Ss.Here.state(h)), ds, Ss.Fix.max(x), flat.now(x, h, ds, f)), (small(x), Unit{})), {==})

def later.alt(-n: Nat, -k: Nat, -r: Nt.Res, -e: Nt.Res, l: Gt.Later(n, k, r, e)) -> Gc.Alt(Ss.Ends.more(k, n, r), {r == e : Nt.Res}):
  match l:
    case Inl{e1}:
      Inr{e1}
    case Inr{m}:
      Inl{m}

# Get
# ---

# the run r of n steps gives the element j of es
def Gets(+x: Ss.Fix, +h: Ss.Here, +es: List<&2, A.El>, +j: Nat, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), {r == Nt.Res.ret{A.El.wd(A.Els.get(es, j)), Ss.Here.state(h)} : Nt.Res})

def gets.of(+x: Ss.Fix, +h: Ss.Here, +es: List<&2, A.El>, +j: Nat, +n: Nat, +ws: List<&2, Nt.Wd>, g: Ag.Got(es, j, Ss.Here.state(h), Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.get(), ws, h))) -> Gets(x, h, es, j, n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)):
  match g:
    case Tuple{+v, Tuple{+q, Tuple{+ev, e}}}:
      %Equal.sym(Maybe<&2, A.El>, A.Els.get(es, j), Some{A.El{v, q}}, ev) : Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h)), {Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h) == Nt.Res.ret{A.El.wd(_), Ss.Here.state(h)} : Nt.Res})
      later.alt(n, Nd.Enough(x), Ss.Helper.run(x, n, Sl.Rt.array.get(), ws, h), Nt.Res.ret{v, Ss.Here.state(h)}, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{Sl.Rt.array.get()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), v, Ss.Here.state(h), e))

def get(+x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Nat, +s: Nat, +k: Nat, +i: Nat, +es: List<&2, A.El>, +sees: A.Dir.sees(ds, a, es), +lt: Gc.Le(1n+Nat.add(i, s), A.Els.len(es)), +n: Nat) ->
  Gets(x, h, es, Nat.add(i, s), n, Ss.Helper.run(x, n, Sl.Rt.array.get(), [Nt.Wd.arr{a, s, k}, Nt.Wd.num{i}], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  gets.of(x, h, es, Nat.add(i, s), n, [Nt.Wd.arr{a, s, k}, Nt.Wd.num{i}], Ag.get.run(Nd.Enough(x), a, s, k, i, ds, es, st, fl, Ss.Fix.max(x), Ss.Fix.fs(x), Sd.get.found(x), {==}, As.flat.cap(fl, ds, Ss.Fix.max(x), Nd.flats.most(x, h, ds, f), flat.now(x, h, ds, f)), flat.now(x, h, ds, f), sees, lt, steps.get(x, h, ds, f)))

# Set and new
# -----------

# the heap k after a function of arrays, which are xs now
def Next(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(Ss.Here.live(x, k), Ss.Here.after(0n, h, k))

# a run that gives no array, or a new one that stands for z
def Tried(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => K.P2(Next(x, h, k), Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)} : Nt.Res}, Hp.Ex(Nat, a => Hp.Ex(Nat, j => K.P2({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j}, Ss.Here.state(k)} : Nt.Res}, Ss.Here.holds(k, z, Nt.Wd.arr{a, 0n, j})))))))

def tried.none(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, a: Sf.After(x, h, t, ds)) -> Tried(x, h, z, r):
  match a:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, _}}}}:
      (k, ((live, after), Inl{(%et : {r == Nt.Res.ret{Nt.Wd.none{}, _} : Nt.Res}; e)}))

def tried.some(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, e: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j}, t} : Nt.Res}, arr: A.Arr(xs, a, 0n, j, z), f: Sf.After(x, h, t, xs)) -> Tried(x, h, z, r):
  match f:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, dir}}}}:
      (k, ((live, after), Inr{(a, (j, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j}, _} : Nt.Res}; e), Nd.arr.holds(k, z, xs, a, 0n, j, dir, arr))))}))

def tried(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +z: Gc.Tree, +r: Nt.Res, t: Am.Tries(ds, Ss.Fix.max(x), Ss.Here.state(h), r, j, z)) -> Tried(x, h, z, r):
  match t:
    case Inl{Tuple{+t, Tuple{e, Tuple{mv, to}}}}:
      tried.none(x, h, t, ds, z, r, e, Sf.goes(x, fine, h, live, t, ds, ds, Nd.flats.is(x, h, ds, f), mv, to, Ad.after.refl(ds)))
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}:
      tried.some(x, h, t, xs, z, r, a, j, e, arr, Sf.goes(x, fine, h, live, t, ds, xs, Nd.flats.is(x, h, ds, f), mv, to, more))

# the same for any number of steps
def Tries(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), Tried(x, h, z, r))

def later.none(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(x, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)})) -> Tries(x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(k, (next, Inl{e}))}
    case Inr{m}:
      Inl{m}

def later.some(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(x, h, k), +a: Nat, +j: Nat, holds: Ss.Here.holds(k, z, Nt.Wd.arr{a, 0n, j}), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.arr{a, 0n, j}, Ss.Here.state(k)})) -> Tries(x, h, z, n, r):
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
      later.some(x, h, z, n, Ss.Helper.run(x, n, u, ws, h), k, next, a, j, holds, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.arr{a, 0n, j}, Ss.Here.state(k), e))

def set(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +a: Nat, +s: Nat, +k: Nat, +i: Nat, +v: Nt.Wd, +es: List<&2, A.El>, +sees: A.Dir.sees(ds, a, es), +good: Ac.Copy.good(k, i, s, es, v), +n: Nat) ->
  Tries(x, h, At.Tree.put(k, i, v, A.Els.tree(k, s, es)), n, Ss.Helper.run(x, n, Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k}, Nt.Wd.num{i}, v], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  +r = Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k}, Nt.Wd.num{i}, v], h)
  tries.later(x, h, At.Tree.put(k, i, v, A.Els.tree(k, s, es)), n, Sl.Rt.array.set(), [Nt.Wd.arr{a, s, k}, Nt.Wd.num{i}, v], tried(x, fine, h, live, ds, f, k, At.Tree.put(k, i, v, A.Els.tree(k, s, es)), r,
    As2.set.run(Nd.Enough(x), a, s, k, i, v, ds, es, Ss.Fix.max(x), st, fl, Ss.Fix.fs(x), Sd.set.found(x), Nd.flats.most(x, h, ds, f), {==}, max.now(x, h, ds, f), flat.now(x, h, ds, f), good, sees, big(x))))

def new(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +v: Nt.Wd, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +sc: {A.Wd.is_scalar(v) == True{} : Bool}, +n: Nat) ->
  Tries(x, h, At.Tree.all(j, v), n, Ss.Helper.run(x, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, v], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  +r = Ss.Helper.run(x, Nd.Enough(x), Sl.Rt.array.new(), [Nt.Wd.nat{j}, v], h)
  tries.later(x, h, At.Tree.all(j, v), n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, v], tried(x, fine, h, live, ds, f, j, At.Tree.all(j, v), r,
    Aw.new.run(Nd.Enough(x), j, v, ds, Ss.Fix.max(x), st, fl, Ss.Fix.fs(x), Sd.new.found(x), Nd.flats.most(x, h, ds, f), {==}, max.now(x, h, ds, f), flat.now(x, h, ds, f), deep, sc, big.less(x))))

# a value with a cell goes in no flat array
def ptr.none(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, e: {Ss.Helper.run(x, Nd.Enough(x), u, ws, h) == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(h)} : Nt.Res}) -> Tries(x, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  later.none(x, h, z, n, Ss.Helper.run(x, n, u, ws, h), h, (live, Sh.after.refl(h)), Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), Nt.Wd.none{}, Ss.Here.state(h), e))

def set.ptr(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +w: Nt.Wd, +i: Nat, +t: Nt.Cell, +d: Bool, +p: Nat, +n: Nat) -> Tries(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.array.set(), [w, Nt.Wd.num{i}, Nt.Wd.ptr{t, d, p}], h)):
  ptr.none(x, h, live, z, n, Sl.Rt.array.set(), [w, Nt.Wd.num{i}, Nt.Wd.ptr{t, d, p}], As2.set.ptr(Nd.Enough(x), w, i, t, d, p, Ss.Here.state(h), Ss.Fix.fs(x), Sd.set.found(x), one(x)))

def new.ptr(+x: Ss.Fix, +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +j: Nat, +t: Nt.Cell, +d: Bool, +p: Nat, +n: Nat) -> Tries(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, Nt.Wd.ptr{t, d, p}], h)):
  ptr.none(x, h, live, z, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, Nt.Wd.ptr{t, d, p}], Aw.new.ptr(Nd.Enough(x), j, t, d, p, Ss.Here.state(h), Ss.Fix.fs(x), Sd.new.found(x), one(x)))
