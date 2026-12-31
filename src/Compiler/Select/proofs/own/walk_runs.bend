# walk_runs.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_node.bend as NdQ
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Native/impl.bend as Nt
import ../sim_flat.bend as Sf
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./sim_flat.bend as SfQ
import ../../../Runtime/proofs/arr_dir.bend as Ad
import ../../../Runtime/proofs/arr_made.bend as Am
import ../sim_node.bend as Nd
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ./sim_heap.bend as ShQ
import ./walk_row.bend as RwQ
import ../../../Runtime/proofs/arr_new.bend as Aw
import ../../../Flow/impl.bend as Fl
import ../rel.bend as Re
import ../sim_make.bend as Sm

def flat.now(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: NdQ.Flats(own9, x, h, ds)) -> A.Flat.is(Nt.State.flat(SsQ.Here.state(own9, h)), ds, Ss.Fix.max(x)):
  %Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), NdQ.flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x))
  NdQ.flats.is(own9, x, h, ds, f)

def max.now(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: NdQ.Flats(own9, x, h, ds)) -> {Gc.State.max(SsQ.Here.state(own9, h)) == Ss.Fix.max(x) : Nat}:
  (_, (e, _)) = f
  e

def Next(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(SsQ.Here.live(own9, x, k), SsQ.Here.after(own9, 0n, h, k))

def Tried(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => K.P2(Next(own9, x, h, k), Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)} : Nt.Res}, Hp.Ex(Nat, a => Hp.Ex(Nat, j => K.P2({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, SsQ.Here.state(own9, k)} : Nt.Res}, SsQ.Here.holds(own9, k, z, Nt.Wd.arr{a, 0n, j, True{}})))))))

def tried.none(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, a: SfQ.After(own9, x, h, t, ds)) -> Tried(own9, x, h, z, r):
  match a:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, _}}}}:
      (k, ((live, after), Inl{(%et : {r == Nt.Res.ret{Nt.Wd.none{}, _} : Nt.Res}; e)}))

def tried.some(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, e: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, arr: A.Arr(xs, a, 0n, j, z), f: SfQ.After(own9, x, h, t, xs)) -> Tried(own9, x, h, z, r):
  match f:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, dir}}}}:
      (k, ((live, after), Inr{(a, (j, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; e), NdQ.arr.holds(own9, k, z, xs, a, 0n, j, True{}, dir, arr))))}))

def tried(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +j: Nat, +z: Gc.Tree, +r: Nt.Res, t: Am.Tries(ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, j, z)) -> Tried(own9, x, h, z, r):
  match t:
    case Inl{Tuple{+t, Tuple{e, Tuple{mv, to}}}}:
      tried.none(own9, x, h, t, ds, z, r, e, SfQ.goes(own9, x, fine, h, live, t, ds, ds, NdQ.flats.is(own9, x, h, ds, f), NdQ.flats.most(own9, x, h, ds, f), mv, to, Ad.after.refl(ds)))
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}:
      tried.some(own9, x, h, t, xs, z, r, a, j, e, arr, SfQ.goes(own9, x, fine, h, live, t, ds, xs, NdQ.flats.is(own9, x, h, ds, f), NdQ.flats.most(own9, x, h, ds, f), mv, to, more))

def Tries(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Nd.Enough(x), n, r), Tried(own9, x, h, z, r))

def later.none(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(own9, x, h, k), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)})) -> Tries(own9, x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(k, (next, Inl{e}))}
    case Inr{m}:
      Inl{m}

def later.some(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +k: Ss.Here, next: Next(own9, x, h, k), +a: Nat, +j: Nat, holds: SsQ.Here.holds(own9, k, z, Nt.Wd.arr{a, 0n, j, True{}}), l: Gt.Later(n, Nd.Enough(x), r, Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, SsQ.Here.state(own9, k)})) -> Tries(own9, x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(k, (next, Inr{(a, (j, (e, holds)))}))}
    case Inr{m}:
      Inl{m}

def made.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +v: Fl.Val, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +j: Nat, +m: Aw.Act, +r: Nt.Res, g: Aw.Made(w, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, j, m)) -> Tried(own9, x, h, Aw.Act.tree(m, j, Re.Tree.of(v)), r):
  match g:
    case Inl{e}:
      (h, ((live, ShQ.after.refl(own9, h)), Inl{e}))
    case Inr{Tuple{+t, Tuple{+u, Tuple{Tuple{el, row}, tr}}}}:
      %Equal.sym(Gc.Tree, Re.Tree.of(v), A.Row.tree(t, u), RwQ.tree.row(own9, x, fine, h, live, Re.Tree.of(v), Sm.tree.whole(v), w, holds, t, u, row, el)) : Tried(own9, x, h, Aw.Act.tree(m, j, _), r)
      tried(own9, x, fine, h, live, ds, f, j, Aw.Act.tree(m, j, A.Row.tree(t, u)), r, tr)
