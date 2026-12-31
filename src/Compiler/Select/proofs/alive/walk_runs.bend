# walk_runs.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./sim_flat.bend as SfQ
import ../../../Runtime/proofs/arr_spec.bend as A
import ../sim_node.bend as Nd
import ../../../Runtime/proofs/arr_dir.bend as Ad
import ../../../Runtime/proofs/arr_made.bend as Am
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ./walk_row.bend as RwQ
import ../../../Runtime/proofs/arr_new.bend as Aw
import ../../../Flow/impl.bend as Fl
import ../sim_heap.bend as Sh
import ../rel.bend as Re
import ../sim_make.bend as Sm
import ./sim_heap.bend as ShQ
import ./sim_node.bend as NdQ

def Next(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here) -> Data:
  Gc.And(SsQ.Here.live(x, k), Ss.Here.after(0n, h, k))

def Tried(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => K.P2(Next(x, h, k), Gc.Alt({r == Nt.Res.ret{Nt.Wd.none{}, Ss.Here.state(k)} : Nt.Res}, Hp.Ex(Nat, a => Hp.Ex(Nat, j => K.P2({r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, Ss.Here.state(k)} : Nt.Res}, Ss.Here.holds(k, z, Nt.Wd.arr{a, 0n, j, True{}})))))))

def tried.none(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, e: {r == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}, a: SfQ.After(x, h, t, ds)) -> Tried(x, h, z, r):
  match a:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, _}}}}:
      (k, ((live, after), Inl{(%et : {r == Nt.Res.ret{Nt.Wd.none{}, _} : Nt.Res}; e)}))

def tried.some(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, e: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, arr: A.Arr(xs, a, 0n, j, z), f: SfQ.After(x, h, t, xs)) -> Tried(x, h, z, r):
  match f:
    case Tuple{+k, Tuple{et, Tuple{live, Tuple{after, dir}}}}:
      (k, ((live, after), Inr{(a, (j, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; e), Nd.arr.holds(k, z, xs, a, 0n, j, True{}, dir, arr))))}))

def tried(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +z: Gc.Tree, +r: Nt.Res, t: Am.Tries(ds, Ss.Fix.max(x), Ss.Here.state(h), r, j, z)) -> Tried(x, h, z, r):
  match t:
    case Inl{Tuple{+t, Tuple{e, Tuple{mv, to}}}}:
      tried.none(x, h, t, ds, z, r, e, SfQ.goes(x, fine, h, live, t, ds, ds, Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), mv, to, Ad.after.refl(ds)))
    case Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{e, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}:
      tried.some(x, h, t, xs, z, r, a, j, e, arr, SfQ.goes(x, fine, h, live, t, ds, xs, Nd.flats.is(x, h, ds, f), Nd.flats.most(x, h, ds, f), mv, to, more))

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

def made.of(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +v: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +j: Nat, +m: Aw.Act, +r: Nt.Res, g: Aw.Made(w, ds, Ss.Fix.max(x), Ss.Here.state(h), r, j, m)) -> Tried(x, h, Aw.Act.tree(m, j, Re.Tree.of(v)), r):
  match g:
    case Inl{e}:
      (h, ((live, Sh.after.refl(h)), Inl{e}))
    case Inr{Tuple{+t, Tuple{+u, Tuple{Tuple{el, row}, tr}}}}:
      %Equal.sym(Gc.Tree, Re.Tree.of(v), A.Row.tree(t, u), RwQ.tree.row(x, fine, h, live, Re.Tree.of(v), Sm.tree.whole(v), w, holds, t, u, row, el)) : Tried(x, h, Aw.Act.tree(m, j, _), r)
      tried(x, fine, h, live, ds, f, j, Aw.Act.tree(m, j, A.Row.tree(t, u)), r, tr)
