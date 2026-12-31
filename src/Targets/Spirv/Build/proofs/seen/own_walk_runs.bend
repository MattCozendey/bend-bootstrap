# walk_runs.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_new.bend as Aw0
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as Me0
import ./own_walk_row.bend as RwQ0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_make.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def made.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +v: Fl.Val, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +j: Nat, +m: Aw.Act, +r: Nt.Res, g: Aw0.Made(own9, w, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, j, m)) -> Me0.Tried(own9, x, h, Aw.Act.tree(m, j, Re.Tree.of(v)), r):
  match g:
    case Inl{e}:
      (h, ((live, ShQ.after.refl(own9, h)), Inl{e}))
    case Inr{Tuple{+t, Tuple{+u, Tuple{Tuple{el, row}, tr}}}}:
      %Equal.sym(Gc.Tree, Re.Tree.of(v), A.Row.tree(t, u), RwQ0.tree.row(own9, x, fine, h, live, Re.Tree.of(v), Sm.tree.whole(v), w, holds, t, u, row, el)) : Me0.Tried(own9, x, h, Aw.Act.tree(m, j, _), r)
      Me0.tried(own9, x, fine, h, live, ds, f, j, Aw.Act.tree(m, j, A.Row.tree(t, u)), r, tr)
