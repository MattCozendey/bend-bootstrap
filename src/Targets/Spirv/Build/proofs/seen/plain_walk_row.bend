# walk_row.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_row.bend as Aw0
import ../../../../../Compiler/Select/proofs/walk_row.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def cells.same(+own9: Ow.Own, +s: Nt.State, us: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>, +a: Nat, +len: {Nv.Wds.length(us) == Nv.Wds.length(ws) : Nat}, h: Aw0.Cells(own9, s, us, a), k: Aw0.Cells(own9, s, ws, a)) -> {us == ws : List<&2, Nt.Wd>}:
  match us ws h k:
    case Nil{} Nil{} _ _:
      {==}
    case Con{+u, +us1} Con{+w, +ws1} Tuple{Tuple{_, e}, h1} Tuple{Tuple{_, f}, k1}:
      %Me0.some.inj(u, w, Gv9.State.at(own9, s, a), e, f) : {Con{u, us1} == Con{_, ws1} : List<&2, Nt.Wd>}
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, x => Con{u, x}, us1, ws1, cells.same(own9, s, us1, ws1, 1n+a, K.succ.inj(Nv.Wds.length(us1), Nv.Wds.length(ws1), len), h1, k1))
    case Nil{} Con{+w, +ws1} _ _:
      K.zero.succ({Nil{} == Con{w, ws1} : List<&2, Nt.Wd>}, Nv.Wds.length(ws1), len)
    case Con{+u, +us1} Nil{} _ _:
      K.zero.succ({Con{u, us1} == Nil{} : List<&2, Nt.Wd>}, Nv.Wds.length(us1), Equal.sym(Nat, 1n+Nv.Wds.length(us1), 0n, len))
