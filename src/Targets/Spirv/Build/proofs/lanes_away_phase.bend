# The way home leaves the phase of the last entry
# ===============================================
#
# Why Backs of ./lanes_stay_ways.bend does not say Stays(Phase.code): handover/away/phase_false.txt. Before the first lane goes home it does not call Top, so the variable Phase is the one from before the pass, and Ent and Fc too.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/park_look_text.bend as Lk
import ../../Machine/proofs/work_away_end.bend as Ae
import ../../Shader/proofs/meaning.bend as Me

def Xs() -> Data:
  List<&2, U32>

def Three(+k: U32, +f: U32, +p: U32) -> L.Sets():
  [L.Known{G.Ent(), k}, L.Known{G.Fc(), f}, L.Known{G.Phase(), p}]

def sets(go: Bool, +t: U32, +links: Nat, +rec: Nat, +k: U32, +f: U32, +p: U32, +ws: Xs(), +r: L.Room(ws), +h: L.Has.all(Three(k, f, p), ws)) -> L.Has.all(Three(k, f, p), L.Puts(V.Un(Lk.Sets(go, t), Lk.Areas(links, rec)), ws)):
  match go:
    case True{}:
      L.keep(Three(k, f, p), V.Un(Lk.Sets(True{}, t), Lk.Areas(links, rec)), [Ma.Run(), G.CH(), G.Stage(), G.T()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, Unit{}))))
    case False{}:
      L.keep(Three(k, f, p), V.Un(Lk.Sets(False{}, t), Lk.Areas(links, rec)), [G.T()], ws, r, {==}, {==}, h, ({==}, ({==}, ({==}, Unit{}))))

# LEMMA. At the end of the pass they are what they were at Park.look
def leaves(+v0: Xs(), +b0: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +links: Nat, +rec: Nat, +b: Bool, +x: U32, +wish: U32, +idle: U32, +solo: U32, +parked: U32, +k: U32, +f: U32, +p: U32, +r: L.Room(ws), +a: L.Has.all(Three(k, f, p), ws), h: Ae.Done(0, v0, b0, ws, cs, links, rec, 0, b, x, wish, idle, solo, parked)) ->
    Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, ds => Gc.And({T.Code(Dt.Rest(), 0, v0, b0) == Some{Me.St{ys, ds}} : Maybe<&2, Me.St>}, L.Has.all(Three(k, f, p), ys)))):
  match h:
    case Tuple{+ds, Tuple{+run, _}}:
      +go = Ae.Go(x, wish, idle)
      +t = Lk.Tired(wish, U32.add(idle, 1))
      (L.Puts(V.Un(Lk.Sets(go, t), Lk.Areas(links, rec)), ws), (ds, (run, sets(go, t, links, rec, k, f, p, ws, r, a))))
