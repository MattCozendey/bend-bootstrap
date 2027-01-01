# The parked program is the task of the first lane again
# ======================================================
#
# LEMMA parked: the clause of the parked program behind the turn of the first lane, that gave its offer back. The parked program waits for the offer that the lane worked on, and the turn wrote only words of that record that such a wait can lose (`harm`).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_all.bend as Ol
import ./lanes_rest.bend as Re
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_joins_parked.bend as Jq
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_parks.bend as Qk
import ./lanes_room.bend as Ro2

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Nats() -> Data:
  List<&2, Nat>

def harm.if(q: Bool, +xs: Nats(), +ys: Nats(), +said: Nats(), +u: Mm.Buffers, +id: Nat, +i: U32, +e: {S.Nats.has(xs, id) == q : Bool}, +n: {S.Nats.has(said, id) == False{} : Bool}, +t: Qr.Two(i), f: Fw.Fewer(xs, ys), rq: N.Records.quiet(ys, said, u)) ->
  Gc.Alt({S.Nats.has(xs, id) == False{} : Bool}, Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, 3))):
  match q:
    case False{}:
      Inl{e}
    case True{}:
      Inr{Inr{Qr.half(u, id, i, Qr.two.fst(i, t), Qr.quiet.of(id, said, u, n, Fw.quiet.at(ys, said, u, id, rq, Fw.has(xs, ys, id, f, e))))}}

# LEMMA
def harm(+id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers, +xs: Nats(), +ys: Nats(), +said: Nats(), +u: Mm.Buffers, +hb: Qn.Bank(b), +n: {S.Nats.has(said, id) == False{} : Bool}, f: Fw.Fewer(xs, ys), rq: N.Records.quiet(ys, said, u)) -> Re.Recs.harmless(Qr.Recs(id, es, b, w), xs, u):
  (harm.if(S.Nats.has(xs, id), xs, ys, said, u, id, U32.add(2, J.Other(b)), {==}, n, Qr.two(b, hb), f, rq), Qr.harmless(es, b, w, xs, u, hb))

def alone(+own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: Es(), +more: Tasks()) -> Fw.Fewer(S.Tasks.wants([S.Task{own, h, p, es}]), S.Tasks.wants(Con{S.Task{own, h, p, es}, more})):
  Fw.both(S.Point.ids(p), S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), Nil{}), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(more)), Fw.self(S.Point.ids(p)), Fw.both(S.Entries.ids(es), S.Entries.ids(es), Nil{}, S.Tasks.wants(more), Fw.self(S.Entries.ids(es)), Unit{}))

def other.hand(+k: Nat, +ls: Nats(), +e: {k == 0n : Nat}, n: Q.No(S.Nats.has(Con{k, ls}, 0n))) -> Empty:
  K.ft(Empty, (%e : Q.No(S.Nats.has(Con{_, ls}, 0n)); n))

# LEMMA
def parked(t: S.Task, +more: Tasks(), +now: Tasks(), +i: Fs.Far(), +j: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +id: Nat, +eo: Es(), +b: U32, +said: Nats(), +ks: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers,
  +vx: S.View.of(w, 0n, N.Prog.two(g), x), +hb: Qn.Bank(b), +n: {S.Nats.has(said, id) == False{} : Bool}, +ps: Qk.Pass(g, Qr.Recs(id, eo, b, w), ks, m, shown, notes, ss, s, e, nx, u, w), rq: N.Records.quiet(S.Tasks.wants(Con{t, more}), said, u), le: S.Tasks.lead(Con{t, now}), nl: Q.No(S.Nats.has(S.Tasks.lanes(Con{t, now}), 0n)),
  a: N.Tasks.now.far(i, Con{t, more}, N.Turn{g, q, s0, r, e0, wd}, 1n, said, S.Cells{m, shown, notes, ss}, u)) -> N.Task.now.far(j, N.Turn{g, q, s0, r, e0, wd}, 1n, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, t):
  match t rq le nl a:
    case S.Task{None{}, S.Hand.parks{}, +p, +es} rq _ _ Tuple{a, _}:
      Inr{Inr{Inr{Inr{Inr{Qk.parks(g, Qr.Recs(id, eo, b, w), ks, m, shown, notes, ss, s, e, nx, u, w, x, vx, None{}, p, es, said,
        harm(id, eo, b, w, S.Tasks.wants([S.Task{None{}, S.Hand.parks{}, p, es}]), S.Tasks.wants(Con{S.Task{None{}, S.Hand.parks{}, p, es}, more}), said, u, hb, n, alone(None{}, S.Hand.parks{}, p, es, more), rq), ps,
        Jq.only(i, g, q, s0, r, e0, wd, 1n, said, S.Cells{m, shown, notes, ss}, u, None{}, p, es, a))}}}}}
    case S.Task{None{}, S.Hand.runs{+k}, +p, +es} _ le nl _:
      Empty.absurd(N.Task.now.far(j, N.Turn{g, q, s0, r, e0, wd}, 1n, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{None{}, S.Hand.runs{k}, p, es}), other.hand(k, S.Tasks.lanes(now), le, nl))
    case S.Task{None{}, S.Hand.leaves{+k}, +p, +es} _ le _ _:
      Empty.absurd(N.Task.now.far(j, N.Turn{g, q, s0, r, e0, wd}, 1n, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{None{}, S.Hand.leaves{k}, p, es}), le)
    case S.Task{None{}, S.Hand.left{}, +p, +es} _ le _ _:
      Empty.absurd(N.Task.now.far(j, N.Turn{g, q, s0, r, e0, wd}, 1n, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{None{}, S.Hand.left{}, p, es}), le)
    case S.Task{Some{+z}, +h, +p, +es} _ le _ _:
      Empty.absurd(N.Task.now.far(j, N.Turn{g, q, s0, r, e0, wd}, 1n, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, S.Task{Some{z}, h, p, es}), le)
