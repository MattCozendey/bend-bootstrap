# The parked program, over a turn of the first lane itself
# =======================================================
#
# The first lane works for another task, and its turn writes no word of the parked place: that is a note (N.Cells.notes). As ./lanes_rest_parks.bend, which has it for a turn of another lane.
# LEMMA parks: t, t2 are the spaces of the lane before and after the turn; v, x its views. Links: the five words that the place names stay.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Rl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_now.bend as N
import ./lanes_saved.bend as Sa
import ./lanes_saved_memory.bend as Me2
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_places.bend as Pl
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_shown.bend as Sh
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2

import ./lanes_rest_pieces.bend as Pi
import ./lanes_rest_lane.bend as La
import ./lanes_rest_slots.bend as St
import ./lanes_rest_left.bend as Lf

import ./lanes_rest_task.bend as Ta

import ./lanes_rest_kinds.bend as Ki

import ./lanes_still_state.bend as Ss2
import ./lanes_rest_word.bend as Wo
import ./lanes_rest_tasks.bend as Tk
import ./lanes_areas.bend as As2
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_idle.bend as Id

import ./lanes_rest_parks.bend as Pk
import ./lanes_goes.bend as Go

def Zero() -> Gc.Regs:
  Gc.Regs{0n, 0n, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, 0n, 0n, 0n, Nt.Wd.adr{0n}}

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Stays(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32) -> Data:
  {S.Link(x, two, i) == S.Link(v, two, i) : Mu()}

def Links(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Stays(two, v, x, G.At.park()), Gc.And(Stays(two, v, x, G.At.wait()), Stays(two, v, x, G.At.asks()))), Gc.And(Stays(two, v, x, G.At.base()), Gc.And(Stays(two, v, x, G.At.many()), Stays(two, v, x, G.At.class()))))

def link(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +y: U32, +e: Stays(two, v, x, i), +a: S.Link.is(v, two, i, y)) -> S.Link.is(x, two, i, y):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{y}, e, a)

def before(+two: Nat, +v: Mm.Buffers, +x: Mm.Buffers, +a: Nat, +e: Gc.And(Stays(two, v, x, G.At.base()), Gc.And(Stays(two, v, x, G.At.many()), Stays(two, v, x, G.At.class()))), h: N.Pieces.before(v, two, a)) -> N.Pieces.before(x, two, a):
  match e h:
    case Tuple{+e1, Tuple{+e2, +e3}} Tuple{+p, Tuple{+q, Tuple{+c, Tuple{b1, Tuple{b2, Tuple{b3, b4}}}}}}:
      (p, (q, (c, (link(two, v, x, G.At.base(), p, e1, b1), (link(two, v, x, G.At.many(), q, e2, b2), (link(two, v, x, G.At.class(), c, e3, b3), b4))))))

def clean(t: S.Space, t2: S.Space, +end: Nat, +next: Nt.Wd, h: Go.Same(t, t2)) -> {N.Space.clean(t2, end, next) == N.Space.clean(t, end, next) : S.Space}:
  match t t2 h:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _} Tuple{+a, Tuple{+b, Tuple{+c, +d}}}:
      %Equal.sym(Nat, start2, start, a) : {N.Space.clean(S.Space{_, lim2, base2, old2, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) == N.Space.clean(S.Space{start, lim, base, old, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) : S.Space}
      %Equal.sym(Nat, lim2, lim, b) : {N.Space.clean(S.Space{start, _, base2, old2, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) == N.Space.clean(S.Space{start, lim, base, old, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) : S.Space}
      %Equal.sym(Nat, base2, base, c) : {N.Space.clean(S.Space{start, lim, _, old2, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) == N.Space.clean(S.Space{start, lim, base, old, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) : S.Space}
      %Equal.sym(Nat, old2, old, d) : {N.Space.clean(S.Space{start, lim, base, _, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) == N.Space.clean(S.Space{start, lim, base, old, Zero(), S.Lay{Nil{}, Nil{}}}, end, next) : S.Space}
      {==}

def watch(t: S.Space, t2: S.Space, +i: Nat, h: Go.Same(t, t2)) -> {S.Space.watch(t2, i) == S.Space.watch(t, i) : Nat}:
  match t t2 h:
    case S.Space{_, _, +base, _, _, _} S.Space{_, _, +base2, _, _, _} Tuple{_, Tuple{_, Tuple{+c, _}}}:
      Equal.cong(Nat, Nat, b => S.Space.watch(S.Space{0n, 0n, b, 0n, Zero(), S.Lay{Nil{}, Nil{}}}, i), base2, base, c)

def view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +said: Re.Nats(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +t: S.Space, +t2: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +wo: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +ab: Sc.Buffer.same(v, x, 2), +pg: Sc.Buffer.same(v, x, 3), +lk: Links(N.Prog.two(g), v, x), +sa: Go.Same(t, t2), +hi: Pk.Highs(t2, x),
  a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, ns, ss}, t, v)) -> N.Root.parks(g, es, r, fs, id, said, S.Cells{k, shown2, ns2, ss2}, t2, x):
  match lk a:
    case Tuple{Tuple{+k1, Tuple{+k2, +k4}}, +k3} Tuple{+q, Tuple{+c, Tuple{+z, Tuple{+o, Tuple{+ks, Tuple{+rs2, Tuple{l1, Tuple{Tuple{l2, Tuple{+ak, Tuple{al, an}}}, Tuple{Tuple{+j, Tuple{pb, ar}}, Tuple{pk, Tuple{Tuple{n1, Tuple{n2, Tuple{n3, Tuple{n4, Tuple{+bw, hg}}}}}, Tuple{few, Tuple{Tuple{me, Tuple{s2, s3}}, Tuple{+en, Tuple{+nx, +ju}}}}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +sm = Pk.same(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, v, x, q, ev, ex, wo, j)
      +wb = Hd.snd(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Pk.Same(two, v, x, q), sm)
      (q, (c, (z, (o, (ks, (rs2, (link(two, v, x, G.At.park(), S.Bytes(q), k1, l1), ((link(two, v, x, G.At.wait(), S.Bytes(id), k2, l2), (ak, (link(two, v, x, G.At.asks(), ak, k4, al), an))), ((Hd.fst(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Pk.Same(two, v, x, q), sm), (before(two, v, x, q, k3, pb), Id.as.was(v, x, 2, 0, 0, Equal.sym(Mu(), Me.Read(x, 2, 0), Me.Read(v, 2, 0), Vi.at.read(v, x, 2, 0, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(x, 2), ab))), ar))), (Pk.parked(N.Prog.old(g), q, c, z, v, x, Pk.old.two(g, v, x, q, wb), pk),
        ((Pk.behind(two, v, x, q, 32, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n1), (Pk.behind(two, v, x, q, 33, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n2), (Pk.behind(two, v, x, q, 34, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n3), (Pk.behind(two, v, x, q, 35, rs2, {==}, wb, n4),
          ((%Equal.sym(Nat, S.Space.watch(t2, 0n), S.Space.watch(t, 0n), watch(t, t2, 0n, sa)) : S.Words.both(16n, z, 1, Nat.double(_), x, 1, Nat.add(Nat.double(Nat.add(q, two)), 16n)); Pk.seen(two, z, Nat.double(S.Space.watch(t, 0n)), v, x, q, wb, bw)), hi))))),
          (few, ((Pk.memory(ks, m, shown, ns, ss, k, shown2, ns2, ss2, o, Wa.around(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, wo), me), (Se.buffer(z, v, x, 2, s2, ab), Se.buffer(z, v, x, 3, s3, pg))),
            (en, (nx, (%Equal.sym(S.Space, N.Space.clean(t2, en, nx), N.Space.clean(t, en, nx), clean(t, t2, en, nx, sa)) : N.Lane.jumps(g, 0n, None{}, es, r, fs, c, z, S.Cells{o, ks, ns2, ss2}, _); La.jumps(g, 0n, None{}, es, r, fs, c, z, o, ks, ns, ss, ns2, ss2, N.Space.clean(t, en, nx), ju)))))))))))))))))
