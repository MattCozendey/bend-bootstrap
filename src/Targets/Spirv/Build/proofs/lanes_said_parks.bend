# The first lane says what it owes: the parked program, and a task that is due
# ================================================================================
#
# As ./lanes_rest_parks.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_seen.bend as Sn
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_lane.bend as La
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_kinds.bend as Ki
import ./lanes_rest_tasks.bend as Tk
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_idle.bend as Id
import ./lanes_said_task.bend as Tas
import ./lanes_rest_parks.bend as Old
import ./lanes_said_off.bend as Pf

def parks.view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +said: Re.Nats(), +id: Nat, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: Old.No(Nat.is_eq(l, 0n)), +ei: Ap.Of(ss, 0n, t), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), +new: Vi.New(v, w, x), a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, ns, ss}, t, v)) -> N.Root.parks(g, es, r, fs, id, said, S.Cells{k, shown2, ns2, ss2}, t, x):
  match a:
    case Tuple{+q, Tuple{+c, Tuple{+z, Tuple{+o, Tuple{+ks, Tuple{+rs2, Tuple{l1, Tuple{Tuple{l2, Tuple{+ak, Tuple{al, an}}}, Tuple{Tuple{+j, Tuple{pb, ar}}, Tuple{pk, Tuple{Tuple{n1, Tuple{n2, Tuple{n3, Tuple{n4, Tuple{bw, hg}}}}}, Tuple{few, Tuple{Tuple{me, Tuple{s2, s3}}, Tuple{+en, Tuple{+nx, ju}}}}}}}}}}}}}}}:
      +two = N.Prog.two(g)
      +wo = Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
      +kn = Hd.fst(Sn.Known(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), Gc.And(Sn.Parts(g, S.Cells{m, shown, ns, ss}), Gc.And(Re.All.had(ns, List.append(&2, Gc.Spot, ns2, gone)), Gc.And(Hp.Spots.more(shown, shown2), Gc.And(Cl.Sizes(gone, 6n), Gc.And(Cl.Sizes(gone, 24n), Cl.Sizes(gone, Nat.add(24n, two))))))), wo)
      +e0 = Ki.ctl(v, w, x, new)
      +sx = Hd.snd(Sc.Buffer.same(x, v, 0), Sc.Shared.same(x, w), new)
      +ab = Hd.arrays(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, ne, kn, sv, sx)
      +sm = Old.same(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, v, x, q, Hd.one(v, u, sv), Hd.one(x, w, sx), wo, j)
      +wb = Hd.snd(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Old.Same(two, v, x, q), sm)
      (q, (c, (z, (o, (ks, (rs2, (La.link(v, x, two, G.At.park(), S.Bytes(q), e0, l1), ((La.link(v, x, two, G.At.wait(), S.Bytes(id), e0, l2), (ak, (La.link(v, x, two, G.At.asks(), ak, e0, al), an))), ((Hd.fst(Gc.Spots.has(ns2, q, Nat.add(24n, two)), Old.Same(two, v, x, q), sm), (Old.before(two, v, x, q, e0, pb), Id.as.was(v, x, 2, 0, 0, Equal.sym(Old.Mu(), Me.Read(x, 2, 0), Me.Read(v, 2, 0), Vi.at.read(v, x, 2, 0, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(v, 2), Mm.Buffers.at(x, 2), ab))), ar))), (Old.parked(N.Prog.old(g), q, c, z, v, x, Old.old.two(g, v, x, q, wb), pk),
        ((Old.behind(two, v, x, q, 32, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n1), (Old.behind(two, v, x, q, 33, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n2), (Old.behind(two, v, x, q, 34, Gr.U(1n+List.length(&2, S.Entry, es)), {==}, wb, n3), (Old.behind(two, v, x, q, 35, rs2, {==}, wb, n4), (Old.seen(two, z, Nat.double(S.Space.watch(t, 0n)), v, x, q, wb, bw), Old.highs(t, m, k, v, x, Id.watched(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, t, v, x, ne, ei, wo, Hd.one(v, u, sv), Hd.one(x, w, sx)), hg)))))),
          (few, ((Old.memory(ks, m, shown, ns, ss, k, shown2, ns2, ss2, o, Wa.around(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, wo), me), (Se.buffer(z, v, x, 2, s2, ab), Se.buffer(z, v, x, 3, s3, Hd.program(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, kn, sv, sx)))), (en, (nx, La.jumps(g, 0n, None{}, es, r, fs, c, z, o, ks, ns, ss, ns2, ss2, N.Space.clean(t, en, nx), ju))))))))))))))))

def parks.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +said: Re.Nats(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +ne: Old.No(Nat.is_eq(l, 0n)), +ei: Ap.Of(ss, 0n, t), pl: Gc.And(Ap.Of(ss2, 0n, t), Gc.Le(1n, 64n)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u), q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, 0n, N.Prog.two(g), x))),
  r1: S.Record.at(S.Cells{k, shown2, ns2, ss2}, id, S.Offer.frame(o), fs), r2: S.Records.at(es, S.Cells{k, shown2, ns2, ss2}), a: N.Root.parks(g, es, r, fs, id, said, S.Cells{m, shown, ns, ss}, t, v)) -> N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match pl q:
    case Tuple{e2, _} Tuple{+x, Tuple{+new, y}}:
      (r1, (r2, (x, (y, (t, (e2, parks.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, r, fs, es, t, v, x, ne, ei, h, sv, new, a)))))))

def parks(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +said: Re.Nats(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +ne: Old.No(Nat.is_eq(l, 0n)), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.parks(g, said, S.Cells{m, shown, ns, ss}, u, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.parks(g, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{None{}, S.Hand.parks{}, S.Point.waits{id, o, r, fs}, es}):
  match a:
    case Tuple{a1, Tuple{a2, Tuple{+v, Tuple{+y, Tuple{+t, Tuple{+ei, a3}}}}}}:
      parks.of(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, said, id, o, r, fs, es, t, v, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, t, ne, ei, h), h, Ta.shared(u, 0n, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, 0n, v, ne, {==}, h, y), Tas.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), Tas.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), a3)

def due(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +o: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +i: Nat, +p: S.Point, +es: Old.Es(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(N.Other(r)), +ne: Old.No(Nat.is_eq(l, i)), +ex: Tk.Extra(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, N.Other(r)), +iz: S.Yes(S.Nats.has(ids, id)), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{m, shown, ns, ss}, u, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es})) ->
  N.Task.due(N.Turn{g, q, s, r, e, wd}, o, S.Cells{k, shown2, ns2, ss2}, w, S.Task{Some{S.Own{id, f, fs}}, S.Hand.runs{i}, p, es}):
  match a:
    case Tuple{Tuple{+a1, wt}, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+n, Tuple{+b1, Tuple{b2, Tuple{+b3, Tuple{+b4, b5}}}}}}}}}}:
      +hx = K.le.trans(List.length(&2, U32, xs), wd, 64n, Old.wide.few(xs, u, N.Prog.two(g), N.Other(r), wd, b3), hw)
      ((a1, Id.waits(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, N.Prog.nums(g), N.Other(r), bk, e, i, Old.among(o, i, wd, hw, a1), ne, h, ex, wt)), (a2, (Tas.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(f), fs, h, iz, a3), (xs, (j, (n, (b1, Old.boards(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, i, j, n, U32.is_eq(N.Other(r), 1), e, S.Bytes(id), wd, N.Other(r), hx, b1, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), b2, Old.wide(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, xs, N.Other(r), wd, bk, ex, b3), b4, b5))))))))
