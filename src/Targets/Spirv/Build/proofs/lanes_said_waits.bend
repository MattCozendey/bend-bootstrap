# The first lane says what it owes: a task that waits
# =======================================================
#
# As ./lanes_rest_waits.bend, when the turn writes only halves that no task reads, whatever they say: the word may be 2, and a task may want its record.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as Vi
import ./lanes_rest_clear.bend as Cl
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_notes.bend as No2
import ./lanes_rest_lane.bend as La
import ./lanes_rest_left.bend as Lf
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_kinds.bend as Ki
import ./lanes_said_notes.bend as No2s
import ./lanes_said_task.bend as Tas
import ./lanes_rest_waits.bend as Old
import ./lanes_said_off.bend as Pf

def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +v: Mm.Buffers, +x: Mm.Buffers, +id: Nat, +i: U32, +hp: Cl.Half.read(U32.to_nat(i)), h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n)) ->
  {Me.Read(v, 1, U32.add(Ls.At(id), i)) == Me.Read(x, 1, U32.add(Ls.At(id), i)) : Old.Mu()}:
  +p = Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))
  %Equal.sym(U32, U32.add(Ls.At(id), i), p, No2.index(id, i)) : {Me.Read(v, 1, _) == Me.Read(x, 1, _) : Old.Mu()}
  K.trans3(Old.Mu(), Me.Read(v, 1, p), Me.Read(u, 1, p), Me.Read(w, 1, p), Me.Read(x, 1, p), Vi.at.read(u, v, 1, p, ev), No2s.half(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, ids, id, U32.to_nat(i), hp, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), iz, hs, j), Equal.sym(Old.Mu(), Me.Read(x, 1, p), Me.Read(w, 1, p), Vi.at.read(w, x, 1, p, ex)))

def any(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +hd: S.Hand, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +bk: Old.Bank(b), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n),
  +few: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), a: N.Left.at(S.Cells{m, shown, ns, ss}, v, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es})) -> N.Left.at(S.Cells{k, shown2, ns2, ss2}, x, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es}):
  +wo = Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
  Lf.left(own, oi, ob, ofs, hd, id, o, r, fs, es, m, k, shown, shown2, ns, ns2, ss, ss2, v, x, b, few, Old.around(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, wo), (half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, U32.add(6, b), Old.six(b, bk), h, ev, ex, iz, j), half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, 8, Inr{({==}, {==})}, h, ev, ex, iz, j)),
    +q => +g0 => (Old.note24(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, q, wo, g0), Lf.same(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, q, ev, ex, wo, g0)), a)

def left(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +b: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +bk: Old.Bank(b), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.left(b, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.left(b, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es}):
  match own a:
    case None{} Tuple{_, Tuple{_, no}}:
      match no:
    case Some{S.Own{+oid, S.Offer{+oi, +ob}, +ofs}} Tuple{+a1, Tuple{Tuple{a2, Tuple{+a3, a4}}, a5}}:
      (Tas.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), ((Tas.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), (a3, a4)), any(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, u, w, b, oid, oi, ob, ofs, S.Hand.left{}, id, o, r, fs, es, bk, h, {==}, {==}, iz, Old.recorded(m, shown, ns, ss, id, S.Offer.frame(o), fs, a1), a3, a5)))

def leaves.view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +b: U32, +e: U32, +said: Re.Nats(), +i: Nat, +own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +t: S.Space, +v: Mm.Buffers, +bk: Old.Bank(b), +ne: Old.No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), pl: Gc.And(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n)), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u),
  q: Hp.Ex(Mm.Buffers, x => Gc.And(Vi.New(v, w, x), S.View.of(w, i, N.Prog.two(g), x))), r1: Gc.And(S.Record.at(S.Cells{k, shown2, ns2, ss2}, id, S.Offer.frame(o), fs), {Nat.is_eq(own, id) == False{} : Bool}), r2: S.Records.at(es, S.Cells{k, shown2, ns2, ss2}), a1: S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), a2: N.Ready.of(v, N.Prog.two(g), Some{S.Own{own, S.Offer{oi, ob}, ofs}}, es, said),
  a3: N.Left.at(S.Cells{m, shown, ns, ss}, v, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es}), a4: S.Note.is(v, id, U32.add(6, N.Other(b)), 0), +a5: N.Lane.leaves(g, i, Some{S.Own{own, S.Offer{oi, ob}, ofs}}, es, r, fs, id, S.Cells{m, shown, ns, ss}, t, v)) ->
  N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es}):
  match pl q:
    case Tuple{e2, _} Tuple{+x, Tuple{+new, y}}:
      +two = N.Prog.two(g)
      +e0 = Ki.ctl(v, w, x, new)
      +ev = Hd.one(v, u, sv)
      +ex = Hd.one(x, w, Hd.snd(Sc.Buffer.same(x, v, 0), Sc.Shared.same(x, w), new))
      +ow = {Some{S.Own{own, S.Offer{oi, ob}, ofs}} : Maybe<&2, S.Own>}
      (r1, (r2, (x, (y, ((La.link(v, x, two, G.At.epoch(), e, e0, a1), La.ready(two, ow, es, said, v, x, e0, a2)),
        ((any(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, b, own, oi, ob, ofs, S.Hand.leaves{i}, id, o, r, fs, es, bk, h, ev, ex, iz, j, Old.few(g, i, own, S.Offer{oi, ob}, ofs, es, r, fs, id, S.Cells{m, shown, ns, ss}, t, v, a5), a3),
          Lf.read(v, x, U32.add(Ls.At(id), U32.add(6, N.Other(b))), 0, half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, U32.add(6, N.Other(b)), Old.six(N.Other(b), Old.other(b, bk)), h, ev, ex, iz, j), a4)),
            (t, (e2, La.leaves(g, i, ow, es, r, fs, id, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, e0, a5, +ks => +n => +c => q0 => Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, c, q0), +h9 => Old.rests(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, ev, ex, e0, h9))))))))))

def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Pf.Recs.off(rs, ids), +b: U32, +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Old.Es(), +bk: Old.Bank(b), +ne: Old.No(Nat.is_eq(l, i)), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.leaves(g, b, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es}):
  match own a:
    case None{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{no, _}, _}}}}}}:
      match no:
    case Some{S.Own{+oid, S.Offer{+oi, +ob}, +ofs}} Tuple{Tuple{+a1, oth}, Tuple{a2, Tuple{+v, Tuple{+y, Tuple{Tuple{a3, a4}, Tuple{Tuple{a5, a6}, Tuple{+t, Tuple{+ei, a7}}}}}}}}:
      leaves.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, e, said, i, oid, oi, ob, ofs, id, o, r, fs, es, t, v, bk, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), iz, Old.recorded(m, shown, ns, ss, id, S.Offer.frame(o), fs, a1), h, Ta.shared(u, i, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, Ki.snd.fit(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), h, y),
        (Tas.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), oth), Tas.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), a3, a4, a5, a6, a7)
