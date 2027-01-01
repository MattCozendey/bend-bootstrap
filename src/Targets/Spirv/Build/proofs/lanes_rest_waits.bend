# The cases of a task that waits
# ===============================
#
# For ./lanes_rest_tasks.bend: its lane leaves it (leaves), nobody has it (left), or it is the program, and the first lane parked it (parks).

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
import ./lanes_rest_room.bend as Rm

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# The record of what it waits for
# -------------------------------

# a half that a task reads, in the buffers of two lanes
def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +v: Mm.Buffers, +x: Mm.Buffers, +id: Nat, +i: U32, +hp: Cl.Half.read(U32.to_nat(i)), h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n)) ->
  {Me.Read(v, 1, U32.add(Ls.At(id), i)) == Me.Read(x, 1, U32.add(Ls.At(id), i)) : Mu()}:
  +p = Gr.U(Nat.add(Nat.double(id), U32.to_nat(i)))
  %Equal.sym(U32, U32.add(Ls.At(id), i), p, No2.index(id, i)) : {Me.Read(v, 1, _) == Me.Read(x, 1, _) : Mu()}
  K.trans3(Mu(), Me.Read(v, 1, p), Me.Read(u, 1, p), Me.Read(w, 1, p), Me.Read(x, 1, p), Vi.at.read(u, v, 1, p, ev), No2.half(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, ids, id, U32.to_nat(i), hp, Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h), iz, hs, j), Equal.sym(Mu(), Me.Read(x, 1, p), Me.Read(w, 1, p), Vi.at.read(w, x, 1, p, ex)))

# a bank
def Bank(+b: U32) -> Data:
  Gc.Alt({b == 0 : U32}, {b == 1 : U32})

def six(+b: U32, h: Bank(b)) -> Cl.Half.read(U32.to_nat(U32.add(6, b))):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : Cl.Half.read(U32.to_nat(U32.add(6, _)))
      Inr{({==}, {==})}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : Cl.Half.read(U32.to_nat(U32.add(6, _)))
      Inr{({==}, {==})}

def other(+b: U32, h: Bank(b)) -> Bank(N.Other(b)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : Bank(N.Other(_))
      Inr{{==}}
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : Bank(N.Other(_))
      Inl{{==}}

def around(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w)) -> Lf.Around(m, k, shown, shown2):
  match h:
    case Tuple{+kn, Tuple{+p, Tuple{_, Tuple{more, _}}}}:
      (Hd.fst(Hp.Spots.same(Con{Se.Bottom(), shown}, m, k), Se.Spots.both(Con{Se.Bottom(), shown}, u, w), Sn.seen(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, kn, p)), more)

# What a lane wrote down that left it
# -----------------------------------

def note24(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +a: Nat, h: No2.World(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w), +j: Gc.Spots.has(ns, a, 24n)) -> Gc.Spots.has(ns2, a, 24n):
  match h:
    case Tuple{b1, Tuple{b2, Tuple{b3, Tuple{b4, Tuple{b5, Tuple{+z, b6}}}}}}:
      No2.note(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, a, 24n, z, (b1, (b2, (b3, (b4, (b5, (z, b6)))))), j)

def any(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +v: Mm.Buffers, +x: Mm.Buffers, +b: U32, +own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +hd: S.Hand, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +bk: Bank(b), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n),
  +few: Gc.Le(1n+List.length(&2, S.Entry, es), 8n), a: N.Left.at(S.Cells{m, shown, ns, ss}, v, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es})) -> N.Left.at(S.Cells{k, shown2, ns2, ss2}, x, b, S.Task{Some{S.Own{own, S.Offer{oi, ob}, ofs}}, hd, S.Point.waits{id, o, r, fs}, es}):
  +wo = Ta.world(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, h)
  Lf.left(own, oi, ob, ofs, hd, id, o, r, fs, es, m, k, shown, shown2, ns, ns2, ss, ss2, v, x, b, few, around(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, wo), (half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, U32.add(6, b), six(b, bk), h, ev, ex, iz, j), half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, 8, Inr{({==}, {==})}, h, ev, ex, iz, j)),
    +q => +g0 => (note24(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, q, wo, g0), Lf.same(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, v, x, q, ev, ex, wo, g0)), a)

def recorded(+m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +id: Nat, +f: Fl.Frame, +fs: S.Frames(), h: S.Record.at(S.Cells{m, shown, ns, ss}, id, f, fs)) -> Gc.Spots.has(ns, id, 6n):
  match h:
    case Tuple{j, _}:
      j

# LEMMA. Nobody has the task
def left(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +b: U32, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +bk: Bank(b), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.left(b, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.left(b, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, r, fs}, es}):
  match own a:
    case None{} Tuple{_, Tuple{_, no}}:
      match no:
    case Some{S.Own{+oid, S.Offer{+oi, +ob}, +ofs}} Tuple{+a1, Tuple{Tuple{a2, Tuple{+a3, a4}}, a5}}:
      (Ta.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), ((Ta.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), (a3, a4)), any(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, u, w, b, oid, oi, ob, ofs, S.Hand.left{}, id, o, r, fs, es, bk, h, {==}, {==}, iz, recorded(m, shown, ns, ss, id, S.Offer.frame(o), fs, a1), a3, a5)))

# A lane that leaves
# ------------------

def few(+g: N.Prog, +i: Nat, +oid: Nat, +of: S.Offer, +ofs: S.Frames(), +es: Es(), +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +t: S.Space, +v: Mm.Buffers, h: N.Lane.leaves(g, i, Some{S.Own{oid, of, ofs}}, es, r, fs, id, cs, t, v)) -> Gc.Le(1n+List.length(&2, S.Entry, es), 8n):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{e, _}, _}, _}}}}}}}}}}}}:
      K.le.trans(1n+List.length(&2, S.Entry, es), 2n+List.length(&2, S.Entry, es), 8n, K.le.right(1n, 1n+List.length(&2, S.Entry, es)), e)

# the words that a lane without a task needs
def rests(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +i: Nat, +t: S.Space, +v: Mm.Buffers, +x: Mm.Buffers, +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w),
  +ev: Sc.Buffer.same(v, u, 1), +ex: Sc.Buffer.same(x, w, 1), +e0: La.Ctl(v, x), +a: N.Room.rests(N.Prog.nums(g), S.Cells{m, shown, ns, ss}, v, t)) -> N.Room.rests(N.Prog.nums(g), S.Cells{k, shown2, ns2, ss2}, x, t):
  match h a:
    case Tuple{Tuple{kn, Tuple{pa, _}}, _} Tuple{+a1, +a2}:
      Rm.rests(g, l, rs, ls, gone, S.Cells{m, shown, ns, ss}, S.Cells{k, shown2, ns2, ss2}, u, w, i, t, v, x, ne, ei, kn, pa, ev, ex, La.idle.on(t, N.Prog.nums(g), v, x, e0, a1), (a1, a2))

def leaves.view(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +b: U32, +e: U32, +said: Re.Nats(), +i: Nat, +own: Nat, +oi: Fl.Frame, +ob: Nc.Beside, +ofs: S.Frames(), +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +t: S.Space, +v: Mm.Buffers, +bk: Bank(b), +ne: No(Nat.is_eq(l, i)), +ei: Ap.Of(ss, i, t), pl: Gc.And(Ap.Of(ss2, i, t), Gc.Le(1n+i, 64n)), +iz: S.Yes(S.Nats.has(ids, id)), +j: Gc.Spots.has(ns, id, 6n), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), +sv: Sc.Shared.same(v, u),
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
        ((any(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, b, own, oi, ob, ofs, S.Hand.leaves{i}, id, o, r, fs, es, bk, h, ev, ex, iz, j, few(g, i, own, S.Offer{oi, ob}, ofs, es, r, fs, id, S.Cells{m, shown, ns, ss}, t, v, a5), a3),
          Lf.read(v, x, U32.add(Ls.At(id), U32.add(6, N.Other(b))), 0, half(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, v, x, id, U32.add(6, N.Other(b)), six(N.Other(b), other(b, bk)), h, ev, ex, iz, j), a4)),
            (t, (e2, La.leaves(g, i, ow, es, r, fs, id, m, shown, ns, ss, k, shown2, ns2, ss2, t, v, x, e0, a5, +ks => +n => +c => q0 => Ta.held(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, sv, new, ks, n, c, q0), +h9 => rests(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, v, x, ne, ei, h, ev, ex, e0, h9))))))))))

# LEMMA
def leaves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +m: H.Mem(), +shown: H.Spots(), +ns: H.Spots(), +ss: List<&2, S.Lane>, +k: H.Mem(), +shown2: H.Spots(), +ns2: H.Spots(), +ss2: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +ids: Re.Nats(), +hs: Re.Recs.harmless(rs, ids, u), +b: U32, +e: U32, +said: Re.Nats(), +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Es(), +bk: Bank(b), +ne: No(Nat.is_eq(l, i)), +iz: S.Yes(S.Nats.has(ids, id)), +ie: Ta.In(S.Entries.ids(es), ids), +h: Ta.Setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w), a: N.Task.leaves(g, b, e, said, S.Cells{m, shown, ns, ss}, u, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es})) ->
  N.Task.leaves(g, b, e, said, S.Cells{k, shown2, ns2, ss2}, w, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, r, fs}, es}):
  match own a:
    case None{} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{no, _}, _}}}}}}:
      match no:
    case Some{S.Own{+oid, S.Offer{+oi, +ob}, +ofs}} Tuple{Tuple{+a1, oth}, Tuple{a2, Tuple{+v, Tuple{+y, Tuple{Tuple{a3, a4}, Tuple{Tuple{a5, a6}, Tuple{+t, Tuple{+ei, a7}}}}}}}}:
      leaves.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, b, e, said, i, oid, oi, ob, ofs, id, o, r, fs, es, t, v, bk, ne, ei, Ta.place(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), iz, recorded(m, shown, ns, ss, id, S.Offer.frame(o), fs, a1), h, Ta.shared(u, i, N.Prog.two(g), v, y), Ta.view(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, v, ne, Ki.snd.fit(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, i, t, ne, ei, h), h, y),
        (Ta.record(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, id, S.Offer.frame(o), fs, h, iz, a1), oth), Ta.records(es, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, h, ie, a2), a3, a4, a5, a6, a7)
