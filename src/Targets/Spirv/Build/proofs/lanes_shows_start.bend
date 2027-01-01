# lanes: a lane that showed and saved is at the start of its call
# ===============================================================
#
# At.start of ./lanes_next_call.bend for a turn that shows: the call, the noted frames and the words of the task are of ./lanes_shows_lane.bend, ./lanes_shows_noted.bend and ./lanes_shows_own.bend; here are the save, the links of a scan, and the cells, which the lane sees as the state has them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Gk
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_sees.bend as Se
import ./lanes_show_code.bend as Shc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_save_sees.bend as Sv
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_links.bend as Lk
import ./lanes_next_call.bend as Nc

# LEMMA: a link behind those of the entries, which Show does not write, is as before the turn
def link(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +i: Nat, +k: Rl.Links(lk), +ct: Gc.Le(Rl.Count(es), 8n), +lo: Gc.Le(80n, i), +hi: Gc.Le(1n+i, 128n), fr: Lk.Free(i),
  +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs), +tc: St.There(cs, bs)) ->
  {Me.Read(St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs), 0, U32.add(Gr.U(lk), Gr.U(i))) == Me.Read(St.After(cs, bs), 0, U32.add(Gr.U(lk), Gr.U(i))) : Maybe<&2, U32>}:
  +x = U32.add(Gr.U(lk), Gr.U(i))
  +ds = Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs)
  +c1 = Rs.All(es, Gr.U(lk), 0, hp, cs)
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(ds, bs), 0, x), St.Get(ds, bs, 0, x), Me.Read(St.After(cs, bs), 0, x), St.get(ds, bs, 0, x, t0),
    Equal.trans(Maybe<&2, U32>, St.Get(ds, bs, 0, x), St.Get(c1, bs, 0, x), Me.Read(St.After(cs, bs), 0, x), Lk.shown(b, q, g, t, m, b3, b0, lk, S.Bytes(Rs.All.end(es, hp)), tp, st, lm, nb, c1, bs, i, k, hi, fr),
      Equal.trans(Maybe<&2, U32>, St.Get(c1, bs, 0, x), St.Get(cs, bs, 0, x), Me.Read(St.After(cs, bs), 0, x), (%Gr.nat(lk, i) : {St.Get(c1, bs, 0, _) == St.Get(cs, bs, 0, _) : Maybe<&2, U32>}; Rl.kept(es, lk, 0n, hp, cs, bs, i, k, ct, Inr{(lo, hi)})), Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, x), St.Get(cs, bs, 0, x), St.get(cs, bs, 0, x, tc)))))

def scan(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +two: Nat, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(Sl.Slice.links(two)), +ct: Gc.Le(Rl.Count(es), 8n),
  +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs), +tc: St.There(cs, bs), h: N.Scan.none(St.After(cs, bs), two)) -> N.Scan.none(St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs), two):
  (f, c) = h
  +lk = Sl.Slice.links(two)
  +v = St.After(cs, bs)
  +u = St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs)
  +free = {((({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))) : Lk.Free(96n)}
  +fred = {((({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))) : Lk.Free(97n)}
  (Equal.trans(Maybe<&2, U32>, S.Link(u, two, G.At.follow()), S.Link(v, two, G.At.follow()), Some{0}, link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, cs, bs, 96n, k, ct, {==}, {==}, free, t0, tc), f),
    Equal.trans(Maybe<&2, U32>, S.Link(u, two, G.At.copy()), S.Link(v, two, G.At.copy()), Some{0}, link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, cs, bs, 97n, k, ct, {==}, {==}, fred, t0, tc), c))

def scan.in(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +two: Nat, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +cs: St.Stores(), +bs: Mm.Buffers, +k: Rl.Links(Sl.Slice.links(two)), +ct: Gc.Le(Rl.Count(es), 8n),
  +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs), +tc: St.There(cs, bs), h: N.Calls.in(St.After(cs, bs), two)) -> N.Calls.in(St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs), two):
  (sn, z) = h
  +ds = Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs)
  (scan(es, b, q, g, t, m, b3, b0, two, hp, tp, st, lm, nb, cs, bs, k, ct, t0, tc, sn),
    Equal.trans(Maybe<&2, U32>, W.Size(St.After(ds, bs), 0), W.Size(bs, 0), Some{Gr.U(Sl.Slice.size(two))}, St.after.size(ds, bs, 0, t0),
      Equal.trans(Maybe<&2, U32>, W.Size(bs, 0), W.Size(St.After(cs, bs), 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Maybe<&2, U32>, W.Size(St.After(cs, bs), 0), W.Size(bs, 0), St.after.size(cs, bs, 0, tc)), z)))

# LAW. The cells after the turn are the ones that the lane sees
def start(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +w: Nt.Wd, +fs: Ta.Entries(), +zs: Ta.Noteds(), +mm: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss2: List<&2, S.Lane>, +s2: S.Space,
  +es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +k: Rl.Links(Sl.Slice.links(two)), +ct: Gc.Le(Rl.Count(es), 8n), +tc: St.There(cs, bs), +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs),
  +t1: St.There(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs)), bs), h: N.Calls.in(St.After(cs, bs), two),
  call: N.Call.at(n, ms, top, l, e, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs), S.Cells{mm, shown2, notes2, ss2}, s2), pl: S.Placed(S.Cpu{pc, fp, alt, sp, acc}),
  noted: N.Noted.fine(zs, e, N.Entries.deep(fs, S.Own.depth(own))),
  words: N.Task.words(own, e, w, fs, zs, Nil{}, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs)), bs), two, S.Cells{mm, shown2, notes2, ss2}, s2),
  cap: Se.Cap.now(l, s2, St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs)), bs), two)) ->
  Nc.At.start(N.Prog{bp, n, y, top, two, ms}, l, own, e, fs, zs, S.Cells{mm, shown2, notes2, ss2}, s2, mm, shown2, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs),
    St.After(Sv.Writes(Sl.Slice.links(two), pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs)), bs)):
  +lk = Sl.Slice.links(two)
  +ds = Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs)
  ((scan.in(es, b, q, g, t, m, b3, b0, two, hp, tp, st, lm, nb, cs, bs, k, ct, t0, tc, h), ((Sv.cpu(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, ds, bs, k, t1), pl), Nc.seen(l, two, St.After(ds, bs), St.After(Sv.Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, ds), bs), Sv.sees(two, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, ds, bs, k, t0, t1)))),
    (call, (((Gk.more.refl(shown2), Gk.same.refl(Con{Se.Bottom(), shown2}, mm)), cap), (noted, words))))
