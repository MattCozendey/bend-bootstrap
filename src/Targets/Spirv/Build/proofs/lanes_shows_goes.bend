# lanes: the task of a lane that showed goes on
# =============================================
#
# Task.start of ./lanes_next_call.bend for a turn that shows: At.start is of ./lanes_shows_start.bend, the records are of ./lanes_shows_records.bend; here are the links that say what the lane does, and the word of its ready offers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ssp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Link/proofs/rel.bend as Lr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_pieces.bend as P
import ./lanes_steps_known.bend as Kn
import ./lanes_show_code.bend as Shc
import ./lanes_records.bend as Rs
import ./lanes_records_links.bend as Rl
import ./lanes_save_plain.bend as Sp
import ./lanes_save_sees.bend as Sv
import ./lanes_shows_run.bend as Sr
import ./lanes_shows_task.bend as Ta
import ./lanes_shows_links.bend as Lk
import ./lanes_shows_own.bend as Ow
import ./lanes_shows_cells.bend as Ce
import ./lanes_shows_ready.bend as Rd
import ./lanes_next_call.bend as Nc

# all that the turn and the save write
def Ends(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores()) -> St.Stores():
  Sv.Writes(lk, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs))

# LEMMA: a link that is none of the entries, and none that Show or the save write, is as before the turn
def link(+es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +lk: Nat, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +i: Nat, +k: Rl.Links(lk), +ct: Gc.Le(Rl.Count(es), 8n), +hi: Gc.Le(1n+i, 128n), +out: Rl.Out(0n, i), +fr: Lk.Free(i), +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs), bs),
  +t1: St.There(Ends(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), +tc: St.There(cs, bs)) ->
  {Me.Read(St.After(Ends(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), 0, U32.add(Gr.U(lk), Gr.U(i))) == Me.Read(St.After(cs, bs), 0, U32.add(Gr.U(lk), Gr.U(i))) : Maybe<&2, U32>}:
  +x = U32.add(Gr.U(lk), Gr.U(i))
  +c1 = Rs.All(es, Gr.U(lk), 0, hp, cs)
  +v = St.After(Ends(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)
  Equal.trans(Maybe<&2, U32>, Me.Read(v, 0, x), St.Get(c1, bs, 0, x), Me.Read(St.After(cs, bs), 0, x), Ow.link(b, q, g, t, m, b3, b0, lk, S.Bytes(Rs.All.end(es, hp)), tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, c1, bs, i, k, hi, fr, t0, t1),
    Equal.trans(Maybe<&2, U32>, St.Get(c1, bs, 0, x), St.Get(cs, bs, 0, x), Me.Read(St.After(cs, bs), 0, x), (%Gr.nat(lk, i) : {St.Get(c1, bs, 0, _) == St.Get(cs, bs, 0, _) : Maybe<&2, U32>}; Rl.kept(es, lk, 0n, hp, cs, bs, i, k, ct, out)),
      Equal.sym(Maybe<&2, U32>, Me.Read(St.After(cs, bs), 0, x), St.Get(cs, bs, 0, x), St.get(cs, bs, 0, x, tc))))

def place(own: Maybe<&2, S.Own>, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +e: {S.Link(v, two, G.At.park()) == S.Link(u, two, G.At.park()) : Maybe<&2, U32>}, +f: {S.Link(v, two, G.At.echo()) == S.Link(u, two, G.At.echo()) : Maybe<&2, U32>}, h: N.Own.place(own, u, two)) -> N.Own.place(own, v, two):
  match own:
    case None{}:
      Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.park()), S.Link(u, two, G.At.park()), Some{0}, e, h)
    case Some{_}:
      Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.echo()), S.Link(u, two, G.At.echo()), Some{0}, f, h)

def rest(+v: Mm.Buffers, +r: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, h: Sv.Six.are(v, r, ripe, ent, join, spec, fc, ready)) -> S.Control.is(v, U32.add(r, G.At.ready()), ready):
  (a, _) = h
  a

# LAW. bs2: the state after the turn, whose slice of the lane are the buffers that it saved. ss: the lanes before the turn. rd: ready, the word 103 that the save writes, for the entries before the turn
def goes(+bp: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +bs2: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ssp.Call, +w: Nt.Wd, +os: Ta.Entries(), +xs: Rl.News(), +zs: Ta.Noteds(), +mm: H.Mem(), +shown2: H.Spots(), +notes2: H.Spots(), +ss: List<&2, S.Lane>, +s2: S.Space,
  +es: Rs.Ones(), +b: Bool, +q: Bool, +g: Bool, +t: Bool, +m: Bool, +b3: Bool, +b0: Bool, +hp: Nat, +tp: U32, +st: U32, +lm: U32, +nb: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +ripe: U32, +ent: U32, +join: U32, +spec: U32, +fc: U32, +ready: U32, +cs: St.Stores(), +bs: Mm.Buffers,
  +k: Rl.Links(Sl.Slice.links(two)), +ct: Gc.Le(Rl.Count(es), 8n), +tc: St.There(cs, bs), +t0: St.There(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs),
  +t1: St.There(Ends(es, b, q, g, t, m, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs),
  +l47: S.Link.is(St.After(cs, bs), two, G.At.epoch(), ep), +l17: S.Link.is(St.After(cs, bs), two, 17, S.Doing(l, own)), pl: N.Own.place(own, St.After(cs, bs), two), rd: N.Ready.now(ready, S.Own.count(own), os, said),
  view: S.View.of(bs2, l, two, St.After(Ends(es, b, q, g, t, m, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)),
  recs: S.Records.at(Ta.Es(os, xs, hp), S.Cells{mm, shown2, notes2, P.Lanes.put(ss, l, s2)}),
  start: Nc.At.start(N.Prog{bp, n, y, top, two, ms}, l, own, e, Ta.Es(os, xs, hp), zs, S.Cells{mm, shown2, notes2, P.Lanes.put(ss, l, s2)}, s2, mm, shown2, w, S.Cpu{pc, fp, alt, sp, acc}, St.After(Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(Sl.Slice.links(two)), hp, tp, st, lm, nb, cs), bs),
    St.After(Ends(es, b, q, g, t, m, b3, b0, Sl.Slice.links(two), hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs))) ->
  Nc.Task.start(N.Prog{bp, n, y, top, two, ms}, ep, said, S.Cells{mm, shown2, notes2, P.Lanes.put(ss, l, s2)}, bs2, l, own, e, Ta.Es(os, xs, hp)):
  +lk = Sl.Slice.links(two)
  +u = St.After(cs, bs)
  +d = Sr.Words(es, b, q, g, t, m, b3, b0, Gr.U(lk), hp, tp, st, lm, nb, cs)
  +v = St.After(Ends(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs)
  +rdy = {rest(St.After(Ends(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs), bs), Gr.U(lk), ripe, ent, join, spec, fc, ready, Sv.six(Gr.U(lk), ripe, ent, join, spec, fc, ready, Kn.Over(Sp.Low(pc, fp, alt, sp, acc), d), bs, t1)) : S.Link.is(v, two, G.At.ready(), ready)}
  +free = {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(47n)}
  +fred = {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(17n)}
  +frep = {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(119n)}
  +frec = {(({==}, {==}), ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))) : Lk.Free(104n)}
  +e47 = {link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 47n, k, ct, {==}, Inl{{==}}, free, t0, t1, tc) : {S.Link(v, two, G.At.epoch()) == S.Link(u, two, G.At.epoch()) : Maybe<&2, U32>}}
  +e17 = {link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 17n, k, ct, {==}, Inl{{==}}, fred, t0, t1, tc) : {S.Link(v, two, 17) == S.Link(u, two, 17) : Maybe<&2, U32>}}
  +e19 = {link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 119n, k, ct, {==}, Inr{({==}, {==})}, frep, t0, t1, tc) : {S.Link(v, two, G.At.park()) == S.Link(u, two, G.At.park()) : Maybe<&2, U32>}}
  +e12 = {link(es, b, q, g, t, m, b3, b0, lk, hp, tp, st, lm, nb, pc, fp, alt, sp, acc, ripe, ent, join, spec, fc, ready, cs, bs, 104n, k, ct, {==}, Inr{({==}, {==})}, frec, t0, t1, tc) : {S.Link(v, two, G.At.echo()) == S.Link(u, two, G.At.echo()) : Maybe<&2, U32>}}
  (recs, (v, (view, (Equal.trans(Maybe<&2, U32>, S.Link(v, two, G.At.epoch()), S.Link(u, two, G.At.epoch()), Some{ep}, e47, l47), ((Equal.trans(Maybe<&2, U32>, S.Link(v, two, 17), S.Link(u, two, 17), Some{S.Doing(l, own)}, e17, l17), (place(own, u, v, two, e19, e12, pl), (ready, (rdy, Rd.ready(ready, S.Own.count(own), os, xs, hp, said, rd))))),
    (s2, (Ce.put.of(ss, l, s2), (zs, (mm, (shown2, (w, (S.Cpu{pc, fp, alt, sp, acc}, (St.After(d, bs), start)))))))))))))
