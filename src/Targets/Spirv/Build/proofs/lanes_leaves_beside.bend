# The call beside of a lane that works for an offer
# =================================================
#
# As ./lanes_beside_none.bend: the lane is in the frame of its last entry, on the way to the call beside, and the record id of this entry says neither a value (2) nor that there never will be one (3). The lane works for an offer (Lent: me, or as, is
# not 0). LEMMA leaves: then Beside is Leave (`run` of ./lanes_leaves_turn.bend), and the variables are the old ones, but for those of the walk. J is what the record says.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/words.bend as Wo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/exp.bend as Ex
import ../../Code/impl.bend as Cd
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_frame.bend as Fr
import ./lanes_note_run.bend as Nr
import ../../Machine/impl.bend as Ma
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps_proof.bend as Jp
import ./lanes_note_law.bend as Nl
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_popped.bend as Pd
import ../../Machine/proofs/words_board.bend as Wb
import ./lanes_beside.bend as Be
import ./lanes_pop_last.bend as Pl
import ./lanes_pop.bend as Po
import ./lanes_told.bend as Td
import ./lanes_topped.bend as Td2
import ./lanes_atop.bend as At
import ./lanes_now.bend as Nw
import ./lanes_beside_last.bend as La
import ./lanes_waiting.bend as Wt
import ./lanes_leaves_turn.bend as Lt
import ./lanes_beside_none.bend as Bn

def Js(+j: U32) -> Le.Sets():
  [Le.Known{G.J(), j}]

# the lane comes to Leave, with the frame g, gh of the call beside
def Comes(+vs: List<&2, U32>, +v: Mm.Buffers, +g: U32, +gh: U32, +j: U32) -> Data:
  Hp.Ex(List<&2, U32>, zs => Gc.And({Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Leave(), 0, 0, 0, zs, v) : R.End()}, Gc.And(J.Sets(vs, zs, Bn.Begin.vars()), Gc.And(S.Vars.has(zs, G.GL(), g), Gc.And(S.Vars.has(zs, G.GH(), gh), Gc.And(S.Vars.has(zs, G.J(), j), S.Vars.has(zs, G.Join(), 0)))))))

def opened(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat, +p: Nat, +ph: U32, +ws: List<&2, U32>, +w: U32, +z: U32,
  +room: Le.Room(vs), +h8: Gc.Le(1n+J.Offered(own, as), 8n), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), bk), +hrd: S.Vars.has(vs, G.Ready(), rd), +hme: S.Vars.has(vs, G.Me(), me), +has: S.Vars.has(vs, G.Aside(), aw), +ne: {U32.is_ne(U32.or(me, aw), 0) == True{} : Bool},
  +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +wt: J.Beside.Waits(rd, J.Offered(own, as)),
  +ko: J.Kept.one(La.Given(id, o, fs), notes, v), +fq: Wa.Fits16(p), +pg: Wa.Pages(v, p), +le: Nl.Long(b, p), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Offered(own, as))), +hp: S.Vars.has(vs, G.Phase(), ph), +nh: {U32.is_eq(ph, 3) == False{} : Bool},
  +l64: S.Link.is(v, two, Pd.At64(J.Offered(own, as)), S.Bytes(id)), +hsp: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}), +hw: {Me.Read(v, 1, Ls.At(Nl.Spot(b, J.Offered(own, as)))) == Some{w} : Maybe<&2, U32>}, +hz: {Me.Read(v, 1, U32.add(U32.shrn(w, 2n), 2)) == Some{z} : Maybe<&2, U32>},
  +walk: J.Runs(Be.Falls(4n), J.Walk.vars(vs, l, h, z), v, ws, v), +hc: S.Vars.has(ws, G.Came(), 1), +hg: S.Vars.has(ws, G.GL(), g), +hgh: S.Vars.has(ws, G.GH(), gh), +nz: {U32.is_eq(g, 0) == False{} : Bool}, +st: J.Sets(J.Walk.vars(vs, l, h, z), ws, Be.Walk.sets())) -> Comes(vs, v, g, gh, j):
  +a = J.Offered(own, as)
  +xs = {J.Walk.vars(vs, l, h, z) : List<&2, U32>}
  +rw = Be.room.sets(xs, ws, Be.Walk.sets(), Le.room.puts(Be.Us7(l, h, z), vs, room), st)
  +zs = {Le.Puts(Js(j), ws) : List<&2, U32>}
  +sz = T.sets.then(vs, xs, zs, Be.Start.vars(), List.append(&2, U32, Be.Walk.sets(), [G.J()]), Be.begun(vs, l, h, z), T.sets.then(xs, ws, zs, Be.Walk.sets(), [G.J()], st, (Js(j), ({==}, ({==}, {==})))))
  +f = Pd.fits(id, p, fq, Pd.reach(v, id, p, fq, pg, Wa.snd(Gc.Spots.has(notes, id, S.Record.words()), J.Reaches(v, 5n+id), ko)))
  +run = {Be.head(vs, v, ws, b, a, p, l, h, w, z, Me.Code.run(G.Leave(), 0, 0, 0, zs, v), room, fq, le, Nl.base(n, v, start, lim, b, old, r, y, hsp), he, hl, hh, hw, hz, walk,
    Lt.run(ws, v, two, a, id, g, bk, j, rd, me, aw, rw, h8, Be.kept(vs, ws, l, h, z, G.Rel(), Gr.U(Sl.Slice.links(two)), room, ({==}, {==}), st, hr), Be.kept(vs, ws, l, h, z, G.Ent(), Gr.U(1n+a), room, ({==}, {==}), st, he), hc, hg, ph, nh, Be.kept(vs, ws, l, h, z, G.Phase(), ph, room, ({==}, {==}), st, hp),
      Be.kept(vs, ws, l, h, z, G.Bank(), bk, room, ({==}, {==}), st, hbk), Be.kept(vs, ws, l, h, z, G.Ready(), rd, room, ({==}, {==}), st, hrd), Be.kept(vs, ws, l, h, z, G.Me(), me, room, ({==}, {==}), st, hme), Be.kept(vs, ws, l, h, z, G.Aside(), aw, room, ({==}, {==}), st, has), ne, nz, l64, f, jn, n2, n3, wt)) : {Me.Code.run(G.Beside(), 0, 0, 0, vs, v) == Me.Code.run(G.Leave(), 0, 0, 0, zs, v) : R.End()}}
  (zs, (run, (sz, (Le.knows(Js(j), ws, G.GL(), g, rw, {==}, hg), (Le.knows(Js(j), ws, G.GH(), gh, rw, {==}, hgh), (Le.knows(Js(j), ws, G.J(), j, rw, {==}, {==}), Le.knows(Js(j), ws, G.Join(), 0, rw, {==}, Be.left(vs, ws, l, h, z, room, st))))))))

# for any place of the lane
def Goal(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat, +base: Nat) -> Type:
  J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}, v) -> La.Reads(own, as, id, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, base, old, r, y}) -> J.Walks(vs, v, S.Space{start, lim, base, old, r, y}, J.Offered(own, as), l, h, g, gh) -> Comes(vs, v, g, gh, j)

def stood(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat,
  +room: Le.Room(vs), +h8: Gc.Le(1n+J.Offered(own, as), 8n), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), bk), +hrd: S.Vars.has(vs, G.Ready(), rd), +hme: S.Vars.has(vs, G.Me(), me), +has: S.Vars.has(vs, G.Aside(), aw), +ne: {U32.is_ne(U32.or(me, aw), 0) == True{} : Bool},
  +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +wt: J.Beside.Waits(rd, J.Offered(own, as)), +ko: J.Kept.one(La.Given(id, o, fs), notes, v), st: J.Stands(lane, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}, v), tr: La.Reads(own, as, id, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b), old, r, y}), wk: J.Walks(vs, v, S.Space{start, lim, Nat.add(960n, b), old, r, y}, J.Offered(own, as), l, h, g, gh)) -> Comes(vs, v, g, gh, j):
  (_, (_, (+p, (+fq, (+pg, +le))))) = st
  (+ph, (_, (_, ((+hr, (_, (+he, _))), ((+hp, (_, (+nh, _))), ((_, (_, (_, +l64))), (_, (+hsp, _)))))))) = tr
  (+w, (+z, (+hw, (+hz, (+ws, (+walk, (+hc, (+hg, (+hgh, (+nz, +se)))))))))) = wk
  opened(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, p, ph, ws, w, z, room, h8, hl, hh, hbk, hrd, hme, has, ne, jn, n2, n3, wt, ko, fq, pg, le, hr, he, hp, nh, l64, hsp, hw, hz, walk, hc, hg, hgh, nz, se)

def from(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat,
  +room: Le.Room(vs), +h8: Gc.Le(1n+J.Offered(own, as), 8n), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), bk), +hrd: S.Vars.has(vs, G.Ready(), rd), +hme: S.Vars.has(vs, G.Me(), me), +has: S.Vars.has(vs, G.Aside(), aw), +ne: {U32.is_ne(U32.or(me, aw), 0) == True{} : Bool},
  +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +wt: J.Beside.Waits(rd, J.Offered(own, as)), +ko: J.Kept.one(La.Given(id, o, fs), notes, v)) -> Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, Nat.add(960n, b)):
  st => tr => wk => stood(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, b, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, room, h8, hl, hh, hbk, hrd, hme, has, ne, jn, n2, n3, wt, ko, st, tr, wk)

def moved(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat,
  +room: Le.Room(vs), +h8: Gc.Le(1n+J.Offered(own, as), 8n), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), bk), +hrd: S.Vars.has(vs, G.Ready(), rd), +hme: S.Vars.has(vs, G.Me(), me), +has: S.Vars.has(vs, G.Aside(), aw), +ne: {U32.is_ne(U32.or(me, aw), 0) == True{} : Bool},
  +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +wt: J.Beside.Waits(rd, J.Offered(own, as)), +ko: J.Kept.one(La.Given(id, o, fs), notes, v), +base: Nat, le: Gc.Le(960n, base)) -> Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, base):
  %K.le.sub(960n, base, le) : Goal(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, _)
  from(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, Nat.sub(base, 960n), old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, room, h8, hl, hh, hbk, hrd, hme, has, ne, jn, n2, n3, wt, ko)

# LEMMA
def leaves(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +vs: List<&2, U32>, +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, cs: S.Cells, s: S.Space, +l: U32, +h: U32, +g: U32, +gh: U32, +bk: U32, +j: U32, +rd: U32, +me: U32, +aw: U32, +lane: Nat,
  +room: Le.Room(vs), +h8: Gc.Le(1n+J.Offered(own, as), 8n), +hl: S.Vars.has(vs, G.KL(), l), +hh: S.Vars.has(vs, G.KH(), h), +hbk: S.Vars.has(vs, G.Bank(), bk), +hrd: S.Vars.has(vs, G.Ready(), rd), +hme: S.Vars.has(vs, G.Me(), me), +has: S.Vars.has(vs, G.Aside(), aw), +ne: {U32.is_ne(U32.or(me, aw), 0) == True{} : Bool},
  +jn: S.Note.is(v, id, U32.add(2, bk), j), +n2: {U32.is_eq(j, 2) == False{} : Bool}, +n3: {U32.is_eq(j, 3) == False{} : Bool}, +wt: J.Beside.Waits(rd, J.Offered(own, as)), kp: J.Kept.in(List.append(&2, S.Entry, as, [La.Given(id, o, fs)]), cs, v), st: J.Stands(lane, cs, s, v), tr: La.Reads(own, as, id, vs, v, n, ms, two, cs, s), wk: J.Walks(vs, v, s, J.Offered(own, as), l, h, g, gh)) -> Comes(vs, v, g, gh, j):
  match cs s kp st tr wk:
    case S.Cells{+m, +shown, +notes, +ss} S.Space{+start, +lim, +base, +old, +r, +y} +kp0 +st0 tr0 wk0:
      moved(own, as, id, o, fs, vs, v, n, ms, two, m, shown, notes, ss, start, lim, old, r, y, l, h, g, gh, bk, j, rd, me, aw, lane, room, h8, hl, hh, hbk, hrd, hme, has, ne, jn, n2, n3, wt, Pd.kept.last(as, La.Given(id, o, fs), notes, v, kp0), base, K.le.trans(960n, U32.to_nat(1024), base, {==}, Nl.start.of(lane, m, shown, notes, ss, start, lim, base, old, r, y, v, st0)))(st0)(tr0)(wk0)
