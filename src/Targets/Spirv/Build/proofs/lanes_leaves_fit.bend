# What Leave asks, from the task that the lane tracks
# ===================================================
#
# The lane is at the call beside of its last entry (Reads of ./lanes_beside_last.bend), and came to Leave with the variables zs (Comes of ./lanes_leaves_beside.bend). Its memory has room for 24 words (Ready). LEMMA fit: then all that
# LEMMA code of ./lanes_leaves_code.bend asks is there.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/order.bend as Od
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/proofs/park_words.bend as Pw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Code/impl.bend as Cd
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas.bend as Ma
import ../../Machine/proofs/sure.bend as Su
import ../../Machine/proofs/leave_text.bend as Y
import ../../Machine/proofs/adopt_text.bend as X
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/exp.bend as Ex
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_steps.bend as T
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ar
import ./lanes_links.bend as Ln
import ./lanes_make_places.bend as Mp
import ./lanes_popped.bend as Pd
import ./lanes_note_law.bend as Nl
import ./lanes_beside.bend as Be
import ./lanes_beside_none.bend as Bn
import ./lanes_beside_last.bend as La
import ./lanes_places.bend as Pc
import ./lanes_leave.bend as Lv
import ./lanes_leaves_words.bend as Wo
import ./lanes_leaves_show.bend as Sh
import ./lanes_leaves_code.bend as Co

def Vals() -> Data:
  List<&2, U32>

# The registers
# -------------

# the register k of Native holds the address a
def adr.at(+n: Lr.Nums, +v: Mm.Buffers, +a: Nat, +k: Nat, h: Ls.Has(n, Nt.Wd.adr{a}, v, 0, k)) -> {Me.Read(v, 0, Ls.At(k)) == Some{S.Bytes(a)} : Maybe<&2, U32>}:
  (+lo, (_, ((_, (e, _)), (x, _)))) = h
  %Mp.low8(a) : {Me.Read(v, 0, Ls.At(k)) == Some{_} : Maybe<&2, U32>}
  %Equal.trans(U32, lo, Lr.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), e, Ex.number.k(n, Cd.Low8(a))) : {Me.Read(v, 0, Ls.At(k)) == Some{_} : Maybe<&2, U32>}
  x

def oct(+b: Nat) -> {Gr.U(Nat.mul(8n, Nat.add(960n, b))) == U32.add(Gr.U(Nat.mul(8n, b)), 7680) : U32}:
  %Equal.sym(Nat, Nat.mul(8n, Nat.add(960n, b)), Nat.double(Nat.double(Nat.double(Nat.add(960n, b)))), T.eight(Nat.add(960n, b))) : {Gr.U(_) == U32.add(Gr.U(Nat.mul(8n, b)), 7680) : U32}
  %Equal.sym(Nat, Nat.mul(8n, b), Nat.double(Nat.double(Nat.double(b))), T.eight(b)) : {Gr.U(Nat.double(Nat.double(Nat.double(Nat.add(960n, b))))) == U32.add(Gr.U(_), 7680) : U32}
  Gr.eq([b], [], Gr.G.n{Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Gr.G.k{7680}}, {==})

def end.at(+b: Nat) -> {Cd.Low8(Nat.add(960n, b)) == U32.add(S.Bytes(b), 7680) : U32}:
  Equal.trans(U32, Cd.Low8(Nat.add(960n, b)), S.Bytes(Nat.add(960n, b)), U32.add(S.Bytes(b), 7680), Mp.low8(Nat.add(960n, b)), oct(b))

def registers(+n: Lr.Nums, +v: Mm.Buffers, +start: Nat, +lim: Nat, +b: Nat, +old: Nat, +hp: Nat, +l: Nat, +f: Nt.Wd, +t: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +nx: Nt.Wd, +y: S.Lay, h: S.Space.at(n, v, S.Space{start, lim, Nat.add(960n, b), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y})) -> Lv.Registers(v, hp, b, S.Bytes(l)):
  ((w, (x, _)), (_, (_, (_, (_, z))))) = h
  (adr.at(n, v, hp, 8n, w), (adr.at(n, v, l, 9n, x), (%end.at(b) : {Me.Read(v, 0, G.Reg.base()) == Some{_} : Maybe<&2, U32>}; Nl.base.of(n, v, Nat.add(960n, b), z))))

# The numbers
# -----------

def ents.len(ws: Lv.Ones()) -> {List.length(&2, X.Ent, Lv.Ents(ws)) == List.length(&2, Lv.One, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{Lv.One{_, _, _, _}, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, X.Ent, Lv.Ents(rest)), List.length(&2, Lv.One, rest), ents.len(rest))

def last.num(+ws: Lv.Ones(), +c: Nat, +n: {List.length(&2, Lv.One, ws) == c : Nat}) -> {Gr.U(1n+c) == U32.inc(U32.from_nat(List.length(&2, X.Ent, Lv.Ents(ws)))) : U32}:
  %Equal.sym(Nat, List.length(&2, X.Ent, Lv.Ents(ws)), c, Equal.trans(Nat, List.length(&2, X.Ent, Lv.Ents(ws)), List.length(&2, Lv.One, ws), c, ents.len(ws), n)) : {Gr.U(1n+c) == U32.inc(U32.from_nat(_)) : U32}
  %Equal.sym(U32, U32.from_nat(c), Gr.U(c), N.u32.from(c)) : {Gr.U(1n+c) == U32.inc(_) : U32}
  Equal.sym(U32, U32.inc(Gr.U(c)), Gr.U(1n+c), Pc.inc(c))

# The variables behind the call beside
# ------------------------------------

def sized(+two: Nat, +v: Mm.Buffers, sm: Sw.Small(two), +s0: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}) -> Pw.Room(v, 0, Sl.Slice.size(two)):
  (f, g) = sm
  (Gr.U(Sl.Slice.size(two)), (s0, (Oi.u32.le_refl(Gr.U(Sl.Slice.size(two))), (Od.lt.le(Gr.U(Sl.Slice.size(two)), 1073741824, Fr.lt.pow30(Sl.Slice.size(two), g)), f))))

def here(+two: Nat, +vs: Vals(), +zs: Vals(), +v: Mm.Buffers, +room: Le.Room(vs), +sm: Sw.Small(two), +st: J.Sets(vs, zs, Bn.Begin.vars()), +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +s0: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, +s3: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}) -> Sh.Here(two, zs, v):
  (({==}, Be.room.sets(vs, zs, Bn.Begin.vars(), room, st)), ((Unit{}, (Bn.stays(vs, zs, G.Rel(), Gr.U(Sl.Slice.links(two)), room, {==}, st, hr), Unit{})), (sized(two, v, sm, s0), s3)))

# The entries
# -----------

# hp: where the free memory starts, b0: the watched frames, c: how many entries there are before the last one. l: the end of the nursery, e: the epoch
def Fits(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +zs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32) -> Data:
  Hp.Ex(U32, ph => Hp.Ex(U32, fl => Hp.Ex(U32, fh => Hp.Ex(Lv.Ones(), ws =>
    Gc.And(Co.Fit(zs, v, two, b, id, hp, b0, S.Bytes(l), g, gh, ph, fl, fh, e, ws), Gc.And(Wo.Like(Pc.Ones(own, as), ws), {List.length(&2, Lv.One, ws) == J.Offered(own, as) : Nat}))))))

def fits.two(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +zs: Vals(), +v: Mm.Buffers, +two: Nat, +b: Bool, +g: U32, +gh: U32, +hp: Nat, +b0: Nat, +l: Nat, +e: U32, +ph: U32, +ws: Lv.Ones(), +n: {List.length(&2, Lv.One, ws) == J.Offered(own, as) : Nat}, +lk: Wo.Like(Pc.Ones(own, as), ws), +h7: Gc.Le(J.Offered(own, as), 7n), +sm: Sw.Small(two), +fine: Ma.Areas.fine(Y.Areas(Ln.Halves(two), id, hp, b0)),
  +hs: Sh.Here(two, zs, v), +s0: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, +hb: S.Vars.has(zs, G.Bank(), Me.Bit(b)), +hg: S.Vars.has(zs, G.GL(), g), +hh: S.Vars.has(zs, G.GH(), gh), +he: S.Vars.has(zs, G.Ent(), Gr.U(1n+J.Offered(own, as))), +nf: {Y.Is.full(S.Bytes(l), hp) == False{} : Bool}, +ep: S.Link.is(v, two, G.At.epoch(), e), +rg: Lv.Registers(v, hp, b0, S.Bytes(l)),
  +en: Lv.Entries.at(ws, v, two, 0n), +fr: Lv.Frames.at(ws, v, 1n+b0), +l8: S.Link.is(v, two, Pd.At64(J.Offered(own, as)), S.Bytes(id)), +l9: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Offered(own, as)))), ph), +rd: Lv.Readable(v, id, 6, 7, 8), +f0: Lv.Free.at(v, hp), +f1: Lv.Free.at(v, 1n+hp), +fs: Lv.Frees.at(ws, v, 2n+hp),
  h: Lv.Free.at(v, Nat.add(J.Offered(own, as), 1n+b0))) -> Fits(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e):
  match h:
    case Tuple{Tuple{+fl, +x}, Tuple{+fh, +y}}:
      +c = J.Offered(own, as)
      +m = List.length(&2, Lv.One, ws)
      +nn = {Equal.sym(Nat, m, c, n) : {c == m : Nat}}
      (ph, (fl, (fh, (ws, (
        (((%nn : Gc.Le(_, 7n); h7), (sm, fine)), ((hs, s0), ((hb, (hg, (hh, (%last.num(ws, c, n) : S.Vars.has(zs, G.Ent(), _); he)))),
          ((nf, (ep, rg)), ((en, ((%nn : S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(_))), S.Bytes(id)); l8), (%nn : S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(_))), ph); l9))),
            ((fr, (%nn : Lv.Two.at(v, Nat.add(_, 1n+b0), fl, fh); (x, y))), (rd, ((K.p2.fst(Hp.Ex(U32, x => S.Note.is(v, hp, 0, x)), Hp.Ex(U32, x => S.Note.is(v, hp, 1, x)), f0), f1), fs)))))))),
        (lk, n))))))

# The memory reaches all that is read and written
# -----------------------------------------------

def far.entry(+c: Nat, +h7: Gc.Le(c, 7n), +hp: Nat, +t: Nat, +d: Nat, +hd: Gc.Le(d, 14n), +h: Gc.Le(Nat.add(24n, hp), t)) -> Gc.Le(Nat.add(d, 2n+hp), t):
  Li.lin([d, hp, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{14n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hd, (h, {==})))

def far.frame(+c: Nat, +h7: Gc.Le(c, 7n), +b0: Nat, +hp: Nat, +t: Nat, +hw: Gc.Le(Nat.add(960n, b0), hp), +h: Gc.Le(Nat.add(24n, hp), t)) -> Gc.Le(1n+Nat.add(c, 1n+b0), t):
  Li.lin([c, b0, hp, t], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.k{7n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{960n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{3n}, {==}, (h7, (hw, (h, {==}))))

# The places
# ----------

def over.of(+m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b0: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +yl: Rt.Layout, +hp: Nat, +of: Ap.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}), +hf: Ar.Free(yl, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, hp, 24n), +sta: Ar.Stands(yl, m, shown, notes, ss), st: Ar.Stands(yl, m, shown, notes, ss)) -> Gc.Le(Nat.add(960n, b0), hp):
  (_, (_, (+od, _))) = st
  %K.sub.add(960n, b0) : Gc.Le(Nat.add(960n, _), hp)
  Ar.watch.free.of(S.Space{start, lim, Nat.add(960n, b0), old, r, y}, yl, lane, hp, 24n, Ar.order.of(ss, yl, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, of, od), K.p2.fst(Gc.Le(4n, Ar.Watch(S.Space{start, lim, Nat.add(960n, b0), old, r, y})), Gc.Le(Nat.add(960n, Ar.Watch(S.Space{start, lim, Nat.add(960n, b0), old, r, y})), Ar.Top(ss)), Ar.front.known(yl, m, shown, notes, ss, sta, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, of, Ar.Watch(S.Space{start, lim, Nat.add(960n, b0), old, r, y}), 960n, Ar.watch.in(yl, S.Space{start, lim, Nat.add(960n, b0), old, r, y}))), hf)

def over(+m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b0: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +yl: Rt.Layout, +hp: Nat, +of: Ap.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}), +hf: Ar.Free(yl, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, hp, 24n), +sta: Ar.Stands(yl, m, shown, notes, ss)) -> Gc.Le(Nat.add(960n, b0), hp):
  over.of(m, shown, notes, ss, start, lim, b0, old, r, y, lane, yl, hp, of, hf, sta, sta)

def fine(+m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b0: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +lane: Nat, +yl: Rt.Layout, +hp: Nat, +two: Nat, +id: Nat, +sm: Sw.Small(two), +of: Ap.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}), +hi: Gc.Spots.has(notes, id, 6n), +hf: Ar.Free(yl, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, hp, 24n), +sta: Ar.Stands(yl, m, shown, notes, ss)) -> Ma.Areas.fine(Y.Areas(Ln.Halves(two), id, hp, b0)):
  %K.sub.add(960n, b0) : Ma.Areas.fine(Y.Areas(Ln.Halves(two), id, hp, _))
  Ar.leave.fine(yl, m, shown, notes, ss, sta, two, sm, lane, S.Space{start, lim, Nat.add(960n, b0), old, r, y}, of, id, hp, hi, hf)

# LEMMA
# -----

def fit.ones(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +zs: Vals(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Bool, +g: U32, +gh: U32, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b0: Nat, +old: Nat, +hp: Nat, +l: Nat, +f: Nt.Wd, +t: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +nx: Nt.Wd, +y: S.Lay, +lane: Nat, +e: U32, +q: Nat, +yl: Rt.Layout, +room: Le.Room(vs), +st: J.Sets(vs, zs, Bn.Begin.vars()), +hg: S.Vars.has(zs, G.GL(), g), +hh: S.Vars.has(zs, G.GH(), gh), +hb: S.Vars.has(vs, G.Bank(), Me.Bit(b)), +sm: Sw.Small(two), +s0: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, +s3: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ep: S.Link.is(v, two, G.At.epoch(), e), +h7: Gc.Le(J.Offered(own, as), 7n), +nf: {Y.Is.full(S.Bytes(l), hp) == False{} : Bool}, +sta: Ar.Stands(yl, m, shown, notes, ss), +of: Ap.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b0), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y}), +hi: Gc.Spots.has(notes, id, 6n), +hf: Ar.Free(yl, S.Space{start, lim, Nat.add(960n, b0), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y}, hp, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hq: Gc.Le(Nat.add(24n, hp), Wo.Total(q)), +hid: Gc.Le(Nat.add(6n, id), Wo.Total(q)),
  +ph: U32, +hr: S.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two))), +he: S.Vars.has(vs, G.Ent(), Gr.U(1n+J.Offered(own, as))), +l8: S.Link.is(v, two, Pd.At64(J.Offered(own, as)), S.Bytes(id)), +l9: S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(J.Offered(own, as)))), ph), +rg: Lv.Registers(v, hp, b0, S.Bytes(l)), +hw: Gc.Le(Nat.add(960n, b0), hp),
  k: Wo.Given(Pc.Ones(own, as), v, two, 0n, 1n+b0)) -> Fits(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e):
  match k:
    case Tuple{+ws, Tuple{Tuple{+lk, +ln}, Tuple{+en, +fr}}}:
      +c = J.Offered(own, as)
      +tt = Wo.Total(q)
      +n0 = {Equal.trans(Nat, List.length(&2, Lv.One, ws), List.length(&2, Lv.One, Pc.Ones(own, as)), c, ln, Pc.count(own, as)) : {List.length(&2, Lv.One, ws) == J.Offered(own, as) : Nat}}
      fits.two(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e, ph, ws, n0, lk, h7, sm, fine(m, shown, notes, ss, start, lim, b0, old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y, lane, yl, hp, two, id, sm, of, hi, hf, sta), here(two, vs, zs, v, room, sm, st, hr, s0, s3), s0,
        Bn.stays(vs, zs, G.Bank(), Me.Bit(b), room, {==}, st, hb), hg, hh, Bn.stays(vs, zs, G.Ent(), Gr.U(1n+c), room, {==}, st, he), nf, ep, rg, en, fr, l8, l9, Wo.flags(v, q, fq, pg, id, hid),
        Wo.two(v, q, fq, pg, hp, K.le.trans(1n+hp, Nat.add(24n, hp), tt, K.le.right(23n, 1n+hp), hq)), Wo.two(v, q, fq, pg, 1n+hp, K.le.trans(2n+hp, Nat.add(24n, hp), tt, K.le.right(22n, 2n+hp), hq)),
        Wo.frees(ws, v, q, fq, pg, 2n+hp, (%Equal.sym(Nat, List.length(&2, Lv.One, ws), c, n0) : Gc.Le(Nat.add(Nat.double(_), 2n+hp), tt); far.entry(c, h7, hp, tt, Nat.double(c), K.double.le(c, 7n, h7), hq))),
        Wo.two(v, q, fq, pg, Nat.add(c, 1n+b0), far.frame(c, h7, b0, hp, tt, hw, hq)))

def fit(+own: Maybe<&2, S.Own>, +as: List<&2, S.Entry>, +id: Nat, +vs: Vals(), +zs: Vals(), +v: Mm.Buffers, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +b: Bool, +g: U32, +gh: U32, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +b0: Nat, +old: Nat, +hp: Nat, +l: Nat, +f: Nt.Wd, +t: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +nx: Nt.Wd, +y: S.Lay, +lane: Nat, +e: U32, +q: Nat, +yl: Rt.Layout, +room: Le.Room(vs), +st: J.Sets(vs, zs, Bn.Begin.vars()), +hg: S.Vars.has(zs, G.GL(), g), +hh: S.Vars.has(zs, G.GH(), gh), +hb: S.Vars.has(vs, G.Bank(), Me.Bit(b)), +sm: Sw.Small(two), +s0: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, +s3: {Me.Read(v, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ep: S.Link.is(v, two, G.At.epoch(), e), +h7: Gc.Le(J.Offered(own, as), 7n), +nf: {Y.Is.full(S.Bytes(l), hp) == False{} : Bool}, +sta: Ar.Stands(yl, m, shown, notes, ss), +of: Ap.Of(ss, lane, S.Space{start, lim, Nat.add(960n, b0), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y}), +hi: Gc.Spots.has(notes, id, 6n), +hf: Ar.Free(yl, S.Space{start, lim, Nat.add(960n, b0), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y}, hp, 24n), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +hq: Gc.Le(Nat.add(24n, hp), Wo.Total(q)), +hid: Gc.Le(Nat.add(6n, id), Wo.Total(q)),
  tr: La.Reads(own, as, id, vs, v, n, ms, two, S.Cells{m, shown, notes, ss}, S.Space{start, lim, Nat.add(960n, b0), old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y})) -> Fits(own, as, id, zs, v, two, b, g, gh, hp, b0, l, e):
  match tr:
    case Tuple{+ph, Tuple{_, Tuple{_, Tuple{Tuple{+hr, Tuple{_, Tuple{+he, _}}}, Tuple{Tuple{_, Tuple{+l9, _}}, Tuple{Tuple{_, Tuple{+oa, Tuple{+ofs, +l8}}}, Tuple{_, Tuple{+sp, _}}}}}}}}:
      +c = J.Offered(own, as)
      +tt = Wo.Total(q)
      +hw = {over(m, shown, notes, ss, start, lim, b0, old, Gc.Regs{hp, l, f, t, top, full, end, nx}, y, lane, yl, hp, of, hf, sta) : Gc.Le(Nat.add(960n, b0), hp)}
      fit.ones(own, as, id, vs, zs, v, n, ms, two, b, g, gh, m, shown, notes, ss, start, lim, b0, old, hp, l, f, t, top, full, end, nx, y, lane, e, q, yl, room, st, hg, hh, hb, sm, s0, s3, ep, h7, nf, sta, of, hi, hf, fq, pg, hq, hid, ph, hr, he, l8, l9, registers(n, v, start, lim, b0, old, hp, l, f, t, top, full, end, nx, y, sp), hw,
        Wo.ones(Pc.Ones(own, as), v, two, q, fq, pg, 0n, 1n+b0, Pc.all(own, as, v, two, oa, ofs), (%Equal.sym(Nat, List.length(&2, Lv.One, Pc.Ones(own, as)), c, Pc.count(own, as)) : Gc.Le(Nat.add(_, 1n+b0), tt); K.le.trans(Nat.add(c, 1n+b0), 1n+Nat.add(c, 1n+b0), tt, K.le.right(1n, Nat.add(c, 1n+b0)), far.frame(c, h7, b0, hp, tt, hw, hq)))))
