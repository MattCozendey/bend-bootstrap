# The way into a stop: the state of the lanes
# ===========================================
#
# The first lane is at a call, in the state of lanes_now.bend, and stops the others. The clauses of this state, by their names, give all that `enter` of lanes_halt_enter.bend takes. So Halt goes on to the collection, on the buffers of a
# stop at this call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Cd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/halt_text.bend as Y
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_now.bend as N
import ./lanes_ground_turn.bend as Gt
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_ground.bend as E
import ./lanes_ground_start.bend as Es
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_run.bend as Hr
import ./lanes_halt_same.bend as Hx
import ./lanes_halt_regs.bend as Hr0
import ./lanes_halt_plan.bend as Hp0
import ./lanes_halt_means.bend as Hd
import ./lanes_halt_ground.bend as Hg
import ./lanes_halt_second.bend as Hz
import ./lanes_halt_next.bend as Hy
import ./lanes_halt_enter.bend as He
import ./lanes_halt_mid.bend as Hm1
import ./lanes_halt_after.bend as Af
import ./lanes_halt_between.bend as Hb
import ./lanes_halt_again.bend as Hg0
import ./lanes_halt_text.bend as Ht
import ./lanes_halt_join.bend as Hj
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_memory.bend as Hm
import ./lanes_halt_trees.bend as T
import ./lanes_make_places.bend as Mp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# What is known
# -------------

# the clauses of the state that a stop needs, on the slice bu of the first lane: its cells, the checkpoint of the call d, the pages, the pieces and what it has heard of them; and the clauses of N.Call.at for the call k with the words ws, which is
# where the lane is. xs: the frames that it watches
def Here(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32) -> Data:
  Gc.And(Gc.And(S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), Gc.And(N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), Gc.And(N.Spaces.pages(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), N.Root.limits(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, fx, Some{d})))),
    Gc.And(Gc.And(N.Check.now(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bu, mo, Some{d}), Gc.And(N.Class.now(bu, two), Gc.And(N.Pieces.are(bu, two, mo, p, n1, c, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), Ht.Hears(bu, two, mo, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, c)))),
      Gc.And(Gc.And(S.Space.at(nn, bu, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Gc.And(N.Highs.zero(bu), Gc.And(S.Arrays.at(0n, nn, bu, m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), Ah.Flats(m, N.Pages.most())))),
        Gc.And(S.Holds.all(m, S.Lay{new, olds}, ks, Ss.Call.trees(k), ws), N.Halted.watched(k, N.Call.word(k, ws), xs, m, ks, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))))))

# what the layout of the tuning has
def Laid(+y: Rt.Layout) -> Data:
  Gc.And(Gc.Layout.fine(y), Gc.And(Hd.Lays(y), Gc.And({Rt.Layout.spare(y) == 64n : Nat}, Gc.Le(Nat.add(4n, S.Watch.words()), Rt.Layout.start(y)))))

# THE STATEMENT, as Enters of lanes_halt_enter.bend
def Halts(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, +q: Hr.Vals, +vs: List<&2, U32>, +n: U32, +pc: U32, +wi: U32) -> Data:
  Hp.Ex(Nat, b => Hp.Ex(Mm.Buffers, cs => Gc.And(Hr.Done(q, vs, bu, two, n, 0, mo, pc, wi, cs), He.Stopped(y, b, base, ks, new, olds, N.Prog{bk, nn, y, tp, two, ms}, fx, k, d, ws, m, cs))))

# The registers
# -------------

# where the old cells begin is in the memory
def from.near(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +ne: Mn.Near(end), +te: Gc.Le(top, end), h: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Mn.Near(Gc.Wd.place(from))):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+e, Tuple{_, +ag}}, _}}}}}}:
      (e, Hn.near.up(Gc.Wd.place(from), end, K.le.trans(Gc.Wd.place(from), top, end, Hg0.aged.place(olds, od, top, Gc.Wd.place(from), ag), te), ne))
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+e, Tuple{_, +ag}}, Tuple{+hl, Tuple{+le, _}}}}}}}}}:
      (e, Hn.near.up(Gc.Wd.place(from), end, K.le.trans(Gc.Wd.place(from), hp, end, Hg0.aged.place(olds, od, hp, Gc.Wd.place(from), ag), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, hl, le)), ne))

def from.high(+nn: Lr.Nums, +bu: Mm.Buffers, +from: Nt.Wd, +to: Nt.Wd, +hp: Nat, +l: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, h: Ls.Words(Gc.Regs.words(Gc.Regs{hp, l, from, to, top, full, end, next}), nn, bu, 0, 8n), g: Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Mn.Near(Gc.Wd.place(from)))) -> {Me.Read(bu, 0, 21) == Some{0} : Maybe<&2, U32>}:
  (_, (_, (+w, _))) = h
  (+e, +ne) = g
  Mp.high(nn, Gc.Wd.place(from), bu, 10n, ne, (%e : Ls.Has(nn, _, bu, 0, 10n); w))

def regs(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +nn: Lr.Nums, +bu: Mm.Buffers, +ne: Mn.Near(end), +te: Gc.Le(top, end), +fi: S.Space.fit(y, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), +at: S.Space.at(nn, bu, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), hi: N.Highs.zero(bu)) -> Hr0.Regs.before(nn, bu, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds):
  (at, (from.high(nn, bu, from, to, hp, l, top, full, end, next, L.fst(Ls.Words(Gc.Regs.words(Gc.Regs{hp, l, from, to, top, full, end, next}), nn, bu, 0, 8n), Gc.And(Ls.Has(nn, Nt.Wd.adr{start}, bu, 0, 20n), Gc.And(Ls.Has(nn, Nt.Wd.adr{od}, bu, 0, 21n), Gc.And(Ls.Has(nn, Nt.Wd.num{0n}, bu, 0, 22n), Gc.And(Ls.Has(nn, Nt.Wd.adr{lim}, bu, 0, 25n), Ls.Has(nn, Nt.Wd.adr{base}, bu, 0, 27n))))), at), from.near(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, ne, te, fi)), hi))

# What the lane has heard, by the class that its slice has
# --------------------------------------------------------

# many: the word with the number of the pieces. In a mode without pieces it counts for nothing
def Hear(+bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +c0: U32, +many: U32, +used: U32, +aw: U32) -> Data:
  Hp.Ex(List<&2, Nat>, us => Gc.And(Hq.Pieces.used(us, rest, notes, p, c0, 0n), Hn.Told(U32.is_eq(mo, G.Mode.many()), us, many, c0, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c0)), used))))

def hear.move(+bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +ce: S.Cells, +p: U32, +n1: U32, +c: U32, +c0: U32, +many: U32, +used: U32, +aw: U32, +lm: S.Link.is(bu, two, G.At.many(), many), +lc: S.Link.is(bu, two, G.At.class(), c0), pa: N.Pieces.are(bu, two, mo, p, n1, c, ce), +us: List<&2, Nat>, +pu: Hq.Pieces.used(us, rest, notes, p, c, 0n), +to: Hn.Told(U32.is_eq(mo, G.Mode.many()), us, n1, c, Me.Pick(aw, U32.mul(n1, Pt.Piece.of(c)), used))) -> Hear(bu, two, mo, rest, notes, p, c0, many, used, aw):
  match pa:
    case Inl{Tuple{_, Tuple{_, Tuple{+k1, Tuple{+k2, _}}}}}:
      +e1 = {Hg0.link.same(bu, two, G.At.many(), n1, many, k1, lm) : {n1 == many : U32}}
      +e2 = {Hg0.link.same(bu, two, G.At.class(), c, c0, k2, lc) : {c == c0 : U32}}
      (us, ((%e2 : Hq.Pieces.used(us, rest, notes, p, _, 0n); pu), (%e1 : Hn.Told(U32.is_eq(mo, G.Mode.many()), us, _, c0, Me.Pick(aw, U32.mul(_, Pt.Piece.of(c0)), used)); %e2 : Hn.Told(U32.is_eq(mo, G.Mode.many()), us, n1, _, Me.Pick(aw, U32.mul(n1, Pt.Piece.of(_)), used)); to)))
    case Inr{Tuple{+no, _}}:
      (Nil{}, (Unit{}, (%Equal.sym(Bool, U32.is_eq(mo, G.Mode.many()), False{}, no) : Hn.Told(_, Nil{}, many, c0, Me.Pick(aw, U32.mul(many, Pt.Piece.of(c0)), used)); {==})))

def hear(+bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +ce: S.Cells, +p: U32, +n1: U32, +c: U32, +c0: U32, +many: U32, +ud: U32, +aw: U32, +lm: S.Link.is(bu, two, G.At.many(), many), +lc: S.Link.is(bu, two, G.At.class(), c0), +lu: S.Link.is(bu, two, G.At.used(), ud), +la: S.Link.is(bu, two, G.At.away.now(), aw), +pa: N.Pieces.are(bu, two, mo, p, n1, c, ce),
  h: Hp.Ex(List<&2, Nat>, us => Hp.Ex(U32, used => Hp.Ex(U32, a1 => Ht.Heard(bu, two, mo, rest, notes, p, n1, c, us, used, a1))))) -> Hear(bu, two, mo, rest, notes, p, c0, many, ud, aw):
  (+us, (+used, (+a1, (+k1, (+k2, (+pu, +to)))))) = h
  +e1 = {Hg0.link.same(bu, two, G.At.used(), used, ud, k1, lu) : {used == ud : U32}}
  +e2 = {Hg0.link.same(bu, two, G.At.away.now(), a1, aw, k2, la) : {a1 == aw : U32}}
  hear.move(bu, two, mo, rest, notes, ce, p, n1, c, c0, many, ud, aw, lm, lc, pa, us, pu, (%e1 : Hn.Told(U32.is_eq(mo, G.Mode.many()), us, n1, c, Me.Pick(aw, U32.mul(n1, Pt.Piece.of(c)), _)); %e2 : Hn.Told(U32.is_eq(mo, G.Mode.many()), us, n1, c, Me.Pick(_, U32.mul(n1, Pt.Piece.of(c)), used)); to))

# What Halt reads
# ---------------

# the words of the slice that matter, by the values that Halt reads
def Links(q: Hr.Vals, +bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +b: Nat, +hn: Nat, +c0: U32) -> Data:
  match q:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st}:
      Gc.And(Gc.And({la == 0 : U32}, {gd == S.Bytes(b) : U32}), Gc.And(Gc.And({ho == S.Bytes(hn) : U32}, {cl == c0 : U32}), Hear(bu, two, mo, rest, notes, p, c0, many, ud, aw)))

def links(q: Hr.Vals, +bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +ce: S.Cells, +p: U32, +n1: U32, +c: U32, +b: Nat, +hn: Nat, +c0: U32, +al: V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bu), +l0: S.Link.is(bu, two, G.At.last(), 0), +lg: S.Link.is(bu, two, G.At.ground(), S.Bytes(b)), +lh: S.Link.is(bu, two, G.At.hole(), S.Bytes(hn)), +lc: S.Link.is(bu, two, G.At.class(), c0), +pa: N.Pieces.are(bu, two, mo, p, n1, c, ce),
  h: Hp.Ex(List<&2, Nat>, us => Hp.Ex(U32, used => Hp.Ex(U32, a1 => Ht.Heard(bu, two, mo, rest, notes, p, n1, c, us, used, a1))))) -> Links(q, bu, two, mo, rest, notes, p, b, hn, c0):
  match q al:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +a0:
      +ps = {Y.Words(la, gd, ho, many, ud, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st) : V.Cells()}
      ((Hg0.link.same(bu, two, G.At.last(), la, 0, Hx.link.find(ps, bu, two, 127n, la, a0, {==}), l0), Hg0.link.same(bu, two, G.At.ground(), gd, S.Bytes(b), Hx.link.find(ps, bu, two, 124n, gd, a0, {==}), lg)),
        ((Hg0.link.same(bu, two, G.At.hole(), ho, S.Bytes(hn), Hx.link.find(ps, bu, two, 125n, ho, a0, {==}), lh), Hg0.link.same(bu, two, G.At.class(), cl, c0, Hx.link.find(ps, bu, two, 100n, cl, a0, {==}), lc)),
          hear(bu, two, mo, rest, notes, ce, p, n1, c, c0, many, ud, aw, Hx.link.find(ps, bu, two, 55n, many, a0, {==}), lc, Hx.link.find(ps, bu, two, 80n, ud, a0, {==}), Hx.link.find(ps, bu, two, 84n, aw, a0, {==}), pa, h)))

# they are those of the way in, for some pages us of the pieces
def Read(+q: Hr.Vals, +rest: Lanes(), +notes: Spots(), +p: U32, +mo: U32, +pc: U32, +b: Nat, +hn: Nat, +c0: U32) -> Data:
  Hp.Ex(List<&2, Nat>, us => Gc.And(Hq.Pieces.used(us, rest, notes, p, c0, 0n), He.Reads(q, mo, pc, b, hn, us, c0)))

def reads(q: Hr.Vals, +bu: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +pc: U32, +b: Nat, +hn: Nat, +c0: U32, +hc: Mn.Class(c0), +pe: {pc == Pt.Piece.of(c0) : U32}, +nz: {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}, h: Links(q, bu, two, mo, rest, notes, p, b, hn, c0)) -> Read(q, rest, notes, p, mo, pc, b, hn, c0):
  match q h:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} Tuple{Tuple{+e0, +eg}, Tuple{Tuple{+eh, +ec}, Tuple{+us, Tuple{+pu, +to}}}}:
      (us, (pu, ((eg, (%Equal.sym(U32, gd, S.Bytes(b), eg) : {U32.is_ne(_, 0) == True{} : Bool}; Equal.cong(Bool, Bool, t => Bool.not(t), U32.is_eq(S.Bytes(b), 0), False{}, nz))), (eh, ((ec, pe), (hc, (to, (%Equal.sym(U32, la, 0, e0) : {U32.is_eq(_, 1) == False{} : Bool}; {==}))))))))

# All together
# ------------

# the words of the class are before the end of the nursery
def room.nursery(+y: Rt.Layout, +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +two: Nat, +bu: Mm.Buffers, +d: Ss.Call, +b: Nat, +c0: U32, +lc: S.Link.is(bu, two, G.At.class(), c0), h: N.Root.room(Some{d}, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, two, bu, b)) -> Gc.Le(Nat.add(N.Nursery.words(c0), b), Nat.add(Rt.Layout.spare(y), lim)):
  (+c1, (+l1, +le)) = h
  %Hg0.link.same(bu, two, G.At.class(), c1, c0, l1, lc) : Gc.Le(Nat.add(N.Nursery.words(_), b), Nat.add(Rt.Layout.spare(y), lim))
  le

def ground.link(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, +b: Nat, h: E.Held(N.Prog{bk, nn, y, tp, two, ms}, fx, m, bu, d, b)) -> Gc.And(S.Link.is(bu, two, G.At.ground(), S.Bytes(b)), {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}):
  (_, (_, (_, (_, ((t0, _), _))))) = h
  t0

def fits.first(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +s: S.Space, +rest: Lanes(), h: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, s}, rest}})) -> S.Space.fit(y, s):
  ((f, _), _) = h
  f

# with the class c0 and the numbers b and hn of the checkpoint
def with.class(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, +q: Hr.Vals, +vs: List<&2, U32>, +n: U32, +pc: U32, +wi: U32, +b: Nat, +hn: Nat, +c0: U32, +la: Laid(y), +rr: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +ep: {pc == Pt.Piece.of(c0) : U32}, +lt: S.Yes(U32.is_lt(c0, 4)), tx: @+us: List<&2, Nat> -> Hq.Pieces.used(us, rest, notes, p, c0, 0n) -> Ht.Text(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c0, mo),
  +me: He.Memory(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, Nil{}, p, c0, k, ws, xs), +ma: He.Machine(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, Nil{}, p, c0, bk, nn, tp, ms, fx, k, d, ws, xs, two, bu), h: Read(q, rest, notes, p, mo, pc, b, hn, c0)) -> Halts(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, q, vs, n, pc, wi):
  (+fl, (+ly, (+es, _))) = la
  (+us, (+pu, +re)) = h
  (b, He.enter(q, vs, bu, two, n, mo, pc, wi, y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c0, bk, nn, tp, ms, fx, k, d, ws, xs, fl, ly, Hj.spare.fits(y, c0, es, lt), rr, re, Ht.before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c0, mo, tx(us)(pu)), me, ma))

def ends(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, h: N.Spaces.pages(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y)) -> Gc.And(Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), j), Gc.Le(j, N.Pages.most())))), Gc.Le(top, end)):
  (a, (b, _)) = h
  (a, b)

def counts(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, h: S.Arrays.at(0n, nn, bu, m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds))) -> Mn.Near(end):
  (_, g) = h
  Hb.end.near(bu, end, g)

# the numbers b and hn are those of the clauses
def with.check(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, +q: Hr.Vals, +vs: List<&2, U32>, +n: U32, +pc: U32, +wi: U32, +b: Nat, +hn: Nat, +c0: U32, +la: Laid(y), +rr: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +ep: {pc == Pt.Piece.of(c0) : U32}, +lc: S.Link.is(bu, two, G.At.class(), c0), +lt: S.Yes(U32.is_lt(c0, 4)),
  +fi: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +or: N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), +li: N.Root.limits(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, fx, Some{d}), +pa: N.Pieces.are(bu, two, mo, p, n1, c, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), +he: Ht.Hears(bu, two, mo, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, c), +at: S.Space.at(nn, bu, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), +hi: N.Highs.zero(bu), +ar: S.Arrays.at(0n, nn, bu, m, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)), +fa: Ah.Flats(m, N.Pages.most()), +ho: S.Holds.all(m, S.Lay{new, olds}, ks, Ss.Call.trees(k), ws), +wt: N.Halted.watched(k, N.Call.word(k, ws), xs, m, ks, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)),
  +ck: N.Check.at(N.Prog{bk, nn, y, tp, two, ms}, fx, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, bu, Some{d}, b), +lh: S.Link.is(bu, two, G.At.hole(), S.Bytes(hn)), +hh: Ht.Hole.is(hn, b, mo, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}), +ll: S.Link.is(bu, two, G.At.last(), 0), +rm: N.Root.room(Some{d}, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y, two, bu, b), +ne: Mn.Near(end),
  pg: Gc.And(Hp.Ex(Nat, j => Gc.And({end == Nat.mul(j, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), j), Gc.Le(j, N.Pages.most())))), Gc.Le(top, end)), ke: N.Check.kept(y, Some{d}, b, mo, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), gl: Gc.And(S.Link.is(bu, two, G.At.ground(), S.Bytes(b)), {U32.is_eq(S.Bytes(b), 0) == False{} : Bool})) -> Halts(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, q, vs, n, pc, wi):
  (_, (_, (_, +low))) = la
  (_, (_, (_, +al))) = rr
  (+eb, _) = li
  (+pp, +te) = pg
  ((+pa1, _), (+sd, (+cl, (+re, +ot)))) = ke
  (+lg, +nz) = gl
  +np = Gt.past.left(notes, S.Spaces.spans(rest, y), b, ot)
  +hc = {Mn.class(c0, lt) : Mn.Class(c0)}
  +nu = {room.nursery(y, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, two, bu, d, b, c0, lc, rm) : Gc.Le(Nat.add(N.Nursery.words(c0), b), Nat.add(Rt.Layout.spare(y), lim))}
  +ob = {T.check.room(bk, nn, y, tp, two, ms, fx, m, bu, Some{d}, b, ck) : Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b)}
  with.class(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, q, vs, n, pc, wi, b, hn, c0, la, rr, ep, lt, +us => +pu => (fi, (or, (eb, (pa1, (sd, (re, (np, (hh, (ob, (nu, (pu, (hc, (low, (ne, te)))))))))))))), ((ho, wt), (cl, (fa, pp))),
    (regs(y, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, nn, bu, ne, te, fits.first(y, m, ks, notes, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds), rest, fi), at, hi), (ar, ck)), reads(q, bu, two, mo, rest, notes, p, pc, b, hn, c0, hc, ep, nz, links(q, bu, two, mo, rest, notes, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}, p, n1, c, b, hn, c0, al, ll, lg, lh, lc, pa, he)))

def class.read(q: Hr.Vals, +bu: Mm.Buffers, +two: Nat, +al: V.All(Hr.Before(q), Ln.Areas(Ln.Halves(two)), 0, bu)) -> S.Link.is(bu, two, G.At.class(), Hx.Class(q)):
  match q al:
    case Hr.Vals{+la, +gd, +ho, +many, +ud, +fu, +aw, +ep, +md, +ec, +cl, +r24, +pg, +r16, +r18, +r20, +r22, +r26, +r23, +r27, +sa, +li, +ol, +ga, +sl, +st} +a0:
      Hx.link.find(Y.Words(la, gd, ho, many, ud, fu, aw, ep, md, ec, cl, r24, pg, r16, r18, r20, r22, r26, r23, r27, sa, li, ol, ga, sl, st), bu, two, 100n, cl, a0, {==})

# LEMMA: THE WAY INTO A STOP, FROM THE STATE. q: what Halt reads, vs: its variables; pc: the pages of a piece, as the class gives them. The lane may be in any mode with a checkpoint
def halts(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +bk: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +fx: Ss.Fix, +k: Ss.Call, +d: Ss.Call, +ws: Words(), +xs: List<&2, S.Noted>, +bu: Mm.Buffers, +mo: U32, +p: U32, +n1: U32, +c: U32, +q: Hr.Vals, +vs: List<&2, U32>, +n: U32, +pc: U32, +wi: U32, +la: Laid(y), +rr: Hr.Ready(q, vs, bu, two, n, 0, mo, pc, wi), +ep: {pc == Pt.Piece.of(Hx.Class(q)) : U32}, h: Here(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c)) -> Halts(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, q, vs, n, pc, wi):
  (_, (_, (_, +al))) = rr
  ((+fi, (+or, (+pg, +li))), (((+b, (+ck, (+ke, ((+hn, (+lh, +hh)), (+ll, (_, (+rm, _))))))), ((+c0, (+lc, +lt)), (+pa, +he))), ((+at, (+hi, (+ar, +fa))), (+ho, +wt)))) = h
  +e0 = {Hg0.link.same(bu, two, G.At.class(), Hx.Class(q), c0, class.read(q, bu, two, al), lc) : {Hx.Class(q) == c0 : U32}}
  with.check(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, q, vs, n, pc, wi, b, hn, c0, la, rr, (%e0 : {pc == Pt.Piece.of(_) : U32}; ep), lc, lt, fi, or, li, pa, he, at, hi, ar, fa, ho, wt, ck, lh, hh, ll, rm, counts(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, ar), ends(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, pg), ke, ground.link(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, bk, nn, tp, two, ms, fx, k, d, ws, xs, bu, mo, p, n1, c, b, E.held(N.Prog{bk, nn, y, tp, two, ms}, fx, m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, bu, d, b, ck)))
