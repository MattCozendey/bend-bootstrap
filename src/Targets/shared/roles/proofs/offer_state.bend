# roles: the state of a main after an offer
# =========================================
#
# The message of the offer is in the memory (offer_after.bend). Here is that Sa.Main.rests holds then for the new talk: the offer has the next
# ticket, its slot is open, and Reg.next has the call that goes on.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/done_slot.bend as Dl
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../main.bend as Ma
import ./closed.bend as Cl
import ./mark.bend as Mk
import ./block_spec.bend as Bs
import ./field_spec.bend as S
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./slots_free.bend as Fe
import ./offer_levels.bend as Lv
import ./offer_open.bend as Op
import ./offer_slot.bend as Ot
import ./offer_say.bend as Os
import ./offer_sums.bend as Om
import ./pack_words.bend as Pd
import ./talk_held.bend as Th
import ./talk_slots.bend as Tl
import ./talk_offer.bend as To
import ./state.bend as Sa
import ./keep_state.bend as Ks
import ./off_state.bend as Of
import ./call_frames.bend as Cf

# The memory
# ----------

# the memory after the slot, the block and the message, before the low words
def Said(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat) -> T.Mem():
  S.Mem.with(bs, Ot.Slots(j, m, a, c, xs, t), p)

# w0: the place of the message
def Final(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +w0: Nt.Wd) -> T.Mem():
  Nt.Wds.set(Nt.Wds.set(Nt.Wds.set(Said(m, p, bs, j, a, c, xs, t), 26n, Nt.Wd.num{1n+t}), 30n, Nt.Wd.num{1n}), 0n, w0)

def low.out(+a: Nat, +c: Nat, +i: Nat, +la: Gc.Le(39n, a), +hi: Gc.Le(1n+i, 39n), +ne: {Nat.is_eq(31n, i) == False{} : Bool}) -> Fe.Out(i, a, c):
  +ia = {K.le.trans(1n+i, 39n, a, hi, la) : Gc.Le(1n+i, a)}
  (ne, (Inl{ia}, Inl{K.le.trans(1n+i, a, Nat.add(a, c), ia, K.le.add(a, c))}))

# a low word that none of them writes
def final.get(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +w0: Nt.Wd, +i: Nat, +la: Gc.Le(39n, a), +lp: Gc.Le(39n, p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)),
  +li: Gc.Le(1n+i, 39n), +n31: {Nat.is_eq(31n, i) == False{} : Bool}, +n26: {Nat.is_eq(26n, i) == False{} : Bool}, +n30: {Nat.is_eq(30n, i) == False{} : Bool}, +n0: {Nat.is_eq(0n, i) == False{} : Bool}) -> {Nt.Mem.get(Final(m, p, bs, j, a, c, xs, t, w0), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +m1 = Ot.Slots(j, m, a, c, xs, t)
  +m2 = Said(m, p, bs, j, a, c, xs, t)
  +m3 = {Nt.Wds.set(m2, 26n, Nt.Wd.num{1n+t}) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 30n, Nt.Wd.num{1n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m4, 0n, w0), i), Nt.Mem.get(m4, i), Nt.Mem.get(m, i), Me.get.other(m4, 0n, i, w0, n0),
    Equal.trans(Nt.Wd, Nt.Mem.get(m4, i), Nt.Mem.get(m3, i), Nt.Mem.get(m, i), Me.get.other(m3, 30n, i, Nt.Wd.num{1n}, n30),
      Equal.trans(Nt.Wd, Nt.Mem.get(m3, i), Nt.Mem.get(m2, i), Nt.Mem.get(m, i), Me.get.other(m2, 26n, i, Nt.Wd.num{1n+t}, n26),
        Equal.trans(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Ot.below.get(p, m1, m2, i, K.le.trans(1n+i, 39n, p, li, lp), Pd.put.below(Nt.Bytes.words(bs), m1, p, p, K.le.refl(p))),
          Fe.put.same(j, m, a, c, T.Len(xs), Nat.mul(2n, t), Ot.Open(), i, hi, far, low.out(a, c, i, la, li, n31))))))

def final.tick(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +w0: Nt.Wd) -> {Nt.Mem.get(Final(m, p, bs, j, a, c, xs, t, w0), 26n) == Nt.Wd.num{1n+t} : Nt.Wd}:
  +m2 = Said(m, p, bs, j, a, c, xs, t)
  +m3 = {Nt.Wds.set(m2, 26n, Nt.Wd.num{1n+t}) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 30n, Nt.Wd.num{1n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m4, 0n, w0), 26n), Nt.Mem.get(m4, 26n), Nt.Wd.num{1n+t}, Me.get.other(m4, 0n, 26n, w0, {==}),
    Equal.trans(Nt.Wd, Nt.Mem.get(m4, 26n), Nt.Mem.get(m3, 26n), Nt.Wd.num{1n+t}, Me.get.other(m3, 30n, 26n, Nt.Wd.num{1n}, {==}), Me.get.same(m2, 26n, Nt.Wd.num{1n+t})))

def final.rest(+m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +w0: Nt.Wd) -> {Nt.Mem.get(Final(m, p, bs, j, a, c, xs, t, w0), 30n) == Nt.Wd.num{1n} : Nt.Wd}:
  +m3 = {Nt.Wds.set(Said(m, p, bs, j, a, c, xs, t), 26n, Nt.Wd.num{1n+t}) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 30n, Nt.Wd.num{1n}) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m4, 0n, w0), 30n), Nt.Mem.get(m4, 30n), Nt.Wd.num{1n}, Me.get.other(m4, 0n, 30n, w0, {==}), Me.get.same(m3, 30n, Nt.Wd.num{1n}))

# LEMMA: the slots have the offer, and no cell changes
def final.table(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +r: Gc.Regs, +new: Lv.Spots(), +old: Lv.Spots(), +fit: Gc.Regs.fit(y, r, new, old), +ss: Th.Seens(), +m: T.Mem(), +p: Nat, +bs: S.Bytes(), +j: Nat, +a: Nat, +c: Nat, +xs: T.Slots(), +t: Nat, +w0: Nt.Wd,
  +la: Gc.Le(39n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), +free: Gc.Le(Hp.Regs.free(y, r), p), +hi: Gc.Le(1n+Nat.mul(2n, t), c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, t)), +low: Tl.Low(new, old, Nat.add(c, Nat.add(a, c))), +h: Th.Table(ss, xs, m, new, old, a, c)) ->
  Gc.And(Th.Table(Tl.Put(ss, Nat.mul(2n, t), To.Fresh()), T.Put(xs, Nat.mul(2n, t), Ot.Open()), Final(m, p, bs, j, a, c, xs, t, w0), new, old, a, c), Ah.Keeps(m, new, old, Final(m, p, bs, j, a, c, xs, t, w0), new, old)):
  +lo = {K.le.trans(32n, 39n, a, {==}, la) : Gc.Le(32n, a)}
  +i = Nat.mul(2n, t)
  +s2 = Tl.Put(ss, i, To.Fresh())
  +x2 = T.Put(xs, i, Ot.Open())
  +m1 = Ot.Slots(j, m, a, c, xs, t)
  +m2 = Said(m, p, bs, j, a, c, xs, t)
  +m3 = {Nt.Wds.set(m2, 26n, Nt.Wd.num{1n+t}) : T.Mem()}
  +m4 = {Nt.Wds.set(m3, 30n, Nt.Wd.num{1n}) : T.Mem()}
  +m5 = {Nt.Wds.set(m4, 0n, w0) : T.Mem()}
  +t1 = {Tl.table.put(j, ss, xs, m, new, old, a, c, i, To.Fresh(), Ot.Open(), lo, hi, far, low, ({==}, ({==}, Inl{({==}, {==})})), h) : Th.Table(s2, x2, m1, new, old, a, c)}
  +k1 = {Tl.quiet.put(j, m, new, old, a, c, T.Len(xs), i, Ot.Open(), lo, hi, far, low) : Ah.Keeps(m, new, old, m1, new, old)}
  +k2 = {Pd.put.keeps(y, fine, r, new, old, fit, Nt.Bytes.words(bs), m1, p, free) : Ah.Keeps(m1, new, old, m2, new, old)}
  +t2 = {Ks.table.same(s2, x2, p, m1, m2, new, old, new, old, a, c, lo, past, Pd.put.below(Nt.Bytes.words(bs), m1, p, p, K.le.refl(p)), k2, t1) : Th.Table(s2, x2, m2, new, old, a, c)}
  +d3 = {Ks.low.set(s2, x2, m2, new, old, a, c, 26n, Nt.Wd.num{1n+t}, {==}, {==}, {==}, la, low, t2) : Gc.And(Th.Table(s2, x2, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old))}
  +d4 = {Ks.low.set(s2, x2, m3, new, old, a, c, 30n, Nt.Wd.num{1n}, {==}, {==}, {==}, la, low, L.fst(Th.Table(s2, x2, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old), d3)) : Gc.And(Th.Table(s2, x2, m4, new, old, a, c), Ah.Keeps(m3, new, old, m4, new, old))}
  +k5 = {Dl.zero.keeps(y, fine, r, new, old, fit, m4, w0) : Ah.Keeps(m4, new, old, m5, new, old)}
  (Tl.table.set(s2, x2, m4, new, old, a, c, 0n, w0, low.out(a, c, 0n, la, {==}, {==}), k5, L.fst(Th.Table(s2, x2, m4, new, old, a, c), Ah.Keeps(m3, new, old, m4, new, old), d4)),
    Ah.keeps.trans(m, new, old, m2, new, old, m5, new, old, Ah.keeps.trans(m, new, old, m1, new, old, m2, new, old, k1, k2),
      Ah.keeps.trans(m2, new, old, m4, new, old, m5, new, old, Ah.keeps.trans(m2, new, old, m3, new, old, m4, new, old, L.snd(Th.Table(s2, x2, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old), d3), L.snd(Th.Table(s2, x2, m4, new, old, a, c), Ah.Keeps(m3, new, old, m4, new, old), d4)), k5)))

# The cell of the call
# --------------------

# what the cell at Reg.next holds, for a call of k words
def Cell.tree(+k: Nat, +e: Ss.Call, +g: Nt.Fn, +fs: List<&2, Fl.Frame>) -> Gc.Tree:
  Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+k, Ss.Call.fn(e)}}, Gc.Tree.con{Re.Tree.of(Sa.Fun.val(g)), Ss.Call.trees(Sa.Call.on(e, fs))}}

def next.keep(r: Gc.Regs, +w: Nt.Wd) -> {Mk.Regs.next(Hp.Regs.keep(r, w)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def join.good(+b: Nat, +g: Nt.Fn, +fs: List<&2, Fl.Frame>, +h: {Re.Frames.are_good(fs) == True{} : Bool}) -> {Re.Frames.are_good(Con{Sa.Join.frame(b, g), fs}) == True{} : Bool}:
  h

# the ticket of the next offer
def Ticket(rs: List<&2, Sa.Row>) -> Nat:
  1n+List.length(&2, Th.Mine, Sa.Rows.mines(rs))

def free.move(+m: T.Mem(), +n: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +e1: {Nt.Mem.get(n, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}, +e2: {Nt.Mem.get(n, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}, +e3: {Nt.Mem.get(n, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd},
  h: Sa.Free.at(Ss.Here{m, r, g, new, old})) -> Sa.Free.at(Ss.Here{n, r1, i, new2, old2}):
  (+d, (+c, (+k, ((a1, (a2, a3)), more)))) = h
  (d, (c, (k, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, e1, a1), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{c}, e2, a2), Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{k}, e3, a3))), more))))

# FACT: after the offer main is between two steps. mb: the memory with the cell of the call, whose words before the cells are those of m
def made.rests(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +l: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c),
  +y2: S.Bytes(), +i2: S.Bytes(), +us2: List<&2, S.Bytes()>, +pt: Nat, +pm: Nat, +pk: Maybe<&2, Fl.Val>, +pj: S.Bytes(), +pu: List<&2, S.Bytes()>, +pa: List<&2, S.Bytes()>, +e: Ss.Call, +fr: Fl.Frame, +g: Nt.Fn, +path: Pa.Path, +kr: Nat, +real: Pa.Offer, +o: Pa.Offer,
  +held: Sa.Held.fine(cs, Ro.Run{q, y2, i2, us2}, fr, Sa.Held{g, path, kr, real, Th.Mine{o, Th.Now.open{}}}),
  +ends: Ss.T(Sa.Call.ends_with_frames(e)), +rs: List<&2, Sa.Row>, +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +sent2: Ro.Blocks(), +lent2: List<&2, Ro.Spot>, +wait: Ro.Wait, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +rest: List<&2, S.Bytes()>, +asked: List<&2, S.Bytes()>,
  +ws: T.Mem(), +n: Nat, +ew: {Nv.Wds.length(ws) == n : Nat}, +few: Gc.Le(1n+n, Ma.Args.most()), +m: T.Mem(), +r: Gc.Regs, +ge: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live: Hp.Live(y, l, max, r1, i, new2, old2),
  +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: Bs.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2), +w: Nt.Wd, +cell: Ah.Holds(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Cell.tree(n, e, g, Con{fr, Sa.Rows.role(b, rs)})}, mb, new2, old2, w), +p: Nat, +free: Gc.Le(Hp.Regs.free(y, r1), p), +ps2: Gc.Le(Rt.Layout.start(y), p),
  +bs: S.Bytes(), +j: Nat, +ft: Gc.Le(Ticket(rs), Ma.Open.most()), +hi: Gc.Le(1n+Nat.mul(2n, Ticket(rs)), c), +w0: Nt.Wd, +ss: Th.Seens(), +xs: T.Slots(), +tab: Th.Table(ss, xs, m, new, old, a, c), +far: R.Far(j, T.Len(xs), Nat.mul(2n, Ticket(rs))),
  +has: Th.Main.has(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Rows.mines(rs), ss, m), +bot: Ah.Holds(Re.Frames.tree(Nil{}), m, new, old, Ts.Turn.frame()), +freeAt: Sa.Free.at(Ss.Here{m, r, ge, new, old}), +flats: Ah.Flats(m, max), +rf: Sa.Rows.fine(cs, Ro.Run{q, y2, i2, us2}, rs),
  +ra: Sa.Run.at(Ro.Run{q, y2, i2, us2}, Sa.Place{pt, pm, pk, pj, pu, pa}, Ss.Call.step(Fs.Prog.blocks(q), Sa.Call.on(e, Con{fr, Sa.Rows.real(rs)}))), +good: Ss.T(Ss.Call.is_good(Sa.Call.on(e, Con{fr, Sa.Rows.role(b, rs)}))), +all: Ah.Holds.all(Ss.Call.trees(Sa.Call.on(e, Con{fr, Sa.Rows.role(b, rs)})), m, new, old, ws),
  +talks: Sa.Main.talks(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa})) ->
  Sa.Main.rests(Sa.Role{Ss.Fix{y, l, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, Ro.Run{q, y2, i2, us2}, Ro.Talk{got, sent2, lent2, wait, Ro.Table.put(~Ro.Open, open, U32.from_nat(Ticket(rs)), Ro.Open{None{}, o}), work, rest, asked}, Sa.Place{pt, pm, pk, pj, pu, pa}, Sa.Rest.offered{e},
    Con{Sa.Row{fr, Some{Sa.Held{g, path, kr, real, Th.Mine{o, Th.Now.open{}}}}}, rs}, Ss.Here{Final(mb, p, bs, j, a, c, xs, Ticket(rs), w0), Hp.Regs.keep(r1, w), i, new2, old2}):
  +t = Ticket(rs)
  +start = Rt.Layout.start(y)
  +fs = {Con{fr, Sa.Rows.role(b, rs)} : List<&2, Fl.Frame>}
  +n2 = Final(mb, p, bs, j, a, c, xs, t, w0)
  +i2t = Nat.mul(2n, t)
  +s2 = Tl.Put(ss, i2t, To.Fresh())
  +x2 = T.Put(xs, i2t, Ot.Open())
  +la = {L.fst(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front) : Gc.Le(39n, a)}
  +past = {L.fst(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y)), L.snd(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front)) : Gc.Le(Nat.add(c, Nat.add(a, c)), start)}
  +ls = {K.le.trans(39n, a, start, la, K.le.trans(a, Nat.add(c, Nat.add(a, c)), start, K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), past)) : Gc.Le(39n, start)}
  +lp = {K.le.trans(39n, start, p, ls, ps2) : Gc.Le(39n, p)}
  +low = {Ks.front.low(y, a, c, front, l, max, r1, i, new2, old2, live) : Tl.Low(new2, old2, Nat.add(c, Nat.add(a, c)))}
  +tb = {Ks.table.same(ss, xs, start, m, mb, new, old, new2, old2, a, c, K.le.trans(32n, 39n, a, {==}, la), past, same, keeps, tab) : Th.Table(ss, xs, mb, new2, old2, a, c)}
  +two = {final.table(y, fine, r1, new2, old2, Wr.live.fit(y, l, max, r1, i, new2, old2, live), ss, mb, p, bs, j, a, c, xs, t, w0, la, K.le.trans(Nat.add(c, Nat.add(a, c)), start, p, past, ps2), free, hi, far, low, tb) : Gc.And(Th.Table(s2, x2, n2, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n2, new2, old2))}
  +k2 = {L.snd(Th.Table(s2, x2, n2, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n2, new2, old2), two) : Ah.Keeps(mb, new2, old2, n2, new2, old2)}
  +kn = {Ah.keeps.trans(m, new, old, mb, new2, old2, n2, new2, old2, keeps, k2) : Ah.Keeps(m, new, old, n2, new2, old2)}
  +e25 = {Equal.trans(Nt.Wd, Nt.Mem.get(n2, 25n), Nt.Mem.get(mb, 25n), Nt.Mem.get(m, 25n), final.get(mb, p, bs, j, a, c, xs, t, w0, 25n, la, lp, hi, far, {==}, {==}, {==}, {==}, {==}), Ot.below.get(start, m, mb, 25n, K.le.trans(26n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n2, 25n) == Nt.Mem.get(m, 25n) : Nt.Wd}}
  +e28 = {Equal.trans(Nt.Wd, Nt.Mem.get(n2, 28n), Nt.Mem.get(mb, 28n), Nt.Mem.get(m, 28n), final.get(mb, p, bs, j, a, c, xs, t, w0, 28n, la, lp, hi, far, {==}, {==}, {==}, {==}, {==}), Ot.below.get(start, m, mb, 28n, K.le.trans(29n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n2, 28n) == Nt.Mem.get(m, 28n) : Nt.Wd}}
  +e38 = {Equal.trans(Nt.Wd, Nt.Mem.get(n2, 38n), Nt.Mem.get(mb, 38n), Nt.Mem.get(m, 38n), final.get(mb, p, bs, j, a, c, xs, t, w0, 38n, la, lp, hi, far, {==}, {==}, {==}, {==}, {==}), Ot.below.get(start, m, mb, 38n, ls, same)) : {Nt.Mem.get(n2, 38n) == Nt.Mem.get(m, 38n) : Nt.Wd}}
  +e01 = {Equal.trans(Nt.Wd, Nt.Mem.get(n2, 1n), Nt.Mem.get(mb, 1n), Nt.Mem.get(m, 1n), final.get(mb, p, bs, j, a, c, xs, t, w0, 1n, la, lp, hi, far, {==}, {==}, {==}, {==}, {==}), Ot.below.get(start, m, mb, 1n, K.le.trans(2n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n2, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}}
  +zs = Ss.Call.trees(Sa.Call.on(e, fs))
  +ez = {Equal.trans(Nat, Gc.Tree.count(zs), Nv.Wds.length(ws), n, Cf.all.count(zs, ws, m, new, old, all), ew) : {Gc.Tree.count(zs) == n : Nat}}
  +ee = {Equal.trans(Nat, Gc.Tree.count(Ss.Call.trees(e)), Gc.Tree.count(zs), n, Equal.sym(Nat, Gc.Tree.count(zs), Gc.Tree.count(Ss.Call.trees(e)), Cf.own.count(e, fs, good)), ez) : {Gc.Tree.count(Ss.Call.trees(e)) == n : Nat}}
  (talks, (ra, (((({==}, ends), (Cf.on.good(e, fs, Con{Sa.Join.frame(b, g), fs}, join.good(b, g, Con{fr, Sa.Rows.role(b, rs)}, Cf.on.frames(e, fs, ends, good)), good),
        (%Equal.sym(Nat, Gc.Tree.count(Ss.Call.trees(e)), n, ee) : Gc.Lt(_, 1n+Ma.Args.most()); K.le.lt(n, 1n+Ma.Args.most(), K.le.trans(1n+n, Ma.Args.most(), 1n+Ma.Args.most(), few, {==}))))), (held, rf)),
    ((free.move(m, n2, r, ge, new, old, Hp.Regs.keep(r1, w), i, new2, old2, e25, e28, e38, freeAt), (s2, ((x2, L.fst(Th.Table(s2, x2, n2, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n2, new2, old2), two)),
        (To.has.offer(got, sent, lent, sent2, lent2, wait, open, work, rest, asked, Sa.Rows.mines(rs), ss, m, n2, o, ft, final.tick(mb, p, bs, j, a, c, xs, t, w0), has), (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n2, new2, old2, kn, Ts.Turn.frame(), bot), Ks.spans.keep(mb, n2, r1, w, i, i, new2, old2, new2, old2, spans)))))),
      (final.rest(mb, p, bs, j, a, c, xs, t, w0), ((Of.live.keep(y, l, max, r1, i, new2, old2, w, live), Ah.flats.move(m, n2, max, e01, flats)),
        (%Equal.sym(Nt.Wd, Mk.Regs.next(Hp.Regs.keep(r1, w)), w, next.keep(r1, w)) : Ah.Holds(Sa.Rest.tree(b, Sa.Rest.offered{e}, Con{Sa.Row{fr, Some{Sa.Held{g, path, kr, real, Th.Mine{o, Th.Now.open{}}}}}, rs}), n2, new2, old2, _);
          %Equal.sym(Nat, Gc.Tree.count(zs), n, ez) : Ah.Holds(Sa.Kept.tree(Nt.Wd.hdr{2n+_, Ss.Call.fn(e)}, Gc.Tree.con{Re.Tree.of(Sa.Fun.val(g)), zs}), n2, new2, old2, w);
          Ah.keep(Gc.Tree.cell{Nt.Cell.frame{}, False{}, Cell.tree(n, e, g, fs)}, mb, new2, old2, n2, new2, old2, k2, w, cell))))))))
