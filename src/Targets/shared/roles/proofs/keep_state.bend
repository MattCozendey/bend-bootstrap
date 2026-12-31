# roles: what a role has between its stretches stays
# ==================================================
#
# A stretch of code writes some low words, the slots, the cells past Reg.hp and the free memory. Here is what then still holds: the slots stand
# for the same (table.same, low.set), and with them what main keeps.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl
import ../main.bend as Ma
import ./block_spec.bend as S
import ./slots_table.bend as T
import ./slots_free.bend as Fe
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Ot
import ./offer_sums.bend as Om
import ./talk_held.bend as Th
import ./talk_slots.bend as Tl
import ./state.bend as Sa

# The slots
# ---------

def gaps.below(xs: T.Slots(), +p: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nat, +le: Gc.Le(Nat.add(T.Len(xs), v), p), +g: S.Same.below(p, m, n), h: Th.Gaps(xs, m, v)) -> Th.Gaps(xs, n, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{None{}, +rest} Tuple{e, h}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), Nt.Wd.nil{}, Ot.below.get(p, m, n, v, K.le.trans(1n+v, 1n+Nat.add(T.Len(rest), v), p, L.le.up(T.Len(rest), v), le), g), e),
        gaps.below(rest, p, m, n, 1n+v, (%Equal.sym(Nat, Nat.add(T.Len(rest), 1n+v), 1n+Nat.add(T.Len(rest), v), K.add.succ(T.Len(rest), v)) : Gc.Le(_, p); le), g, h))
    case Con{Some{_}, +rest} h:
      gaps.below(rest, p, m, n, 1n+v, (%Equal.sym(Nat, Nat.add(T.Len(rest), 1n+v), 1n+Nat.add(T.Len(rest), v), K.add.succ(T.Len(rest), v)) : Gc.Le(_, p); le), g, h)

def slots.end(+xs: T.Slots(), +m: T.Mem(), +a: Nat, +c: Nat, +p: Nat, +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p), t: T.Table(xs, m, a, c)) -> Gc.Le(Nat.add(T.Len(xs), Nat.add(a, c)), p):
  (_, (+hc, _)) = t
  K.le.trans(Nat.add(T.Len(xs), Nat.add(a, c)), Nat.add(c, Nat.add(a, c)), p, L.le.right(T.Len(xs), c, Nat.add(a, c), hc), past)

# FACT: the slots stand for the same when no word before p changes, and the cells stay
def table.same(+ss: Th.Seens(), +xs: T.Slots(), +p: Nat, +m: T.Mem(), +n: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +new2: Lv.Spots(), +old2: Lv.Spots(), +a: Nat, +c: Nat, +lo: Gc.Le(32n, a), +past: Gc.Le(Nat.add(c, Nat.add(a, c)), p),
  +g: S.Same.below(p, m, n), +k: Ah.Keeps(m, new, old, n, new2, old2), h: Th.Table(ss, xs, m, new, old, a, c)) -> Th.Table(ss, xs, n, new2, old2, a, c):
  (+t, (gs, d)) = h
  (Om.table.below(xs, p, m, n, a, c, lo, past, g, t), (gaps.below(xs, p, m, n, Nat.add(a, c), slots.end(xs, m, a, c, p, past, t), g, gs), Tl.held.keep(ss, xs, m, new, old, n, new2, old2, k, d)))

# the slots are after the low words, and before all cells
def Front(+y: Rt.Layout, +a: Nat, +c: Nat) -> Data:
  Gc.And(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)), Gc.Le(Rt.Layout.start(y), Rt.Layout.old(y))))

def front.low(+y: Rt.Layout, +a: Nat, +c: Nat, f: Front(y, a, c), +l: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), live: Hp.Live(y, l, max, r, g, new, old)) -> Tl.Low(new, old, Nat.add(c, Nat.add(a, c))):
  (_, (+past, +so)) = f
  Tl.low.live(y, l, max, r, g, new, old, Nat.add(c, Nat.add(a, c)), past, K.le.trans(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y), Rt.Layout.old(y), past, so), live)

# FACT: a low word that is not the count of the slots has nothing to do with them, nor with a cell
def low.set(+ss: Th.Seens(), +xs: T.Slots(), +m: T.Mem(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +c: Nat, +b: Nat, +w: Nt.Wd, +lo: Gc.Le(4n, b), +hi: Gc.Le(1n+b, 39n), +ne: {Nat.is_eq(31n, b) == False{} : Bool}, +la: Gc.Le(39n, a), +low: Tl.Low(new, old, Nat.add(c, Nat.add(a, c))),
  h: Th.Table(ss, xs, m, new, old, a, c)) -> Gc.And(Th.Table(ss, xs, Nt.Wds.set(m, b, w), new, old, a, c), Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old)):
  +ba = {K.le.trans(1n+b, 39n, a, hi, la) : Gc.Le(1n+b, a)}
  +bv = {K.le.trans(1n+b, a, Nat.add(a, c), ba, K.le.add(a, c)) : Gc.Le(1n+b, Nat.add(a, c))}
  +k = {Tl.quiet(m, new, old, Nat.add(c, Nat.add(a, c)), b, w, lo, K.le.trans(1n+b, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), bv, L.le.up(c, Nat.add(a, c))), low) : Ah.Keeps(m, new, old, Nt.Wds.set(m, b, w), new, old)}
  (Tl.table.set(ss, xs, m, new, old, a, c, b, w, (ne, (Inl{ba}, Inl{bv})), k, h), k)

# Main
# ----

# FACT: of the memory, what main has needs only the word of the ticket, beside the slots
def has.ticket(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: T.Mem(), +n: T.Mem(), +e: {Nt.Mem.get(n, Ma.Ticket.at()) == Nt.Mem.get(m, Ma.Ticket.at()) : Nt.Wd}, h: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(t, ms, ss, n):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{g, Tuple{w, Tuple{k, more}}}:
      (g, (w, (Equal.trans(Nt.Wd, Nt.Mem.get(n, Ma.Ticket.at()), Nt.Mem.get(m, Ma.Ticket.at()), Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)}, e, k), more)))

# the numbers that steer main are these
def Steer(+m: T.Mem(), +d: Nat, +c: Nat, +k: Nat) -> Data:
  Gc.And(Gc.And({Nt.Mem.get(m, Ma.Dist.at()) == Nt.Wd.num{d} : Nt.Wd}, Gc.And({Nt.Mem.get(m, Ma.Carry.at()) == Nt.Wd.num{c} : Nt.Wd}, {Nt.Mem.get(m, Ma.Most.at()) == Nt.Wd.num{k} : Nt.Wd})),
    Gc.And(Sa.Small(d), Gc.And(Sa.Small(c), Gc.Le(k, Ma.Offer.words()))))

# The registers
# -------------

def spans.keep(+m: T.Mem(), +n: T.Mem(), r: Gc.Regs, +w: Nt.Wd, +g: Hp.Eng, +i: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +new2: Lv.Spots(), +old2: Lv.Spots(), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) -> Sa.Spans.at(Ss.Here{n, Hp.Regs.keep(r, w), i, new2, old2}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# FACT: new cells and more memory leave them
def spans.grow(+m: T.Mem(), +n: T.Mem(), r: Gc.Regs, +x: Nat, +end: Nat, +g: Hp.Eng, +i: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +new2: Lv.Spots(), +old2: Lv.Spots(), +up: Gc.Le(Gc.Regs.end(Hp.Regs.at(r, x)), end), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) ->
  Sa.Spans.at(Ss.Here{n, Hp.Regs.ended(Hp.Regs.at(r, x), end), i, new2, old2}):
  match r up h:
    case Gc.Regs{_, _, +from, _, +top, _, +end0, _} +up Tuple{a, Tuple{b, +c}}:
      (a, (b, K.le.trans(top, end0, end, c, up)))
