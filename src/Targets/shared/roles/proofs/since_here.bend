# What a main keeps while a block runs
# ====================================
#
# any/since.bend says what a block leaves as it was: the cells, the registers but Reg.hp, and the words from 24 up to the first cell. FACT keeps: so the numbers
# that steer the main, its slots, which stand for the same ss, and the floor are there after it. FACT same and marked: the next ticket, the reason of the last
# end, and the mark.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../slots.bend as Sl
import ./any/since.bend as Si
import ./collect_here.bend as He
import ./low_here.bend as Lh
import ./low_kept.bend as Lo
import ./mark.bend as Mk
import ./slots_table.bend as T
import ./state.bend as St
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# One word
# --------

def word(+k: Nat, +m: Ws(), +n: Ws(), +same: Lo.Same(k, m, n), +a: Nat, +lo: Gc.Le(24n, a), +hi: Gc.Le(1n+a, Nat.add(k, 24n))) -> {Nt.Mem.get(n, a) == Nt.Mem.get(m, a) : Nt.Wd}:
  +i = Nat.sub(a, 24n)
  +e = {K.le.sub(24n, a, lo) : {Nat.add(24n, i) == a : Nat}}
  +e2 = {Equal.trans(Nat, Nat.add(i, 24n), Nat.add(24n, i), a, K.add.comm(i, 24n), e) : {Nat.add(i, 24n) == a : Nat}}
  %e2 : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
  Ti.word.same(k, i, 24n, n, m, L.lin([i, k, a], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.C{24n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.P{L.V{1n}, L.C{24n}}}], (L.eq.le(Nat.add(i, 24n), a, Equal.sym(Nat, Nat.add(i, 24n), a, e2)), (hi, Unit{})), {==}), same)

# The slots
# ---------

# the l words from s on are among those that stay
def In(+k: Nat, +l: Nat, +s: Nat) -> Data:
  Gc.And(Gc.Le(24n, s), Gc.Le(Nat.add(l, s), Nat.add(k, 24n)))

def in.next(+k: Nat, +l: Nat, +s: Nat, h: In(k, 1n+l, s)) -> In(k, l, 1n+s):
  (+a, +b) = h
  (K.le.trans(24n, s, 1n+s, a, L.le.up(1n, s)), L.lin([l, s, k], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.P{L.V{2n}, L.C{24n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.P{L.V{2n}, L.C{24n}}}], (b, Unit{}), {==}))

def in.first(+k: Nat, +m: Ws(), +n: Ws(), +same: Lo.Same(k, m, n), +l: Nat, +s: Nat, h: In(k, 1n+l, s)) -> {Nt.Mem.get(n, s) == Nt.Mem.get(m, s) : Nt.Wd}:
  (+a, +b) = h
  word(k, m, n, same, s, a, L.lin([l, s, k], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{2n}, L.C{24n}}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.P{L.V{2n}, L.C{24n}}}], (b, Unit{}), {==}))

def slot.in(x: T.Slot(), +m: Ws(), +n: Ws(), +s: Nat, +v: Nat, +es: {Nt.Mem.get(n, s) == Nt.Mem.get(m, s) : Nt.Wd}, +ev: {Nt.Mem.get(n, v) == Nt.Mem.get(m, v) : Nt.Wd}, h: T.Slot.in(x, m, s, v)) -> T.Slot.in(x, n, s, v):
  match x h:
    case None{} h:
      Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{0n}, es, h)
    case Some{T.Full{+t, +w}} Tuple{a, b}:
      (Equal.trans(Nt.Wd, Nt.Mem.get(n, s), Nt.Mem.get(m, s), Nt.Wd.num{1n+t}, es, a), Equal.trans(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), w, ev, b))

def has.in(xs: T.Slots(), +k: Nat, +m: Ws(), +n: Ws(), +same: Lo.Same(k, m, n), +s: Nat, +v: Nat, +iu: In(k, T.Len(xs), s), +iv: In(k, T.Len(xs), v), h: T.Has(xs, m, s, v)) -> T.Has(xs, n, s, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{a, b}:
      +l = T.Len(rest)
      (slot.in(x, m, n, s, v, in.first(k, m, n, same, l, s, iu), in.first(k, m, n, same, l, v, iv), a), has.in(rest, k, m, n, same, 1n+s, 1n+v, in.next(k, l, s, iu), in.next(k, l, v, iv), b))

def gap.in(x: T.Slot(), +m: Ws(), +n: Ws(), +v: Nat, +ev: {Nt.Mem.get(n, v) == Nt.Mem.get(m, v) : Nt.Wd}, h: Ts.Gap(x, m, v)) -> Ts.Gap(x, n, v):
  match x h:
    case None{} h:
      Equal.trans(Nt.Wd, Nt.Mem.get(n, v), Nt.Mem.get(m, v), Nt.Wd.nil{}, ev, h)
    case Some{_} _:
      Unit{}

def gaps.with(+x: T.Slot(), +rest: T.Slots(), +k: Nat, +m: Ws(), +n: Ws(), +v: Nat, +ev: {Nt.Mem.get(n, v) == Nt.Mem.get(m, v) : Nt.Wd}, h: Gc.And(Ts.Gap(x, m, v), Th.Gaps(rest, m, 1n+v)), ih: Th.Gaps(rest, m, 1n+v) -> Th.Gaps(rest, n, 1n+v)) -> Th.Gaps(Con{x, rest}, n, v):
  (a, b) = h
  Ts.gaps.con(x, rest, n, v, gap.in(x, m, n, v, ev, a), ih(b))

def gaps.in(xs: T.Slots(), +k: Nat, +m: Ws(), +n: Ws(), +same: Lo.Same(k, m, n), +v: Nat, +iv: In(k, T.Len(xs), v), h: Th.Gaps(xs, m, v)) -> Th.Gaps(xs, n, v):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      gaps.with(x, rest, k, m, n, v, in.first(k, m, n, same, T.Len(rest), v, iv), Ts.gaps.of(x, rest, m, v, h), b => gaps.in(rest, k, m, n, same, 1n+v, in.next(k, T.Len(rest), v, iv), b))

# where the slots are: past the numbers, and before the first cell
def Fits(+k: Nat, s: Sl.Slots) -> Data:
  match s:
    case Sl.Slots{+a, +c}:
      Gc.And(Gc.Le(39n, a), Gc.Le(Nat.add(c, Nat.add(a, c)), Nat.add(k, 24n)))

def table.of(+ss: Th.Seens(), +xs: T.Slots(), +k: Nat, +m: Ws(), +n: Ws(), +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +a: Nat, +c: Nat, +fits: Fits(k, Sl.Slots{a, c}), +same: Lo.Same(k, m, n), +keep: Ah.Keeps(m, new, old, n, new2, old2), h: Th.Table(ss, xs, m, new, old, a, c)) ->
  Th.Table(ss, xs, n, new2, old2, a, c):
  (+la, +hi) = fits
  ((used, (+le, has)), (gaps, held)) = h
  +l = T.Len(xs)
  +iu = {(K.le.trans(24n, 39n, a, {==}, la), L.lin([l, a, c, k], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.C{24n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.C{24n}}}], (le, (hi, Unit{})), {==})) : In(k, l, a)}
  +iv = {(K.le.trans(24n, 39n, Nat.add(a, c), {==}, K.le.trans(39n, a, Nat.add(a, c), la, K.le.add(a, c))), L.lin([l, a, c, k], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.C{24n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.C{24n}}}], (le, (hi, Unit{})), {==})) :
    In(k, l, Nat.add(a, c))}
  +up = {K.le.trans(39n, a, Nat.add(k, 24n), la, K.le.trans(a, Nat.add(c, Nat.add(a, c)), Nat.add(k, 24n), K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), hi)) : Gc.Le(39n, Nat.add(k, 24n))}
  ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{l}, word(k, m, n, same, 31n, {==}, K.le.trans(32n, 39n, Nat.add(k, 24n), {==}, up)), used), (le, has.in(xs, k, m, n, same, a, Nat.add(a, c), iu, iv, has))),
    (gaps.in(xs, k, m, n, same, Nat.add(a, c), iv, gaps), Ts.held.keep(ss, xs, m, new, old, n, new2, old2, keep, held)))

# All that a main keeps
# ---------------------

def fits.up(+k: Nat, s: Sl.Slots, h: Fits(k, s)) -> Gc.Le(39n, Nat.add(k, 24n)):
  match s h:
    case Sl.Slots{+a, +c} Tuple{+la, +hi}:
      K.le.trans(39n, a, Nat.add(k, 24n), la, K.le.trans(a, Nat.add(c, Nat.add(a, c)), Nat.add(k, 24n), K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), hi))

def table.at(s: Sl.Slots, +ss: Th.Seens(), +k: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Ws(), +r2: Gc.Regs, +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), +fits: Fits(k, s), +same: Lo.Same(k, m, n), +keep: Ah.Keeps(m, new, old, n, new2, old2),
  h: St.Table.at(s, ss, Ss.Here{m, r, g, new, old})) -> St.Table.at(s, ss, Ss.Here{n, r2, g2, new2, old2}):
  match s h:
    case Sl.Slots{+a, +c} Tuple{+xs, t}:
      (xs, table.of(ss, xs, k, m, n, new, old, new2, old2, a, c, fits, same, keep, t))

def spans.at(+m: Ws(), r: Gc.Regs, +b: Nat, +g: Hp.Eng, +new: Spots(), +old: Spots(), +n: Ws(), +g2: Hp.Eng, +new2: Spots(), +old2: Spots(), h: St.Spans.at(Ss.Here{m, r, g, new, old})) -> St.Spans.at(Ss.Here{n, Hp.Regs.at(r, b), g2, new2, old2}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# k: how many words stay from 24 on
def Later(+k: Nat, +h: Ss.Here, +i: Ss.Here) -> Data:
  Gc.And(Hp.Ex(Nat, a => Ss.Here.after(a, h, i)), Lo.Same(k, Lh.Here.mem(h), Lh.Here.mem(i)))

def keeps.of(+s: Sl.Slots, +ss: Th.Seens(), +k: Nat, h: Ss.Here, i: Ss.Here, +fits: Fits(k, s), keeps: He.Keeps(s, ss, h), l: Later(k, h, i)) -> He.Keeps(s, ss, i):
  match h i keeps l:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +r2, +g2, +new2, +old2} Tuple{Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{ed, Tuple{ec, eo}}, small}}}}, Tuple{tb, Tuple{bt, sp}}} Tuple{Tuple{+a, Tuple{+keep, Tuple{_, Tuple{+b, Tuple{+er, _}}}}}, +same}:
      +up = {fits.up(k, s, fits) : Gc.Le(39n, Nat.add(k, 24n))}
      ((d, (c, (o, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, word(k, m, n, same, 25n, {==}, K.le.trans(26n, 39n, Nat.add(k, 24n), {==}, up)), ed),
          (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{c}, word(k, m, n, same, 28n, {==}, K.le.trans(29n, 39n, Nat.add(k, 24n), {==}, up)), ec),
            Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{o}, word(k, m, n, same, 38n, {==}, up), eo))), small)))),
        (table.at(s, ss, k, m, r, g, new, old, n, r2, g2, new2, old2, fits, same, keep, tb), (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new2, old2, keep, Tu.Turn.frame(), bt),
          (%Equal.sym(Gc.Regs, r2, Hp.Regs.at(r, b), er) : St.Spans.at(Ss.Here{n, _, g2, new2, old2}); spans.at(m, r, b, g, new, old, n, g2, new2, old2, sp)))))

def same.of(+s: Sl.Slots, +k: Nat, h: Ss.Here, i: Ss.Here, +fits: Fits(k, s), l: Later(k, h, i)) -> He.Same(He.Here.words(h), i):
  match h i l:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _} Tuple{_, +same}:
      +up = {fits.up(k, s, fits) : Gc.Le(39n, Nat.add(k, 24n))}
      (word(k, m, n, same, 26n, {==}, K.le.trans(27n, 39n, Nat.add(k, 24n), {==}, up)), word(k, m, n, same, 30n, {==}, K.le.trans(31n, 39n, Nat.add(k, 24n), {==}, up)))

def later(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, l: Si.Since(x, h, i)) -> Later(Si.Count(x), h, i):
  (+a, (af, (same, _))) = l
  ((a, af), same)

# FACT: so after a block
def keeps(+x: Ss.Fix, +s: Sl.Slots, +ss: Th.Seens(), +h: Ss.Here, +i: Ss.Here, +fits: Fits(Si.Count(x), s), ke: He.Keeps(s, ss, h), l: Si.Since(x, h, i)) -> He.Keeps(s, ss, i):
  keeps.of(s, ss, Si.Count(x), h, i, fits, ke, later(x, h, i, l))

def same(+x: Ss.Fix, +s: Sl.Slots, +h: Ss.Here, +i: Ss.Here, +fits: Fits(Si.Count(x), s), l: Si.Since(x, h, i)) -> He.Same(He.Here.words(h), i):
  same.of(s, Si.Count(x), h, i, fits, later(x, h, i, l))

def marked(+x: Ss.Fix, +h: Ss.Here, +i: Ss.Here, m: Mk.Here.marked(h), l: Si.Since(x, h, i)) -> Mk.Here.marked(i):
  (+a, (af, _)) = l
  Mk.after(a, h, i, af, m)
