# What a main keeps to the end of a turn
# ======================================
#
# The words from 24 to the first cell are as they were (low_kept.bend), and the cells are there (El.Still). So the numbers of a main, and the
# table of its slots with what they hold, are as they were too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Hk
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../slots.bend as Sl2
import ../main.bend as Ma
import ./slots_table.bend as T
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./main_end_spec.bend as Es
import ./end_loop.bend as El
import ./low_kept.bend as Lo
import ./low_here.bend as Lh

# Words
# -----

def get.of(i: Nat, k: Nat, +b: Nat, +m: T.Mem(), +n: T.Mem(), +le: Gc.Le(1n+i, k), +e: {Hp.Mem.words(k, n, b) == Hp.Mem.words(k, m, b) : T.Mem()}) -> {Nt.Mem.get(n, Nat.add(i, b)) == Nt.Mem.get(m, Nat.add(i, b)) : Nt.Wd}:
  match i k:
    case +i0 0n:
      K.ff({Nt.Mem.get(n, Nat.add(i0, b)) == Nt.Mem.get(m, Nat.add(i0, b)) : Nt.Wd}, le)
    case 0n 1n+(+p):
      By.first(Hp.Mem.words(p, m, 1n+b), Hp.Mem.words(p, n, 1n+b), Nt.Mem.get(n, b), Nt.Mem.get(m, b), e)
    case 1n+(+j) 1n+(+p):
      %K.add.succ(j, b) : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
      get.of(j, p, 1n+b, m, n, le, Equal.cong(T.Mem(), T.Mem(), ws => Hk.tail(ws), Con{Nt.Mem.get(n, b), Hp.Mem.words(p, n, 1n+b)}, Con{Nt.Mem.get(m, b), Hp.Mem.words(p, m, 1n+b)}, e))

# the words from 24 to end are the same in n as in m
def Low(+end: Nat, +m: T.Mem(), +n: T.Mem()) -> Data:
  Lo.Same(Nat.sub(end, 24n), m, n)

def get.low(+j: Nat, +end: Nat, +m: T.Mem(), +n: T.Mem(), +lo: Gc.Le(24n, j), +hi: Gc.Le(1n+j, end), +e: Low(end, m, n)) -> {Nt.Mem.get(n, j) == Nt.Mem.get(m, j) : Nt.Wd}:
  +i = Nat.sub(j, 24n)
  +k = Nat.sub(end, 24n)
  +ej = {Equal.trans(Nat, Nat.add(i, 24n), Nat.add(24n, i), j, K.add.comm(i, 24n), K.le.sub(24n, j, lo)) : {Nat.add(i, 24n) == j : Nat}}
  +ek = {K.le.sub(24n, end, K.le.trans(24n, 1n+j, end, K.le.succ(24n, j, lo), hi)) : {Nat.add(24n, k) == end : Nat}}
  +le = {L.lin([i, k, j, end], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.C{24n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.C{24n}, L.V{1n}}}], (L.le.eq(Nat.add(i, 24n), j, ej), (hi, (L.eq.le(end, Nat.add(24n, k), ek), Unit{}))), {==}) : Gc.Le(1n+i, k)}
  %ej : {Nt.Mem.get(n, _) == Nt.Mem.get(m, _) : Nt.Wd}
  get.of(i, k, 24n, m, n, le, e)

def num.low(+j: Nat, +end: Nat, +m: T.Mem(), +n: T.Mem(), +lo: Gc.Le(24n, j), +hi: Gc.Le(1n+j, end), +e: Low(end, m, n), +w: Nt.Wd, h: {Nt.Mem.get(m, j) == w : Nt.Wd}) -> {Nt.Mem.get(n, j) == w : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(n, j), Nt.Mem.get(m, j), w, get.low(j, end, m, n, lo, hi, e), h)

# Slots
# -----

def slot.low(x: T.Slot(), +end: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +lo: Gc.Le(24n, s), +sv: Gc.Le(s, v), +hi: Gc.Le(1n+v, end), +e: Low(end, m, n), h: T.Slot.in(x, m, s, v)) -> T.Slot.in(x, n, s, v):
  match x h:
    case None{} h:
      num.low(s, end, m, n, lo, K.le.trans(1n+s, 1n+v, end, sv, hi), e, Nt.Wd.num{0n}, h)
    case Some{T.Full{+t, +w}} Tuple{h, g}:
      (num.low(s, end, m, n, lo, K.le.trans(1n+s, 1n+v, end, sv, hi), e, Nt.Wd.num{1n+t}, h), num.low(v, end, m, n, K.le.trans(24n, s, v, lo, sv), hi, e, w, g))

def next.le(+l: Nat, +v: Nat, +end: Nat, le: Gc.Le(Nat.add(1n+l, v), end)) -> Gc.Le(Nat.add(l, 1n+v), end):
  %Equal.sym(Nat, Nat.add(l, 1n+v), 1n+Nat.add(l, v), K.add.succ(l, v)) : Gc.Le(_, end)
  le

def here.le(+l: Nat, +v: Nat, +end: Nat, le: Gc.Le(Nat.add(1n+l, v), end)) -> Gc.Le(1n+v, end):
  L.lin([l, v, end], L.P{L.C{1n}, L.V{1n}}, L.V{2n}, [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], (le, Unit{}), {==})

def has.low(xs: T.Slots(), +end: Nat, +m: T.Mem(), +n: T.Mem(), +s: Nat, +v: Nat, +lo: Gc.Le(24n, s), +sv: Gc.Le(s, v), +hi: Gc.Le(Nat.add(T.Len(xs), v), end), +e: Low(end, m, n), h: T.Has(xs, m, s, v)) -> T.Has(xs, n, s, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{h, g}:
      (slot.low(x, end, m, n, s, v, lo, sv, here.le(T.Len(rest), v, end, hi), e, h), has.low(rest, end, m, n, 1n+s, 1n+v, K.le.succ(24n, s, lo), sv, next.le(T.Len(rest), v, end, hi), e, g))

def gaps.low(xs: T.Slots(), +end: Nat, +m: T.Mem(), +n: T.Mem(), +v: Nat, +lo: Gc.Le(24n, v), +hi: Gc.Le(Nat.add(T.Len(xs), v), end), +e: Low(end, m, n), h: Th.Gaps(xs, m, v)) -> Th.Gaps(xs, n, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{None{}, +rest} Tuple{h, g}:
      (num.low(v, end, m, n, lo, here.le(T.Len(rest), v, end, hi), e, Nt.Wd.nil{}, h), gaps.low(rest, end, m, n, 1n+v, K.le.succ(24n, v, lo), next.le(T.Len(rest), v, end, hi), e, g))
    case Con{Some{_}, +rest} h:
      gaps.low(rest, end, m, n, 1n+v, K.le.succ(24n, v, lo), next.le(T.Len(rest), v, end, hi), e, h)

def held.stay(ss: Th.Seens(), xs: T.Slots(), +m: T.Mem(), +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +n: T.Mem(), +new2: List<&2, Gc.Spot>, +old2: List<&2, Gc.Spot>, +keep: Ah.Keeps(m, new, old, n, new2, old2), h: Th.Seens.held(ss, xs, m, new, old)) -> Th.Seens.held(ss, xs, n, new2, old2):
  match ss xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Nil{} Con{+x, +more} h:
      Empty.absurd(Th.Seens.held(Nil{}, Con{x, more}, n, new2, old2), h)
    case Con{+s, +rest} Nil{} h:
      Empty.absurd(Th.Seens.held(Con{s, rest}, Nil{}, n, new2, old2), h)
    case Con{None{}, +rest} Con{None{}, +more} Tuple{_, g}:
      (Unit{}, held.stay(rest, more, m, new, old, n, new2, old2, keep, g))
    case Con{None{}, +rest} Con{Some{+x}, +more} Tuple{h, _}:
      Empty.absurd(Th.Seens.held(Con{None{}, rest}, Con{Some{x}, more}, n, new2, old2), h)
    case Con{Some{+s}, +rest} Con{None{}, +more} Tuple{h, _}:
      Empty.absurd(Th.Seens.held(Con{Some{s}, rest}, Con{None{}, more}, n, new2, old2), h)
    case Con{Some{Th.Seen{+t, +v}}, +rest} Con{Some{T.Full{+u, +w}}, +more} Tuple{Tuple{a, Tuple{b, c}}, g}:
      ((a, (b, Ah.keep(Re.Tree.of(v), m, new, old, n, new2, old2, keep, w, c))), held.stay(rest, more, m, new, old, n, new2, old2, keep, g))

# the table in the heap k
def table.stay(+s: Sl2.Slots, +ss: Th.Seens(), +y: Rt.Layout, +below: Es.Slots.below(s, y), h: Ss.Here, k: Ss.Here, +low: Low(Rt.Layout.start(y), Lh.Here.mem(h), Lh.Here.mem(k)), +still: El.Still(h, k), t: Sa.Table.at(s, ss, h)) -> Sa.Table.at(s, ss, k):
  match s below h k still t:
    case Sl2.Slots{+a, +c} Tuple{+la, Tuple{+ends, +far}} Ss.Here{+m, _, _, +new, +old} Ss.Here{+n, _, _, +new2, +old2} Tuple{+still, _} Tuple{+xs, Tuple{Tuple{+used, Tuple{+len, has}}, Tuple{gaps, held}}}:
      +end = Rt.Layout.start(y)
      +v = Nat.add(a, c)
      +lo = {K.le.trans(24n, 32n, a, {==}, la) : Gc.Le(24n, a)}
      +hi = {K.le.trans(Nat.add(T.Len(xs), v), Nat.add(c, v), end, L.le.right(T.Len(xs), c, v, len), ends) : Gc.Le(Nat.add(T.Len(xs), v), end)}
      (xs, ((num.low(31n, end, m, n, {==}, K.le.trans(32n, 39n, end, {==}, far), low, Nt.Wd.num{T.Len(xs)}, used), (len, has.low(xs, end, m, n, a, v, lo, K.le.add(a, c), hi, low, has))),
        (gaps.low(xs, end, m, n, v, K.le.trans(24n, a, v, lo, K.le.add(a, c)), hi, low, gaps), held.stay(ss, xs, m, new, old, n, new2, old2, still, held))))

# Numbers
# -------

def far.of(s: Sl2.Slots, +y: Rt.Layout, below: Es.Slots.below(s, y)) -> Gc.Le(39n, Rt.Layout.start(y)):
  match s below:
    case Sl2.Slots{_, _} Tuple{_, Tuple{_, far}}:
      far

def low.at(+j: Nat, +end: Nat, h: Ss.Here, k: Ss.Here, +low: Low(end, Lh.Here.mem(h), Lh.Here.mem(k)), +lo: Gc.Le(24n, j), +hi: Gc.Le(1n+j, end), +d: Nat, e: Sa.Low.at(h, j, d)) -> Sa.Low.at(k, j, d):
  match h k:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      num.low(j, end, m, n, lo, hi, low, Nt.Wd.num{d}, e)

def free.stay(+end: Nat, +h: Ss.Here, +k: Ss.Here, +low: Low(end, Lh.Here.mem(h), Lh.Here.mem(k)), +far: Gc.Le(39n, end), f: Sa.Free.at(h)) -> Sa.Free.at(k):
  match f:
    case Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{e1, Tuple{e2, e3}}, rest}}}}:
      (d, (c, (o, ((low.at(25n, end, h, k, low, {==}, K.le.trans(26n, 39n, end, {==}, far), d, e1), (low.at(28n, end, h, k, low, {==}, K.le.trans(29n, 39n, end, {==}, far), c, e2), low.at(38n, end, h, k, low, {==}, far, o, e3))), rest))))

# a talk with the same cells, offers and calls
def Talk.like(t: Ro.Talk, u: Ro.Talk) -> Data:
  match t u:
    case Ro.Talk{+got, _, _, _, +open, +work, _, _} Ro.Talk{+got2, _, _, _, +open2, +work2, _, _}:
      Gc.And({got2 == got : Ro.Blocks()}, Gc.And({open2 == open : Ro.Table(Ro.Open)}, {work2 == work : Ro.Table(Pa.Offer)}))

def has.stay(t: Ro.Talk, u: Ro.Talk, +like: Talk.like(t, u), +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +end: Nat, +m: T.Mem(), +n: T.Mem(), +low: Low(end, m, n), +far: Gc.Le(39n, end), h: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(u, ms, ss, n):
  match t u like h:
    case Ro.Talk{+got, +s1, +l1, +w1, +open, +work, +r1, +a1} Ro.Talk{+got2, +s2, +l2, +w2, +open2, +work2, +r2, +a2} Tuple{eg, Tuple{eo, ew}} Tuple{a, Tuple{b, Tuple{c, d}}}:
      %Equal.sym(Ro.Blocks(), got2, got, eg) : Th.Main.has(Ro.Talk{_, s2, l2, w2, open2, work2, r2, a2}, ms, ss, n)
      %Equal.sym(Ro.Table(Ro.Open), open2, open, eo) : Th.Main.has(Ro.Talk{got, s2, l2, w2, _, work2, r2, a2}, ms, ss, n)
      %Equal.sym(Ro.Table(Pa.Offer), work2, work, ew) : Th.Main.has(Ro.Talk{got, s2, l2, w2, open, _, r2, a2}, ms, ss, n)
      (a, (b, (num.low(26n, end, m, n, {==}, K.le.trans(27n, 39n, end, {==}, far), low, Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)}, c), d)))

def Role.slots(r: Sa.Role) -> Sl2.Slots:
  match r:
    case Sa.Role{_, _, _, s, _, _}:
      s

# the old space, when the memory did not shrink
def spans.of(+from: Nt.Wd, +top: Nat, +end: Nat, +from2: Nt.Wd, +top2: Nat, +end2: Nat, +e: {[from2, Nt.Wd.adr{top2}] == [from, Nt.Wd.adr{top}] : T.Mem()}, le: Gc.Le(end, end2), h: Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end)))) ->
  Gc.And({from2 == Nt.Wd.adr{Gc.Wd.place(from2)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from2), top2), Gc.Le(top2, end2))):
  +ef = {Equal.cong(T.Mem(), Nt.Wd, ws => Nt.Mem.get(ws, 0n), [from2, Nt.Wd.adr{top2}], [from, Nt.Wd.adr{top}], e) : {from2 == from : Nt.Wd}}
  +et = {Equal.cong(T.Mem(), Nat, ws => Gc.Wd.place(Nt.Mem.get(ws, 1n)), [from2, Nt.Wd.adr{top2}], [from, Nt.Wd.adr{top}], e) : {top2 == top : Nat}}
  +hs = {h : Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end)))}
  +a = L.fst({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end)), hs)
  +bc = L.snd({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end)), hs)
  %Equal.sym(Nt.Wd, from2, from, ef) : Gc.And({_ == Nt.Wd.adr{Gc.Wd.place(_)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(_), top2), Gc.Le(top2, end2)))
  %Equal.sym(Nat, top2, top, et) : Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, Gc.And(Gc.Le(Gc.Wd.place(from), _), Gc.Le(_, end2)))
  (a, (L.fst(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end), bc), K.le.trans(top, end, end2, L.snd(Gc.Le(Gc.Wd.place(from), top), Gc.Le(top, end), bc), le)))

def Here.pages(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, _, +g, _, _}:
      Hp.Eng.pages(g)

def spans.stay(x: Ss.Fix, h: Ss.Here, k: Ss.Here, still: El.Still(h, k), live: Ss.Here.live(x, h), live2: Ss.Here.live(x, k), +up: Gc.Le(Here.pages(h), Here.pages(k)), s: Sa.Spans.at(h)) -> Sa.Spans.at(k):
  match x h k still:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +g, +new, +old} Ss.Here{+m2, Gc.Regs{+hp2, +lim2, +from2, +to2, +top2, +full2, +end2, +next2}, +g2, +new2, +old2} Tuple{_, +e}:
      +r = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      +r2 = {Gc.Regs{hp2, lim2, from2, to2, top2, full2, end2, next2} : Gc.Regs}
      +pg = {Gr.live.pages(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)) : {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
      +pg2 = {Gr.live.pages(y, q, max, r2, g2, new2, old2, Sh.live.out(y, q, max, st, ps, m2, r2, g2, new2, old2, live2)) : {end2 == Nat.mul(Hp.Eng.pages(g2), Nt.Page.words()) : Nat}}
      +le = {(%Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), pg) : Gc.Le(_, end2); (%Equal.sym(Nat, end2, Nat.mul(Hp.Eng.pages(g2), Nt.Page.words()), pg2) : Gc.Le(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), _); L.le.mul(Hp.Eng.pages(g), Hp.Eng.pages(g2), Nt.Page.words(), up))) : Gc.Le(end, end2)}
      spans.of(from, top, end, from2, top2, end2, e, le, s)

# FACT: all of Main.keeps
def keeps.stay(r: Sa.Role, +y: Rt.Layout, +t: Ro.Talk, +u: Ro.Talk, +like: Talk.like(t, u), +rs: List<&2, Sa.Row>, h: Ss.Here, k: Ss.Here, +below: Es.Slots.below(Role.slots(r), y), +low: Low(Rt.Layout.start(y), Lh.Here.mem(h), Lh.Here.mem(k)), +still: El.Still(h, k), +spans: Sa.Spans.at(k), g: Sa.Main.keeps(r, rs, t, h)) -> Sa.Main.keeps(r, rs, u, k):
  match r h k g:
    case Sa.Role{_, _, _, +s, _, _} Ss.Here{+m, +r1, +e, +new, +old} Ss.Here{+n, +r2, +e2, +new2, +old2} Tuple{free, Tuple{+ss, Tuple{table, Tuple{has, Tuple{bottom, _}}}}}:
      +h1 = {Ss.Here{m, r1, e, new, old} : Ss.Here}
      +k1 = {Ss.Here{n, r2, e2, new2, old2} : Ss.Here}
      +end = Rt.Layout.start(y)
      +far = far.of(s, y, below)
      (free.stay(end, h1, k1, low, far, free), (ss, (table.stay(s, ss, y, below, h1, k1, low, still, table), (has.stay(t, u, like, Sa.Rows.mines(rs), ss, end, m, n, low, far, has), (El.still.holds(h1, k1, Re.Frames.tree(Nil{}), Ts.Turn.frame(), still, bottom), spans)))))
