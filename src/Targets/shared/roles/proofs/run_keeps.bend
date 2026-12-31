# What a helper keeps while the program runs
# ==========================================
#
# A block of the program and the functions of the runtime make cells and move Reg.hp up. They write no word from the address 24 to the first cell, and
# no word of a cell that was there (After). So a helper still has its slots, its queue, its counters and the calls that are done.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Tu
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./low_kept.bend as Lo
import ./mark.bend as Mk
import ./slots_table.bend as Tb
import ./state.bend as Sa
import ./talk_held.bend as Th
import ./talk_slots.bend as Ts

def Ws() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# Words
# -----

def Head(l: Ws()) -> Nt.Wd:
  match l:
    case Nil{}:
      Nt.Wd.nil{}
    case Con{x, _}:
      x

def Tail(l: Ws()) -> Ws():
  match l:
    case Nil{}:
      Nil{}
    case Con{_, r}:
      r

# n words are the same from a on
def Eq(+n: Nat, +m0: Ws(), +m: Ws(), +a: Nat) -> Data:
  {Hp.Mem.words(n, m, a) == Hp.Mem.words(n, m0, a) : Ws()}

def eq.hd(+n: Nat, +m0: Ws(), +m: Ws(), +a: Nat, h: Eq(1n+n, m0, m, a)) -> {Nt.Mem.get(m, a) == Nt.Mem.get(m0, a) : Nt.Wd}:
  Equal.cong(Ws(), Nt.Wd, l => Head(l), Hp.Mem.words(1n+n, m, a), Hp.Mem.words(1n+n, m0, a), h)

def eq.tl(+n: Nat, +m0: Ws(), +m: Ws(), +a: Nat, h: Eq(1n+n, m0, m, a)) -> Eq(n, m0, m, 1n+a):
  Equal.cong(Ws(), Ws(), l => Tail(l), Hp.Mem.words(1n+n, m, a), Hp.Mem.words(1n+n, m0, a), h)

def eq.con(+n: Nat, +m0: Ws(), +m: Ws(), +a: Nat, x: {Nt.Mem.get(m, a) == Nt.Mem.get(m0, a) : Nt.Wd}, xs: Eq(n, m0, m, 1n+a)) -> Eq(1n+n, m0, m, a):
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, a), Nt.Mem.get(m0, a), x) : {Con{_, Hp.Mem.words(n, m, 1n+a)} == Hp.Mem.words(1n+n, m0, a) : Ws()}
  %Equal.sym(Ws(), Hp.Mem.words(n, m, 1n+a), Hp.Mem.words(n, m0, 1n+a), xs) : {Con{Nt.Mem.get(m0, a), _} == Hp.Mem.words(1n+n, m0, a) : Ws()}
  {==}

def eq.take(n: Nat, k: Nat, +m0: Ws(), +m: Ws(), +a: Nat, le: Gc.Le(n, k), +h: Eq(k, m0, m, a)) -> Eq(n, m0, m, a):
  match n k:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff(Eq(1n+p, m0, m, a), le)
    case 1n+(+p) 1n+(+q):
      eq.con(p, m0, m, a, eq.hd(q, m0, m, a, h), eq.take(p, q, m0, m, 1n+a, le, eq.tl(q, m0, m, a, h)))

# n words from the word j on
def eq.sub(j: Nat, k: Nat, +n: Nat, +m0: Ws(), +m: Ws(), +a: Nat, le: Gc.Le(Nat.add(j, n), k), +h: Eq(k, m0, m, a)) -> Eq(n, m0, m, Nat.add(j, a)):
  match j k:
    case 0n +k0:
      eq.take(n, k0, m0, m, a, le, h)
    case 1n+(+p) 0n:
      K.ff(Eq(n, m0, m, Nat.add(1n+p, a)), le)
    case 1n+(+p) 1n+(+q):
      %K.add.succ(p, a) : Eq(n, m0, m, _)
      eq.sub(p, q, n, m0, m, 1n+a, le, eq.tl(q, m0, m, a, h))

# the word j from 24 on
def low(+j: Nat, +k: Nat, +m0: Ws(), +m: Ws(), +le: Gc.Le(Nat.add(j, 1n), k), +h: Lo.Same(k, m0, m)) -> {Nt.Mem.get(m, Nat.add(j, 24n)) == Nt.Mem.get(m0, Nat.add(j, 24n)) : Nt.Wd}:
  eq.hd(0n, m0, m, Nat.add(j, 24n), eq.sub(j, k, 1n, m0, m, 24n, le, h))

# the low words of a role are the first 16
def few(+j: Nat, +k: Nat, +m0: Ws(), +m: Ws(), +w: Nt.Wd, +lo: {Nat.is_le(Nat.add(j, 1n), 16n) == True{} : Bool}, +le: Gc.Le(16n, k), +h: Lo.Same(k, m0, m), e: {Nt.Mem.get(m0, Nat.add(j, 24n)) == w : Nt.Wd}) -> {Nt.Mem.get(m, Nat.add(j, 24n)) == w : Nt.Wd}:
  %Equal.sym(Nt.Wd, Nt.Mem.get(m, Nat.add(j, 24n)), Nt.Mem.get(m0, Nat.add(j, 24n)), low(j, k, m0, m, K.le.trans(Nat.add(j, 1n), 16n, k, lo, le), h)) : {_ == w : Nt.Wd}
  e

# Slots
# -----

def slot(x: Tb.Slot(), +m0: Ws(), +m: Ws(), +s: Nat, +v: Nat, +es: {Nt.Mem.get(m, s) == Nt.Mem.get(m0, s) : Nt.Wd}, +ev: {Nt.Mem.get(m, v) == Nt.Mem.get(m0, v) : Nt.Wd}, h: Tb.Slot.in(x, m0, s, v)) -> Tb.Slot.in(x, m, s, v):
  match x h:
    case None{} e:
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, s), Nt.Mem.get(m0, s), es) : {_ == Nt.Wd.num{0n} : Nt.Wd}
      e
    case Some{Tb.Full{+t, +w}} Tuple{a, b}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, s), Nt.Mem.get(m0, s), es) : {_ == Nt.Wd.num{1n+t} : Nt.Wd}; a), (%Equal.sym(Nt.Wd, Nt.Mem.get(m, v), Nt.Mem.get(m0, v), ev) : {_ == w : Nt.Wd}; b))

def has(xs: Tb.Slots(), +m0: Ws(), +m: Ws(), +s: Nat, +v: Nat, +es: Eq(Tb.Len(xs), m0, m, s), +ev: Eq(Tb.Len(xs), m0, m, v), h: Tb.Has(xs, m0, s, v)) -> Tb.Has(xs, m, s, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +r} Tuple{a, b}:
      (slot(x, m0, m, s, v, eq.hd(Tb.Len(r), m0, m, s, es), eq.hd(Tb.Len(r), m0, m, v, ev), a), has(r, m0, m, 1n+s, 1n+v, eq.tl(Tb.Len(r), m0, m, s, es), eq.tl(Tb.Len(r), m0, m, v, ev), b))

def gaps(xs: Tb.Slots(), +m0: Ws(), +m: Ws(), +v: Nat, +ev: Eq(Tb.Len(xs), m0, m, v), h: Th.Gaps(xs, m0, v)) -> Th.Gaps(xs, m, v):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{None{}, +r} Tuple{a, b}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m, v), Nt.Mem.get(m0, v), eq.hd(Tb.Len(r), m0, m, v, ev)) : {_ == Nt.Wd.nil{} : Nt.Wd}; a), gaps(r, m0, m, 1n+v, eq.tl(Tb.Len(r), m0, m, v, ev), b))
    case Con{Some{_}, +r} b:
      gaps(r, m0, m, 1n+v, eq.tl(Tb.Len(r), m0, m, v, ev), b)

# the k words from 24 on have the low words, and the slots s
def Covers(+k: Nat, s: Sl2.Slots) -> Data:
  match s:
    case Sl2.Slots{+a, +c}:
      Gc.And(Gc.Le(16n, k), Hp.Ex(Nat, d => Gc.And({a == Nat.add(d, 24n) : Nat}, Gc.Le(Nat.add(Nat.add(d, c), c), k))))

def values.at(+d: Nat, +c: Nat) -> {Nat.add(Nat.add(d, c), 24n) == Nat.add(Nat.add(d, 24n), c) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(d, 24n), c), Nat.add(d, Nat.add(24n, c)), K.add.assoc(d, 24n, c)) : {Nat.add(Nat.add(d, c), 24n) == _ : Nat}
  %K.add.comm(c, 24n) : {Nat.add(Nat.add(d, c), 24n) == Nat.add(d, _) : Nat}
  K.add.assoc(d, c, 24n)

def table.at(+k: Nat, +d: Nat, +c: Nat, +le: Gc.Le(16n, k), +fit: Gc.Le(Nat.add(Nat.add(d, c), c), k), +ss: Th.Seens(), +xs: Tb.Slots(), +m0: Ws(), +new: Spots(), +old: Spots(), +m: Ws(), +new2: Spots(), +old2: Spots(), +kp: Ah.Keeps(m0, new, old, m, new2, old2), +same: Lo.Same(k, m0, m),
  h: Th.Table(ss, xs, m0, new, old, Nat.add(d, 24n), c)) -> Th.Table(ss, xs, m, new2, old2, Nat.add(d, 24n), c):
  ((u, (+n, hs)), (g, z)) = h
  +l = Tb.Len(xs)
  +dc = Nat.add(d, c)
  +a1 = K.le.trans(Nat.add(d, l), dc, k, K.le.mono(d, l, c, n), K.le.trans(dc, Nat.add(dc, c), k, K.le.add(dc, c), fit))
  +a2 = K.le.trans(Nat.add(dc, l), Nat.add(dc, c), k, K.le.mono(dc, l, c, n), fit)
  +es = eq.sub(d, k, l, m0, m, 24n, a1, same)
  +ev = {(%values.at(d, c) : Eq(l, m0, m, _); eq.sub(dc, k, l, m0, m, 24n, a2, same)) : Eq(l, m0, m, Nat.add(Nat.add(d, 24n), c))}
  ((few(7n, k, m0, m, Nt.Wd.num{l}, {==}, le, same, u), (n, has(xs, m0, m, Nat.add(d, 24n), Nat.add(Nat.add(d, 24n), c), es, ev, hs))), (gaps(xs, m0, m, Nat.add(Nat.add(d, 24n), c), ev, g), Ts.held.keep(ss, xs, m0, new, old, m, new2, old2, kp, z)))

# The heap
# --------

# the run goes from the heap h0 to h: the k words from 24 on are the same, the cells stay, and Reg.hp does not go down
def After(+k: Nat, h0: Ss.Here, h: Ss.Here) -> Data:
  match h0 h:
    case Ss.Here{+m0, +r, _, +new, +old} Ss.Here{+m, +s, _, +new2, +old2}:
      Gc.And(Ah.Keeps(m0, new, old, m, new2, old2), Gc.And(Lo.Same(k, m0, m), Hp.Ex(Nat, b => Gc.And({s == Hp.Regs.at(r, b) : Gc.Regs}, Gc.Le(Gc.Regs.hp(r), b)))))

# a low word stays
def low.at(+j: Nat, +k: Nat, h0: Ss.Here, h: Ss.Here, +n: Nat, +lo: {Nat.is_le(Nat.add(j, 1n), 16n) == True{} : Bool}, +le: Gc.Le(16n, k), a: After(k, h0, h), e: Sa.Low.at(h0, Nat.add(j, 24n), n)) -> Sa.Low.at(h, Nat.add(j, 24n), n):
  match h0 h a:
    case Ss.Here{+m0, _, _, _, _} Ss.Here{+m, _, _, _, _} Tuple{_, Tuple{+s, _}}:
      few(j, k, m0, m, Nt.Wd.num{n}, lo, le, s, e)

def made(run: List<&2, Th.Call>, +k: Nat, +h0: Ss.Here, +h: Ss.Here, +le: Gc.Le(16n, k), +a: After(k, h0, h), w: Sa.Made.at(run, h0)) -> Sa.Made.at(run, h):
  match run w:
    case Nil{} _:
      Unit{}
    case Con{_, _} Tuple{+m, Tuple{e, s}}:
      (m, (low.at(14n, k, h0, h, m, {==}, le, a, e), s))

def base.of(+m0: Ws(), +m: Ws(), r: Gc.Regs, +g0: Hp.Eng, +g: Hp.Eng, +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +k: Nat, +b: Nat, +le: Gc.Le(16n, k), +s: Lo.Same(k, m0, m), +up: Gc.Le(Gc.Regs.hp(r), b), h: Sa.Base.at(Ss.Here{m0, r, g0, new, old})) -> Sa.Base.at(Ss.Here{m, Hp.Regs.at(r, b), g, new2, old2}):
  match r up h:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} +up Tuple{+a, Tuple{e, l}}:
      (a, (few(15n, k, m0, m, Nt.Wd.adr{a}, {==}, le, s, e), K.le.trans(a, hp, b, l, up)))

def base(+k: Nat, h0: Ss.Here, h: Ss.Here, +le: Gc.Le(16n, k), a: After(k, h0, h), w: Sa.Base.at(h0)) -> Sa.Base.at(h):
  match h0 h a:
    case Ss.Here{+m0, +r, +g0, +new, +old} Ss.Here{+m, +s, +g, +new2, +old2} Tuple{_, Tuple{+e, Tuple{+b, Tuple{+q, +up}}}}:
      %Equal.sym(Gc.Regs, s, Hp.Regs.at(r, b), q) : Sa.Base.at(Ss.Here{m, _, g, new2, old2})
      base.of(m0, m, r, g0, g, new, old, new2, old2, k, b, le, e, up, w)

def floor.of(+m0: Ws(), +m: Ws(), r: Gc.Regs, +g0: Hp.Eng, +g: Hp.Eng, +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +b: Nat, +kp: Ah.Keeps(m0, new, old, m, new2, old2), h: Sa.Floor.at(Ss.Here{m0, r, g0, new, old})) -> Sa.Floor.at(Ss.Here{m, Hp.Regs.at(r, b), g, new2, old2}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} Tuple{f, s}:
      (Ah.keep(Re.Frames.tree(Nil{}), m0, new, old, m, new2, old2, kp, Tu.Turn.frame(), f), s)

def floor(+k: Nat, h0: Ss.Here, h: Ss.Here, a: After(k, h0, h), w: Sa.Floor.at(h0)) -> Sa.Floor.at(h):
  match h0 h a:
    case Ss.Here{+m0, +r, +g0, +new, +old} Ss.Here{+m, +s, +g, +new2, +old2} Tuple{+kp, Tuple{_, Tuple{+b, Tuple{+q, _}}}}:
      %Equal.sym(Gc.Regs, s, Hp.Regs.at(r, b), q) : Sa.Floor.at(Ss.Here{m, _, g, new2, old2})
      floor.of(m0, m, r, g0, g, new, old, new2, old2, b, kp, w)

def next.of(+m0: Ws(), +m: Ws(), r: Gc.Regs, +new: Spots(), +old: Spots(), +new2: Spots(), +old2: Spots(), +b: Nat, +z: Gc.Tree, +kp: Ah.Keeps(m0, new, old, m, new2, old2), h: Ah.Holds(z, m0, new, old, Mk.Regs.next(r))) -> Ah.Holds(z, m, new2, old2, Mk.Regs.next(Hp.Regs.at(r, b))):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, +w} h:
      Ah.keep(z, m0, new, old, m, new2, old2, kp, w, h)

def next(+k: Nat, h0: Ss.Here, h: Ss.Here, +z: Gc.Tree, a: After(k, h0, h), w: Sa.Next.holds(h0, z)) -> Sa.Next.holds(h, z):
  match h0 h a:
    case Ss.Here{+m0, +r, _, +new, +old} Ss.Here{+m, +s, _, +new2, +old2} Tuple{+kp, Tuple{_, Tuple{+b, Tuple{+q, _}}}}:
      %Equal.sym(Gc.Regs, s, Hp.Regs.at(r, b), q) : Ah.Holds(z, m, new2, old2, Mk.Regs.next(_))
      next.of(m0, m, r, new, old, new2, old2, b, z, kp, w)

def table(+k: Nat, s: Sl2.Slots, h0: Ss.Here, h: Ss.Here, +ss: Th.Seens(), cv: Covers(k, s), a: After(k, h0, h), w: Sa.Table.at(s, ss, h0)) -> Sa.Table.at(s, ss, h):
  match s h0 h cv a w:
    case Sl2.Slots{+at, +c} Ss.Here{+m0, _, _, +new, +old} Ss.Here{+m, _, _, +new2, +old2} Tuple{+le, Tuple{+d, Tuple{+e, +fit}}} Tuple{+kp, Tuple{+same, _}} Tuple{+xs, t}:
      (xs, (%Equal.sym(Nat, at, Nat.add(d, 24n), e) : Th.Table(ss, xs, m, new2, old2, _, c);
        table.at(k, d, c, le, fit, ss, xs, m0, new, old, m, new2, old2, kp, same, (%e : Th.Table(ss, xs, m0, new, old, _, c); t))))

# What a helper keeps
# -------------------

def busy(run: List<&2, Th.Call>, +k: Nat, +m0: Ws(), +m: Ws(), +le: Gc.Le(16n, k), +same: Lo.Same(k, m0, m), w: Th.Busy.has(run, m0)) -> Th.Busy.has(run, m):
  match run w:
    case Nil{} e:
      few(9n, k, m0, m, Nt.Wd.num{0n}, {==}, le, same, e)
    case Con{Th.Call{U32{+t}, _}, Nil{}} Tuple{a, b}:
      (few(9n, k, m0, m, Nt.Wd.num{1n}, {==}, le, same, a), few(8n, k, m0, m, Nt.Wd.u32{t}, {==}, le, same, b))
    case Con{Th.Call{U32{+t}, +o}, Con{+c, +r}} e:
      Empty.absurd(Th.Busy.has(Con{Th.Call{U32{t}, o}, Con{c, r}}, m), e)

def last(qs: Th.Nexts(), +k: Nat, +m0: Ws(), +m: Ws(), +le: Gc.Le(16n, k), +same: Lo.Same(k, m0, m), w: Th.Last.has(qs, m0)) -> Th.Last.has(qs, m):
  match qs w:
    case Nil{} _:
      Unit{}
    case Con{+q, +r} e:
      few(13n, k, m0, m, Nt.Wd.num{Th.Nexts.last(Con{q, r}, 0n)}, {==}, le, same, e)

def worker(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +k: Nat, +m0: Ws(), +m: Ws(), +le: Gc.Le(16n, k), +same: Lo.Same(k, m0, m), w: Th.Worker.has(t, cs, run, ds, qs, ss, m0)) -> Th.Worker.has(t, cs, run, ds, qs, ss, m):
  match t w:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{Tuple{c, Tuple{d, e}}, f}}}:
      (a, (b, ((busy(run, k, m0, m, le, same, c), (few(12n, k, m0, m, Nt.Wd.num{Th.Nexts.first(qs)}, {==}, le, same, d), last(qs, k, m0, m, le, same, e))), f)))

def keeps.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +u: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +k: Nat, h0: Ss.Here, h: Ss.Here, +cv: Covers(k, s), +le: Gc.Le(16n, k), +a: After(k, h0, h), w: Sa.Work.keeps(Sa.Role{x, gs, u, s, cs, q}, t, run, ds, qs, h0)) ->
  Sa.Work.keeps(Sa.Role{x, gs, u, s, cs, q}, t, run, ds, qs, h):
  match h0 h a w:
    case Ss.Here{+m0, +r, +g0, +new, +old} Ss.Here{+m, +r2, +g, +new2, +old2} Tuple{+kp, Tuple{+same, +up}} Tuple{md, Tuple{+ss, Tuple{tb, Tuple{wk, fl}}}}:
      +j0 = {Ss.Here{m0, r, g0, new, old} : Ss.Here}
      +j = {Ss.Here{m, r2, g, new2, old2} : Ss.Here}
      +b = {(kp, (same, up)) : After(k, j0, j)}
      (made(run, k, j0, j, le, b, md), (ss, (table(k, s, j0, j, ss, cv, b, tb), (worker(t, cs, run, ds, qs, ss, k, m0, m, le, same, wk), floor(k, j0, j, b, fl)))))

def covers.few(+k: Nat, s: Sl2.Slots, h: Covers(k, s)) -> Gc.Le(16n, k):
  match s h:
    case Sl2.Slots{_, _} Tuple{a, _}:
      a

def Role.slots(r: Sa.Role) -> Sl2.Slots:
  match r:
    case Sa.Role{_, _, _, s, _, _}:
      s

# FACT
def keeps(r: Sa.Role, +t: Ro.Talk, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +k: Nat, +h0: Ss.Here, +h: Ss.Here, +cv: Covers(k, Role.slots(r)), +a: After(k, h0, h), w: Sa.Work.keeps(r, t, run, ds, qs, h0)) -> Sa.Work.keeps(r, t, run, ds, qs, h):
  match r:
    case Sa.Role{+x, +gs, +u, +s, +cs, +q}:
      keeps.of(x, gs, u, s, cs, q, t, run, ds, qs, k, h0, h, cv, covers.few(k, s, cv), a, w)

# FACT
def counts(+ds: List<&2, Th.Call>, +k: Nat, +h0: Ss.Here, +h: Ss.Here, +le: Gc.Le(16n, k), +a: After(k, h0, h), w: Sa.Counts.at(ds, h0)) -> Sa.Counts.at(ds, h):
  ((d, dl), ((+i, (e, el)), b)) = w
  ((low.at(10n, k, h0, h, List.length(&2, Th.Call, ds), {==}, le, a, d), dl), ((i, (low.at(11n, k, h0, h, i, {==}, le, a, e), el)), base(k, h0, h, le, a, b)))

# FACT
def dones(+ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +k: Nat, +h0: Ss.Here, +h: Ss.Here, +a: After(k, h0, h), w: Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h0, z)))) -> Hp.Ex(Gc.Tree, z => Gc.And(Sa.Dones.tree(ds, vs, z), Sa.Next.holds(h, z))):
  (+z, (d, n)) = w
  (z, (d, next(k, h0, h, z, a, n)))
