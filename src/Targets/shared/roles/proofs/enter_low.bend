# roles: what a helper keeps when only its cells move
# ====================================================
#
# Between two steps of a helper (Sa.Work.rests) its low words and its slots say what it does. LEMMA move: another heap with the same low
# words, whose slots, Reg.next and bottom frame stand for the same, is between the same two steps. LEMMA row: so is the heap with the bytes
# of a row in it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./commands_held.bend as Ch
import ./enter_way.bend as Ew
import ./main_run.bend as Mr
import ./mark.bend as Mk
import ./slots_table.bend as St
import ./state.bend as Sa
import ./talk_held.bend as Th

def Ws() -> Data:
  List<&2, Nt.Wd>

# The words 2 to 39
# -----------------

def Low(+m: Ws(), +n: Ws()) -> Data:
  {Hp.Mem.words(38n, n, 2n) == Hp.Mem.words(38n, m, 2n) : Ws()}

def low.at(+i: Nat, +m: Ws(), +n: Ws(), +lt: Gc.Le(1n+i, 38n), h: Low(m, n)) -> {Nt.Mem.get(n, Nat.add(i, 2n)) == Nt.Mem.get(m, Nat.add(i, 2n)) : Nt.Wd}:
  Ch.words.at(38n, i, m, n, 2n, lt, h)

# the word at 2 + i is v in n as in m
def low.is(+i: Nat, +m: Ws(), +n: Ws(), +lt: Gc.Le(1n+i, 38n), +h: Low(m, n), +v: Nt.Wd, e: {Nt.Mem.get(m, Nat.add(i, 2n)) == v : Nt.Wd}) -> {Nt.Mem.get(n, Nat.add(i, 2n)) == v : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(n, Nat.add(i, 2n)), Nt.Mem.get(m, Nat.add(i, 2n)), v, low.at(i, m, n, lt, h), e)

def busy.stays(run: List<&2, Th.Call>, +m: Ws(), +n: Ws(), +h: Low(m, n), b: Th.Busy.has(run, m)) -> Th.Busy.has(run, n):
  match run b:
    case Nil{} b:
      low.is(31n, m, n, {==}, h, Nt.Wd.num{0n}, b)
    case Con{Th.Call{U32{+w}, _}, Nil{}} Tuple{e, f}:
      (low.is(31n, m, n, {==}, h, Nt.Wd.num{1n}, e), low.is(30n, m, n, {==}, h, Nt.Wd.u32{w}, f))
    case Con{_, Con{_, _}} e:
      e

def last.stays(qs: Th.Nexts(), +m: Ws(), +n: Ws(), +h: Low(m, n), b: Th.Last.has(qs, m)) -> Th.Last.has(qs, n):
  match qs b:
    case Nil{} _:
      Unit{}
    case Con{+q, +rest} e:
      low.is(35n, m, n, {==}, h, Nt.Wd.num{Th.Nexts.last(Con{q, rest}, 0n)}, e)

def made.stays(run: List<&2, Th.Call>, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +n: Ws(), +s: Gc.Regs, +i: Hp.Eng, +new2: Ch.Spots(), +old2: Ch.Spots(), +h: Low(m, n), b: Sa.Made.at(run, Ss.Here{m, r, g, new, old})) -> Sa.Made.at(run, Ss.Here{n, s, i, new2, old2}):
  match run b:
    case Nil{} _:
      Unit{}
    case Con{_, _} Tuple{+k, Tuple{e, small}}:
      (k, (low.is(36n, m, n, {==}, h, Nt.Wd.num{k}, e), small))

def has.stays(t: Ro.Talk, +cs: List<&2, Cu.Cut>, +run: List<&2, Th.Call>, +ds: List<&2, Th.Call>, +qs: Th.Nexts(), +ss: Th.Seens(), +m: Ws(), +n: Ws(), +h: Low(m, n), b: Th.Worker.has(t, cs, run, ds, qs, ss, m)) -> Th.Worker.has(t, cs, run, ds, qs, ss, n):
  match t b:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{got, Tuple{names, Tuple{Tuple{busy, Tuple{first, last}}, more}}}:
      (got, (names, ((busy.stays(run, m, n, h, busy), (low.is(34n, m, n, {==}, h, Nt.Wd.num{Th.Nexts.first(qs)}, first), last.stays(qs, m, n, h, last))), more)))

# Another heap
# ------------

# the parts of Sa.Work.rests that a collection does not make again, for a role with the cuts cs and the blocks bs
def Same(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+m, +g, +e, +new, +old}:
      Gc.And(Sa.Made.at(run, Ss.Here{m, g, e, new, old}), Gc.And(Th.Worker.has(t, cs, run, Nil{}, qs, ss, m), Sa.Stop.fine(run, c, cs, bs, us)))

# those that a heap has itself
def Own(+x: Ss.Fix, +s: Sl.Slots, +b: Nat, +c: Sa.Stop, +ss: Th.Seens(), +h: Ss.Here) -> Data:
  Gc.And(Sa.Table.at(s, ss, h), Gc.And(Sa.Floor.at(h), Gc.And(Ss.Here.live(x, h), Sa.Next.holds(h, Sa.Stop.tree(b, c)))))

def Here.low(h: Ss.Here, k: Ss.Here) -> Data:
  match h k:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _}:
      Low(m, n)

# LEMMA
def move(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), h: Ss.Here, k: Ss.Here,
  low: Here.low(h, k), same: Same(cs, Ss.Fix.bs(x), t, us, run, c, qs, ss, h), own: Own(x, s, b, c, ss, k)) -> Sa.Work.rests(Sa.Role{x, gs, b, s, cs, q}, t, us, run, c, qs, k):
  match h k low same own:
    case Ss.Here{+m, +g, +e, +new, +old} Ss.Here{+n, +g2, +e2, +new2, +old2} +low Tuple{made, Tuple{has, fine}} Tuple{table, Tuple{floor, Tuple{live, next}}}:
      ((made.stays(run, m, g, e, new, old, n, g2, e2, new2, old2, low, made), (ss, (table, (has.stays(t, cs, run, Nil{}, qs, ss, m, n, low, has), floor)))), (fine, (live, next)))

# and back: what rests has
def Parts(+x: Ss.Fix, +s: Sl.Slots, +b: Nat, +cs: List<&2, Cu.Cut>, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +h: Ss.Here) -> Data:
  Hp.Ex(Th.Seens(), ss => Gc.And(Same(cs, Ss.Fix.bs(x), t, us, run, c, qs, ss, h), Own(x, s, b, c, ss, h)))

def parts(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), h: Ss.Here, r: Sa.Work.rests(Sa.Role{x, gs, b, s, cs, q}, t, us, run, c, qs, h)) -> Parts(x, s, b, cs, t, us, run, c, qs, h):
  match h r:
    case Ss.Here{+m, +g, +e, +new, +old} Tuple{Tuple{made, Tuple{+ss, Tuple{table, Tuple{has, floor}}}}, Tuple{fine, Tuple{live, next}}}:
      (ss, ((made, (has, fine)), (table, (floor, (live, next)))))

# With the bytes of a row
# -----------------------

def space.start(+y: Rt.Layout, h: Ss.Here, +a: Nat, +n: Nat, s: Ew.Space(y, h, a, n)) -> Gc.And(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(y), a)):
  match h s:
    case Ss.Here{_, _, _, _, _} Tuple{p, _}:
      p

# the slots s are before the nursery of y, and past the low words
def Laid(+y: Rt.Layout, s: Sl.Slots) -> Data:
  match s:
    case Sl.Slots{+a, +c}:
      Gc.And(Gc.Le(40n, a), Gc.Le(Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y)))

def laid.start(+y: Rt.Layout, s: Sl.Slots, h: Laid(y, s)) -> Gc.Le(40n, Rt.Layout.start(y)):
  match s h:
    case Sl.Slots{+a, +c} Tuple{lo, le}:
      K.le.trans(40n, a, Rt.Layout.start(y), lo, K.le.trans(a, Nat.add(c, Nat.add(a, c)), Rt.Layout.start(y), K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), le))

# the parts of Own, one for each
def table.row(+y: Rt.Layout, s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +n: Ws(), +laid: Laid(y, s), +keeps: Ah.Keeps(m, new, old, n, new, old), +stay: Ch.First(Rt.Layout.start(y), m, n), h: Sa.Table.at(s, ss, Ss.Here{m, r, g, new, old})) ->
  Sa.Table.at(s, ss, Ss.Here{n, r, g, new, old}):
  match s laid h:
    case Sl.Slots{+a, +c} Tuple{+lo, +le} Tuple{+xs, t}:
      (xs, Ch.table.first(ss, xs, Rt.Layout.start(y), m, new, old, n, new, old, a, c, K.le.trans(32n, 40n, a, {==}, lo), le, stay, keeps, t))

def live.row(x: Ss.Fix, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +vs: Ws(), +a: Nat, +low: Gc.Le(4n, a), h: Ss.Here.live(x, Ss.Here{m, r, g, new, old})) -> Ss.Here.live(x, Ss.Here{Nt.Mem.put(vs, m, a), r, g, new, old}):
  match x h:
    case Ss.Fix{_, _, +max, _, _} Tuple{l, f}:
      (l, Ah.flats.put(vs, m, a, max, low, f))

def spans.row(+m: Ws(), r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +n: Ws(), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) -> Sa.Spans.at(Ss.Here{n, r, g, new, old}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def own.row(+y: Rt.Layout, +x: Ss.Fix, +s: Sl.Slots, +b: Nat, +c: Sa.Stop, +ss: Th.Seens(), +laid: Laid(y, s), h: Ss.Here, +a: Nat, +bs: T.Bytes(), +sp: Ew.Space(y, h, a, By.len(bs)), own: Own(x, s, b, c, ss, h)) -> Own(x, s, b, c, ss, Ew.Here.row(h, a, bs)):
  match h sp own:
    case Ss.Here{+m, +r, +g, +new, +old} +sp Tuple{table, Tuple{Tuple{bottom, spans}, Tuple{live, next}}}:
      +at = {space.start(y, Ss.Here{m, r, g, new, old}, a, By.len(bs), sp) : Gc.And(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(y), a))}
      +st = Rt.Layout.start(y)
      +n = Nt.Mem.put(Nt.Bytes.words(bs), m, a)
      +k = {Ew.row.kept(y, Ss.Here{m, r, g, new, old}, a, bs, Mr.Lw{0n, st}, sp, (%Equal.sym(Nat, Nat.add(st, 0n), st, K.add.zero(st)) : Gc.Le(_, a); L.snd(Gc.Le(4n, a), Gc.Le(st, a), at))) : Mr.Kept(Ss.Here{m, r, g, new, old}, Ss.Here{n, r, g, new, old}, Mr.Lw{0n, st})}
      +keeps = {L.fst(Ah.Keeps(m, new, old, n, new, old), Ch.First(st, m, n), k) : Ah.Keeps(m, new, old, n, new, old)}
      (table.row(y, s, ss, m, r, g, new, old, n, laid, keeps, L.snd(Ah.Keeps(m, new, old, n, new, old), Ch.First(st, m, n), k), table), ((Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new, old, keeps, Ts.Turn.frame(), bottom), spans.row(m, r, g, new, old, n, spans)),
        (live.row(x, m, r, g, new, old, Nt.Bytes.words(bs), a, L.fst(Gc.Le(4n, a), Gc.Le(st, a), at), live), Ah.keep(Sa.Stop.tree(b, c), m, new, old, n, new, old, keeps, Mk.Regs.next(r), next))))

def low.row(+y: Rt.Layout, h: Ss.Here, +a: Nat, +bs: T.Bytes(), +sp: Ew.Space(y, h, a, By.len(bs)), +l40: Gc.Le(40n, a)) -> Here.low(h, Ew.Here.row(h, a, bs)):
  match h sp:
    case Ss.Here{+m, +r, +g, +new, +old} +sp:
      L.snd(Ah.Keeps(m, new, old, Nt.Mem.put(Nt.Bytes.words(bs), m, a), new, old), Low(m, Nt.Mem.put(Nt.Bytes.words(bs), m, a)), Ew.row.kept(y, Ss.Here{m, r, g, new, old}, a, bs, Mr.Lw{2n, 38n}, sp, l40))

def low.trans(h: Ss.Here, i: Ss.Here, k: Ss.Here, a: Here.low(h, i), b: Here.low(i, k)) -> Here.low(h, k):
  match h i k:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _} Ss.Here{+o, _, _, _, _}:
      Equal.trans(Ws(), Hp.Mem.words(38n, o, 2n), Hp.Mem.words(38n, n, 2n), Hp.Mem.words(38n, m, 2n), b, a)

# LEMMA: h is what rests was true of, i the heap with room for the row, whose bytes are bs
def row(+y: Rt.Layout, +x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), +laid: Laid(y, s), +h: Ss.Here, +i: Ss.Here,
  low: Here.low(h, i), same: Same(cs, Ss.Fix.bs(x), t, us, run, c, qs, ss, h), own: Own(x, s, b, c, ss, i), +a: Nat, +bs: T.Bytes(), +sp: Ew.Space(y, i, a, By.len(bs))) -> Sa.Work.rests(Sa.Role{x, gs, b, s, cs, q}, t, us, run, c, qs, Ew.Here.row(i, a, bs)):
  +at = {space.start(y, i, a, By.len(bs), sp) : Gc.And(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(y), a))}
  +l40 = K.le.trans(40n, Rt.Layout.start(y), a, laid.start(y, s, laid), L.snd(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(y), a), at))
  move(x, gs, b, s, cs, q, t, us, run, c, qs, ss, h, Ew.Here.row(i, a, bs), low.trans(h, i, Ew.Here.row(i, a, bs), low, low.row(y, i, a, bs, sp, l40)), same, own.row(y, x, s, b, c, ss, laid, i, a, bs, sp, own))
