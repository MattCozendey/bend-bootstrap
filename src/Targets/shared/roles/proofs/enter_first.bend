# roles: a helper gets its first row
# ==================================
#
# LEMMA fresh: from what a collection of the empty heap gives, to what Rt.run needs in the first step (Ws.Work.new), with the bytes of the row
# in the memory. LEMMA starts: Rt.alloc comes to this collection.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_bytes.bend as By
import ../../target.bend as T
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl
import ../worker.bend as Wo
import ./collect_room.bend as Cm
import ./collect_run.bend as Cr
import ./collect_start.bend as Cs
import ./collect_talk.bend as Ck2
import ./commands_held.bend as Ch
import ./enter_ends.bend as Ee
import ./enter_free.bend as Ef
import ./enter_low.bend as El
import ./enter_way.bend as Ew
import ./enter_work.bend as Ek
import ./main_run.bend as Mr
import ./mark.bend as Mk
import ./slots_table.bend as St
import ./state.bend as Sa
import ./talk_held.bend as Th
import ./work_row_spec.bend as Wr

def Ws() -> Data:
  List<&2, Nt.Wd>

# no slot stands for something
def none.held(xs: St.Slots(), -m: Ws(), -new: Ch.Spots(), -old: Ch.Spots(), h: Th.Seens.held(Nil{}, xs, m, new, old)) -> {xs == Nil{} : St.Slots()}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} e:
      Empty.absurd({Con{x, rest} == Nil{} : St.Slots()}, e)

def none.table(+xs: St.Slots(), +m: Ws(), +new: Ch.Spots(), +old: Ch.Spots(), +a: Nat, +c: Nat, +h: Th.Table(Nil{}, xs, m, new, old, a, c)) -> Th.Table(Nil{}, Nil{}, m, new, old, a, c):
  %none.held(xs, m, new, old, L.snd(Th.Gaps(xs, m, Nat.add(a, c)), Th.Seens.held(Nil{}, xs, m, new, old), L.snd(St.Table(xs, m, a, c), Gc.And(Th.Gaps(xs, m, Nat.add(a, c)), Th.Seens.held(Nil{}, xs, m, new, old)), h))) : Th.Table(Nil{}, _, m, new, old, a, c)
  h

def none.at(s: Sl.Slots, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Sa.Table.at(s, Nil{}, Ss.Here{m, r, g, new, old})) -> Th.Table(Nil{}, Nil{}, m, new, old, Sl.Slots.states(s), Sl.Slots.most(s)):
  match s h:
    case Sl.Slots{+a, +c} Tuple{+xs, t}:
      none.table(xs, m, new, old, a, c, t)

def nil.next(r: Gc.Regs, +m: Ws(), +cells: Ch.Spots(), h: Ah.Holds(Gc.Tree.leaf{Nt.Wd.nil{}}, m, Nil{}, cells, Gc.Regs.next(r))) -> {Mk.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}:
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, +next} h:
      Ck2.free.back(m, Nil{}, cells, next, Ah.leaf(Nt.Wd.nil{}, m, Nil{}, cells, next, h))

# the talk and the state before the first command
def new.of(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, T.Bytes()>, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), t: Sa.Table.at(s, Nil{}, Ss.Here{m, r, g, new, old}),
  busy: {Nt.Mem.get(m, Wo.Busy.at()) == Nt.Wd.num{0n} : Nt.Wd}, first: {Nt.Mem.get(m, Wo.First.at()) == Nt.Wd.num{0n} : Nt.Wd}, live: Ss.Here.live(x, Ss.Here{m, r, g, new, old}), next: {Mk.Regs.next(r) == Nt.Wd.nil{} : Nt.Wd}, spans: Sa.Spans.at(Ss.Here{m, r, g, new, old})) ->
  Ek.Enter(x, gs, b, s, cs, q, Ro.Talk.new(False{}, rs), Nil{}, Ss.Here{m, r, g, new, old}):
  match s t:
    case Sl.Slots{+a, +c} t:
      (Nil{}, (Sa.Stop.none{}, (Nil{}, (({==}, {==}), Inr{({==}, ({==}, (({==}, ({==}, {==})), ((none.at(Sl.Slots{a, c}, m, r, g, new, old, t), (busy, first)), (live, (next, spans))))))}))))

# LEMMA
def fresh(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Ek.Bls(), +ps: List<&2, Fs.Part>, +gs: List<&2, Nt.Fun>, +u: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, T.Bytes()>, +laid: El.Laid(z, s), +g0: Hp.Eng, +em: {Hp.Eng.max(g0) == max : Nat},
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, +a: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, run1: {res == Nt.Res.ret{Nt.Wd.adr{a}, Cr.St(m, r, g)} : Nt.Res}, h: Ck2.Row(z, s, Ef.First.mem(Nil{}), g0, Gc.Tree.leaf{Nt.Wd.nil{}}, Nil{}, By.len(bs), a, m, r, g)) ->
  Ew.Got(z, bs, e => Ek.Enter(Ek.Fix(z, max, st, ps), gs, u, s, cs, q, Ro.Talk.new(False{}, rs), Nil{}, e), k, n, res):
  (+cells, (+sl, (+fit, (+pg, (+ok, (gr, (spans, (flats, (next, (table, (lows, (+le, (+ao, behind))))))))))))) = h
  +vs = Nt.Bytes.words(bs)
  +i = {Ss.Here{m, r, g, Nil{}, cells} : Ss.Here}
  +m1 = Nt.Mem.put(vs, m, a)
  +sp = {Ee.space(z, fine, By.len(bs), some, a, m, r, g, Nil{}, cells, pg, ok, Unit{}, ao, le, behind) : Ew.Space(z, i, a, By.len(bs))}
  +at = {El.space.start(z, i, a, By.len(bs), sp) : Gc.And(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(z), a))}
  +l40 = K.le.trans(40n, Rt.Layout.start(z), a, El.laid.start(z, s, laid), L.snd(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(z), a), at))
  +low = {Equal.trans(Ws(), Hp.Mem.words(38n, m1, 2n), Hp.Mem.words(38n, m, 2n), Hp.Mem.words(38n, Ef.First.mem(Nil{}), 2n), El.low.row(z, i, a, bs, sp, l40), Ek.low.of(z, s, Ef.First.mem(Nil{}), m, laid, lows)) : El.Low(Ef.First.mem(Nil{}), m1)}
  +live = {(Ee.live.at(z, max, m, r, g, Nil{}, cells, fit, pg, ok, Equal.trans(Nat, Hp.Eng.max(g), Hp.Eng.max(g0), max, Ek.grown.max(g0, g, gr), em)), (%em : Ah.Flats(m, _); flats)) : Ss.Here.live(Ek.Fix(z, max, st, ps), i)}
  +kept = {Ew.row.kept(z, i, a, bs, Mr.Lw{0n, Rt.Layout.start(z)}, sp, (%Equal.sym(Nat, Nat.add(Rt.Layout.start(z), 0n), Rt.Layout.start(z), K.add.zero(Rt.Layout.start(z))) : Gc.Le(_, a); L.snd(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(z), a), at))) : Mr.Kept(i, Ss.Here{m1, r, g, Nil{}, cells}, Mr.Lw{0n, Rt.Layout.start(z)})}
  Inr{Inr{(i, (a, (run1, (sp, new.of(Ek.Fix(z, max, st, ps), gs, u, s, cs, q, rs, m1, r, g, Nil{}, cells,
    El.table.row(z, s, Nil{}, m, r, g, Nil{}, cells, m1, laid, L.fst(Ah.Keeps(m, Nil{}, cells, m1, Nil{}, cells), Ch.First(Rt.Layout.start(z), m, m1), kept), L.snd(Ah.Keeps(m, Nil{}, cells, m1, Nil{}, cells), Ch.First(Rt.Layout.start(z), m, m1), kept), (sl, table)),
    El.low.is(31n, Ef.First.mem(Nil{}), m1, {==}, low, Nt.Wd.num{0n}, {==}), El.low.is(34n, Ef.First.mem(Nil{}), m1, {==}, low, Nt.Wd.num{0n}, {==}),
    El.live.row(Ek.Fix(z, max, st, ps), m, r, g, Nil{}, cells, vs, a, L.fst(Gc.Le(4n, a), Gc.Le(Rt.Layout.start(z), a), at), live), nil.next(r, m, cells, next), Ek.spans.to(r, m1, g, Nil{}, cells, spans))))))}}

# Before
# ------

# the role with the slots in front of its nursery starts later
def start.lt(+y: Rt.Layout, h: Cm.Laid(y)) -> Gc.Le(1n+Rt.Layout.start(y), Rt.Layout.start(Ef.Lay(y))):
  (_, (+e, _)) = h
  +c = U32.to_nat(Sl.Slots.count())
  +one = {{==} : Gc.Le(1n, c)}
  %Equal.sym(Nat, Rt.Layout.start(Ef.Lay(y)), Nat.add(c, Nat.add(Rt.Layout.start(y), c)), e) : Gc.Le(1n+Rt.Layout.start(y), _)
  L.lin([c, Rt.Layout.start(y)], L.P{L.C{1n}, L.V{1n}}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{0n}}}, [L.F{L.C{1n}, L.V{0n}}], (one, Unit{}), {==})

def Eng(+y: Rt.Layout, +max: Nat, +oks: List<&2, Bool>) -> Hp.Eng:
  Hp.Eng{Rt.Layout.pages(y), max, oks}

# LEMMA: the first call of Rt.alloc
def starts(+q: Nat, +u: Nat, +y: Rt.Layout, +laid: Cm.Laid(y), +l40: Gc.Le(40n, Nat.mul(Rt.Layout.pages(y), Nt.Page.words())), +fs: Cr.Fs(), +found: Ef.Found(fs, u, y), +b: Nat, +max: Nat, +oks: List<&2, Bool>) ->
  {Gc.Fn.run(1n+q, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Gc.Start.state(y, max, oks), fs) == Cs.Collect(q, Wo.Code.alloc(u), b, Ef.First.mem(Nil{}), Cm.First.regs(y), Eng(y, max, oks), fs) : Nt.Res}:
  +full = Nat.add(Rt.Layout.slack(y), Rt.Layout.old(y))
  Ef.first.run(q, u, y, fs, found, b, Nil{}, Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.old(y)}, Nt.Wd.adr{full}, Rt.Layout.old(y), full, Nat.mul(Rt.Layout.pages(y), Nt.Page.words()), Nt.Wd.nil{}, Eng(y, max, oks), {==}, start.lt(y, laid), l40)
