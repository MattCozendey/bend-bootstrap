# roles: a helper gets its row between two steps
# ==============================================
#
# LEMMA free, LEMMA moved: from what is true between two steps of a helper (Sa.Work.rests) and what Rt.alloc gave, to what Rt.run needs
# (Ws.Work.steps) with the bytes of the row in the memory. y: the layout of the target.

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
import ../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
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
import ./collect_bottom.bend as Cb
import ./collect_keeps.bend as Ck
import ./collect_role.bend as Cl
import ./collect_run.bend as Cr
import ./collect_start.bend as Cs
import ./collect_table.bend as Ct
import ./collect_talk.bend as Ck2
import ./commands_held.bend as Ch
import ./enter_ends.bend as Ee
import ./enter_low.bend as El
import ./enter_way.bend as Ew
import ./main_row_spec.bend as Ms
import ./mark.bend as Mk
import ./state.bend as Sa
import ./talk_held.bend as Th
import ./work_row_spec.bend as Wr

def Ws() -> Data:
  List<&2, Nt.Wd>

def Bls() -> Data:
  List<&2, Fl.Block>

# the role: its layout z, at most max pages, and the blocks st and ps
def Fix(+z: Rt.Layout, +max: Nat, +st: Bls(), +ps: List<&2, Fs.Part>) -> Ss.Fix:
  Ss.Fix{z, Gc.Lim.none{}, max, st, ps}

def spans.to(r: Gc.Regs, +m: Ws(), +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Ck.Spans(r)) -> Sa.Spans.at(Ss.Here{m, r, g, new, old}):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def spans.from(r: Gc.Regs, -m: Ws(), -g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) -> Ck.Spans(r):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.same(r: Gc.Regs) -> {Gc.Regs.next(r) == Mk.Regs.next(r) : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# Reg.hp moves
def at.end(r: Gc.Regs, -a: Nat) -> {Gc.Regs.end(Hp.Regs.at(r, a)) == Gc.Regs.end(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.next(r: Gc.Regs, -a: Nat) -> {Mk.Regs.next(r) == Mk.Regs.next(Hp.Regs.at(r, a)) : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def at.spans(r: Gc.Regs, -a: Nat, h: Ck.Spans(r)) -> Ck.Spans(Hp.Regs.at(r, a)):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# The end
# -------

# the bytes are in the heap i
def Enter(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +h: Ss.Here) -> Data:
  Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Sa.Stop, c => Hp.Ex(Th.Nexts(), qs => Wr.Work.steps(Sa.Role{x, gs, b, s, cs, q}, t, us, js, c, qs, h))))

def bottom.of(-x: Ss.Fix, -s: Sl.Slots, -b: Nat, -c: Sa.Stop, -ss: Th.Seens(), h: Ss.Here, own: El.Own(x, s, b, c, ss, h)) -> Ms.Bottom.at(h):
  match h own:
    case Ss.Here{_, _, _, _, _} Tuple{_, Tuple{Tuple{bottom, _}, _}}:
      bottom

def enter(+y: Rt.Layout, +x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), +laid: El.Laid(y, s), talk: Sa.Work.talk(t), +h: Ss.Here, +i: Ss.Here,
  low: El.Here.low(h, i), same: El.Same(cs, Ss.Fix.bs(x), t, us, run, c, qs, ss, h), +own: El.Own(x, s, b, c, ss, i), +a: Nat, +bs: T.Bytes(), +sp: Ew.Space(y, i, a, By.len(bs))) -> Enter(x, gs, b, s, cs, q, t, us, Ew.Here.row(i, a, bs)):
  (run, (c, (qs, (talk, Inl{(El.row(y, x, gs, b, s, cs, q, t, us, run, c, qs, ss, laid, h, i, low, same, own, a, bs, sp), bottom.of(x, s, b, c, ss, Ew.Here.row(i, a, bs), El.own.row(y, x, s, b, c, ss, laid, i, a, bs, sp, own)))}))))

# Nothing moved
# -------------

def free(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Bls(), +ps: List<&2, Fs.Part>, +gs: List<&2, Nt.Fun>, +u: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), +laid: El.Laid(z, s), talk: Sa.Work.talk(t),
  +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), same: El.Same(cs, Ss.Fix.bs(Fix(z, max, st, ps)), t, us, run, c, qs, ss, Ss.Here{m, r, g, new, old}), own: El.Own(Fix(z, max, st, ps), s, u, c, ss, Ss.Here{m, r, g, new, old}),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, h: Cs.Free(z, m, r, g, new, old, By.len(bs), res)) -> Ew.Got(z, bs, e => Enter(Fix(z, max, st, ps), gs, u, s, cs, q, t, us, e), k, n, res):
  (table, ((bottom, spans), ((+live, flats), next))) = own
  (run1, (+fit, (+le, (an, (ao, behind))))) = h
  +w = Nt.Byte.words(By.len(bs))
  +a = Gc.Regs.hp(r)
  +r2 = Hp.Regs.at(r, Nat.add(w, a))
  +ok = {Gr.live.engine(z, Gc.Lim.none{}, max, r, g, new, old, live) : En.Engine(g)}
  +pg = {Ee.live.pages(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +em = {Ee.live.max(z, Gc.Lim.none{}, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
  +pg2 = {Equal.trans(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), at.end(r, Nat.add(w, a)), pg) : {Gc.Regs.end(r2) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}}
  +i = {Ss.Here{m, r2, g, new, old} : Ss.Here}
  +own2 = {(table, ((bottom, spans.to(r2, m, g, new, old, at.spans(r, Nat.add(w, a), spans.from(r, m, g, new, old, spans)))), ((Ee.live.at(z, max, m, r2, g, new, old, fit, pg2, ok, em), flats),
    (%at.next(r, Nat.add(w, a)) : Ah.Holds(Sa.Stop.tree(u, c), m, new, old, _); next)))) : El.Own(Fix(z, max, st, ps), s, u, c, ss, i)}
  +sp = {Ee.space(z, fine, By.len(bs), some, a, m, r2, g, new, old, pg2, ok, an, ao, (%Equal.sym(Nat, Gc.Regs.end(r2), Gc.Regs.end(r), at.end(r, Nat.add(w, a))) : Gc.Le(Nat.add(w, a), _); le), behind) : Ew.Space(z, i, a, By.len(bs))}
  Inr{Inr{(i, (a, (run1, (sp, enter(z, Fix(z, max, st, ps), gs, u, s, cs, q, t, us, run, c, qs, ss, laid, talk, Ss.Here{m, r, g, new, old}, i, {==}, same, own2, a, bs, sp)))))}}

# After a collection
# ------------------

def words.move(+m: Ws(), +n: Ws(), +low: El.Low(m, n), h: Cb.Words(m)) -> Cb.Words(n):
  (e, f) = h
  (El.low.is(0n, m, n, {==}, low, Cb.Head(), e), El.low.is(1n, m, n, {==}, low, Nt.Wd.none{}, f))

def low.of(+z: Rt.Layout, s: Sl.Slots, +m: Ws(), +n: Ws(), laid: El.Laid(z, s), h: Ck.Lows(s, m, n)) -> El.Low(m, n):
  match s laid h:
    case Sl.Slots{+a, +c} Tuple{lo, _} +h:
      Ct.low.part(Sl.Slots{a, c}, m, n, 0n, 38n, K.le.trans(40n, a, Nat.add(a, c), lo, K.le.add(a, c)), h)

def grown.max(-g0: Hp.Eng, -g: Hp.Eng, h: En.Grown(g0, g)) -> {Hp.Eng.max(g) == Hp.Eng.max(g0) : Nat}:
  (e, _) = h
  e

def moved(+z: Rt.Layout, +fine: Gc.Layout.fine(z), +max: Nat, +st: Bls(), +ps: List<&2, Fs.Part>, +gs: List<&2, Nt.Fun>, +u: Nat, +s: Sl.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +run: List<&2, Th.Call>, +c: Sa.Stop, +qs: Th.Nexts(), +ss: Th.Seens(), +laid: El.Laid(z, s), talk: Sa.Work.talk(t),
  +m0: Ws(), +r0: Gc.Regs, +g0: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), same: El.Same(cs, Ss.Fix.bs(Fix(z, max, st, ps)), t, us, run, c, qs, ss, Ss.Here{m0, r0, g0, new, old}), own: El.Own(Fix(z, max, st, ps), s, u, c, ss, Ss.Here{m0, r0, g0, new, old}),
  +bs: T.Bytes(), +some: Gc.Le(1n, By.len(bs)), +n: Nat, +k: Nat, +res: Nt.Res, +a: Nat, +m: Ws(), +r: Gc.Regs, +g: Hp.Eng, run1: {res == Nt.Res.ret{Nt.Wd.adr{a}, Cr.St(m, r, g)} : Nt.Res}, h: Ck2.Row(z, s, m0, g0, Sa.Stop.tree(u, c), ss, By.len(bs), a, m, r, g)) ->
  Ew.Got(z, bs, e => Enter(Fix(z, max, st, ps), gs, u, s, cs, q, t, us, e), k, n, res):
  (_, ((bottom, _), ((+live, _), _))) = own
  (+cells, (+sl, (+fit, (+pg, (+ok, (gr, (spans, (flats, (next, (table, (lows, (+le, (ao, behind))))))))))))) = h
  +fit0 = {Ee.live.fit(z, Gc.Lim.none{}, max, r0, g0, new, old, live) : Gc.Regs.fit(z, r0, new, old)}
  +em = {Ee.live.max(z, Gc.Lim.none{}, max, r0, g0, new, old, live) : {Hp.Eng.max(g0) == max : Nat}}
  +low = {low.of(z, s, m0, m, laid, lows) : El.Low(m0, m)}
  +i = {Ss.Here{m, r, g, Nil{}, cells} : Ss.Here}
  +own2 = {((sl, table), ((Cb.make(m, Nil{}, cells, words.move(m0, m, low, Cb.words(z, fine, r0, m0, new, old, fit0, bottom))), spans.to(r, m, g, Nil{}, cells, spans)),
    ((Ee.live.at(z, max, m, r, g, Nil{}, cells, fit, pg, ok, Equal.trans(Nat, Hp.Eng.max(g), Hp.Eng.max(g0), max, grown.max(g0, g, gr), em)), (%em : Ah.Flats(m, _); flats)), (%next.same(r) : Ah.Holds(Sa.Stop.tree(u, c), m, Nil{}, cells, _); next)))) : El.Own(Fix(z, max, st, ps), s, u, c, ss, i)}
  +sp = {Ee.space(z, fine, By.len(bs), some, a, m, r, g, Nil{}, cells, pg, ok, Unit{}, ao, le, behind) : Ew.Space(z, i, a, By.len(bs))}
  Inr{Inr{(i, (a, (run1, (sp, enter(z, Fix(z, max, st, ps), gs, u, s, cs, q, t, us, run, c, qs, ss, laid, talk, Ss.Here{m0, r0, g0, new, old}, i, low, same, own2, a, bs, sp)))))}}
