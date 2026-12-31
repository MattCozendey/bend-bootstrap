# roles: Rt.alloc of a main between two steps, in the words of state.bend
# ========================================================================
#
# The host asks a main for the place of the next row. LEMMA alloc: with any number of steps, the main gives a place for b bytes, and it keeps the
# numbers that steer it, its slots, the frame at the bottom, and what the word of Reg.next holds; or there is no more memory; or the steps are too few.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_bytes.bend as By
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_more.bend as Mo
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../pays.bend as Py0
import ../slots.bend as Sl
import ../collect.bend as Co
import ../main.bend as Ma
import ./closed.bend as Cl2
import ../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ./talk_held.bend as Th
import ./slots_table.bend as T
import ./state.bend as Sa
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_keeps.bend as Ck
import ./collect_role.bend as Cl
import ./collect_start.bend as Cs
import ./collect_table.bend as Cb2
import ./collect_talk.bend as Ct
import ./collect_bottom.bend as Cb
import ./collect_site.bend as Si
import ./collect_room.bend as Rm
import ./collect_main.bend as Cm
import ./collect_here.bend as He
import ./alloc_any.bend as Aa

def Ws() -> Data:
  List<&2, Nt.Wd>

# What it gives
# -------------

# the row of b bytes at the address a: in no cell, in the memory, past the slots, below Reg.hp, and with room behind it. y: the layout of the role
def Placed(+y: Rt.Layout, h: Ss.Here, +a: Nat, +b: Nat) -> Data:
  match h:
    case Ss.Here{_, +r, _, +new, +old}:
      +w = Nt.Byte.words(b)
      Sp.And(Sp.And(Hp.Spots.apart(new, a, w), Hp.Spots.apart(old, a, w)), Sp.And(Sp.Le(Nat.add(w, a), Sp.Regs.end(r)), Cl.Behind(y, r, b, a)))

# the main has its row
def Goes(+y: Rt.Layout, +x: Ss.Fix, +s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +z: Sp.Tree, +b: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, h => Hp.Ex(Nat, a => Sp.And({res == Nt.Res.ret{Nt.Wd.adr{a}, Ss.Here.state(h)} : Nt.Res}, Sp.And(Placed(y, h, a, b),
    Sp.And(He.Keeps(s, ss, h), Sp.And(He.Same(m, h), Sp.And(Ss.Here.live(x, h), Sa.Next.holds(h, z))))))))

def Ends(+y: Rt.Layout, +x: Ss.Fix, +s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +z: Sp.Tree, +b: Nat, +p: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Ss.Ends.more(Sp.Steps(Ss.Fix.max(x)), p, res), Sp.Alt(Hp.Ex(Nt.State, t => {res == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Goes(y, x, s, ss, m, z, b, res)))

# The state after it
# ------------------

def next.in(+z: Sp.Tree, +m: Ws(), r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Ah.Holds(z, m, new, old, Sp.Regs.next(r))) -> Sa.Next.holds(Ss.Here{m, r, g, new, old}, z):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.out(+z: Sp.Tree, +m: Ws(), r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z)) -> Ah.Holds(z, m, new, old, Sp.Regs.next(r)):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

def next.at(+z: Sp.Tree, +m: Ws(), r: Sp.Regs, +a: Nat, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z)) -> Sa.Next.holds(Ss.Here{m, Hp.Regs.at(r, a), g, new, old}, z):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

def end.at(r: Sp.Regs, +a: Nat) -> {Sp.Regs.end(Hp.Regs.at(r, a)) == Sp.Regs.end(r) : Nat}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def spans.out(+m: Ws(), r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Sa.Spans.at(Ss.Here{m, r, g, new, old})) -> Ck.Spans(r):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

# nothing moved: only Reg.hp is past the row
def free.goes(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +b: Nat, +res: Nt.Res,
  keeps: He.Keeps(s, ss, Ss.Here{m, r, g, new, old}), +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +eg: {Hp.Eng.max(g) == max : Nat}, flats: Ah.Flats(m, max), hz: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z), h: Cs.Free(y, m, r, g, new, old, b, res)) ->
  Goes(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, res):
  (free, (tb, (bt, sp))) = keeps
  (run, (+fit, (+le, (an, (ao, behind))))) = h
  +a = Nat.add(Nt.Byte.words(b), Sp.Regs.hp(r))
  +r2 = Hp.Regs.at(r, a)
  +ee = {end.at(r, a) : {Sp.Regs.end(r2) == Sp.Regs.end(r) : Nat}}
  (Ss.Here{m, r2, g, new, old}, (Sp.Regs.hp(r), (run, (((an, ao), ((%Equal.sym(Nat, Sp.Regs.end(r2), Sp.Regs.end(r), ee) : Sp.Le(a, _); le), behind)),
    ((free, (tb, (bt, He.spans.in(m, r2, g, new, old, Cl.spans.at(r, a, spans.out(m, r, g, new, old, sp)))))), (({==}, {==}),
      ((He.live.make(y, max, r2, g, new, old, fit, Equal.trans(Nat, Sp.Regs.end(r2), Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), ee, pg), ok, eg), flats), next.at(z, m, r, a, g, new, old, hz))))))))

# a word from 2 to 38
def word(+s: Sl.Slots, +hi: Sp.Le(39n, Sl.Slots.values(s)), +m: Ws(), +n: Ws(), +low: Ck.Lows(s, m, n), +j: Nat, +le: Sp.Le(3n+j, 39n)) -> {Nt.Mem.get(n, 2n+j) == Nt.Mem.get(m, 2n+j) : Nt.Wd}:
  Cb2.low.word(s, m, n, j, K.le.trans(3n+j, 39n, Sl.Slots.values(s), le, hi), low)

# a collection made the room
def row.goes(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl.Slots, +hi: Sp.Le(39n, Sl.Slots.values(s)), +ss: Th.Seens(), +m: Ws(), +g: Hp.Eng, +z: Sp.Tree, +b: Nat, +res: Nt.Res, +eg: {Hp.Eng.max(g) == max : Nat}, +d: Nat, +c: Nat, +o: Nat,
  +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +ec: {Nt.Mem.get(m, 28n) == Nt.Wd.num{c} : Nt.Wd}, +eo: {Nt.Mem.get(m, 38n) == Nt.Wd.num{o} : Nt.Wd}, small: Sp.And(Sa.Small(d), Sp.And(Sa.Small(c), Sp.Le(o, Ma.Offer.words()))), bt: Cb.Words(m),
  +hp: Nat, +n: Ws(), +r2: Sp.Regs, +g2: Hp.Eng, run: {res == Nt.Res.ret{Nt.Wd.adr{hp}, Cr.St(n, r2, g2)} : Nt.Res}, h: Ct.Row(y, s, m, g, z, ss, b, hp, n, r2, g2)) -> Goes(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, res):
  (+b2, +b3) = bt
  (+cs, (+sl, (fit, (pg, (ok, (+gr, (sp, (fl, (hz, (tb, (+low, (le, (ap, behind))))))))))))) = h
  +e2 = {Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(g), max, Re.max.later(g, g2, gr), eg) : {Hp.Eng.max(g2) == max : Nat}}
  (Ss.Here{n, r2, g2, Nil{}, cs}, (hp, (run, (((Unit{}, ap), (le, behind)),
    (((d, (c, (o, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, word(s, hi, m, n, low, 23n, {==}), ed), (Equal.trans(Nt.Wd, Nt.Mem.get(n, 28n), Nt.Mem.get(m, 28n), Nt.Wd.num{c}, word(s, hi, m, n, low, 26n, {==}), ec),
        Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{o}, word(s, hi, m, n, low, 36n, {==}), eo))), small)))),
      ((sl, tb), (Cb.make(n, Nil{}, cs, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 2n), Nt.Mem.get(m, 2n), Cb.Head(), word(s, hi, m, n, low, 0n, {==}), b2), Equal.trans(Nt.Wd, Nt.Mem.get(n, 3n), Nt.Mem.get(m, 3n), Nt.Wd.none{}, word(s, hi, m, n, low, 1n, {==}), b3))),
        He.spans.in(n, r2, g2, Nil{}, cs, sp)))),
      ((word(s, hi, m, n, low, 24n, {==}), word(s, hi, m, n, low, 28n, {==})), ((He.live.make(y, max, r2, g2, Nil{}, cs, fit, pg, ok, e2), (%eg : Ah.Flats(n, _); fl)), next.in(z, n, r2, g2, Nil{}, cs, hz))))))))

# The run
# -------

def more.up(+max: Nat, +p: Nat, +res: Nt.Res, h: Sp.And({res == Nt.Res.more{} : Nt.Res}, Sp.Lt(p, 6n+He.Big(max)))) -> Ss.Ends.more(Sp.Steps(max), p, res):
  (e, lt) = h
  (e, K.lt.le.lt(p, 6n+He.Big(max), Sp.Steps(max), lt, L.le.up(50n, 6n+He.Big(max))))

def ends.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Sp.Layout.fine(y), +s: Sl.Slots, +hi: Sp.Le(39n, Sl.Slots.values(s)), +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +b: Nat, +p: Nat, +res: Nt.Res,
  keeps: He.Keeps(s, ss, Ss.Here{m, r, g, new, old}), +heap: Ck.Heap(y, r, g, new, old, He.Big(max)), +eg: {Hp.Eng.max(g) == max : Nat}, flats: Ah.Flats(m, max), hz: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z), h: Aa.Ran(y, s, m, r, g, new, old, z, ss, b, p, He.Big(max), res)) ->
  Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, p, res):
  match keeps heap h:
    case _ _ Inl{more}:
      Inl{more.up(max, p, res, more)}
    case keeps Tuple{_, Tuple{_, Tuple{+pg, Tuple{+ok, _}}}} Inr{Inl{free}}:
      Inr{Inr{free.goes(y, max, st, ps, s, ss, m, r, g, new, old, z, b, res, keeps, pg, ok, eg, flats, hz, free)}}
    case _ _ Inr{Inr{Inl{Tuple{+t, Tuple{e, _}}}}}:
      Inr{Inl{(t, e)}}
    case Tuple{Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{+ed, Tuple{+ec, +eo}}, small}}}}, Tuple{_, Tuple{+bt, _}}} Tuple{_, Tuple{+fit, _}} Inr{Inr{Inr{Tuple{+hp, Tuple{+n, Tuple{+r2, Tuple{+g2, Tuple{run, row}}}}}}}}:
      Inr{Inr{row.goes(y, max, st, ps, s, hi, ss, m, g, z, b, res, eg, d, c, o, ed, ec, eo, small, Cb.words(y, fine, r, m, new, old, fit, bt), hp, n, r2, g2, run, row)}}

def slots.in(+s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: He.Keeps(s, ss, Ss.Here{m, r, g, new, old})) -> Hp.Ex(T.Slots(), sl => Ct.Table(s, ss, sl, m, new, old)):
  (_, (t, _)) = h
  t

def spans.of(+s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: He.Keeps(s, ss, Ss.Here{m, r, g, new, old})) -> Ck.Spans(r):
  (_, (_, (_, sp))) = h
  spans.out(m, r, g, new, old, sp)

# what the first code of a main does
def goal(+y: Rt.Layout, +fs: Cr.Fs(), +b0: Nat, +found: Cs.Found(fs, b0, y), +b: Nat, +le: Cl.Ask(y, b), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat, heap: Ck.Heap(y, r, g, new, old, k), +spans: Ck.Spans(r), +q: Nat) -> Cs.Goal(q, b0, y, fs, b, m, r, g):
  (+fine, (+fit, (+pg, (+ok, _)))) = heap
  Cs.either.run(q, b0, y, fine, fs, found, b, Cl.ask.input(y, b, le), By.alloc.ask(y, fine, b, Cl.ask.input(y, b, le)), m, r, g, spans, En.cap.of(g, Sp.Regs.end(r), ok, pg), Cs.around.of(y, fine, r, new, old, fit))

def one.at(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Sp.Layout.fine(y), +s: Sl.Slots, +hi: Sp.Le(39n, Sl.Slots.values(s)), +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +z: Sp.Tree, +pz: Ak.Pure(z), +b: Nat, +le: Cl.Ask(y, b),
  +keeps: He.Keeps(s, ss, Ss.Here{m, r, g, new, old}), +heap: Ck.Heap(y, r, g, new, old, He.Big(max)), +eg: {Hp.Eng.max(g) == max : Nat}, +flats: Ah.Flats(m, max), +hz: Sa.Next.holds(Ss.Here{m, r, g, new, old}, z), +room: Ct.Room(y, s, 0n), +fs: Cr.Fs(), +core: Gc.Core(y, fs), +b0: Nat, +found: Cs.Found(fs, b0, y),
  +other: {Nt.Fun.find(fs, Nt.Fn.rt{Co.Code.alloc(b0)}) == Some{Co.Fun.alloc(b0, s, y)} : Maybe<&2, Nt.Fun>}, +q: Nat, t: Hp.Ex(T.Slots(), sl => Ct.Table(s, ss, sl, m, new, old))) -> Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, 1n+q, Cs.Alloc(1n+q, b, m, r, g, fs)):
  (+sl, +tb) = t
  +k = He.Big(max)
  +spans = spans.of(s, ss, m, r, g, new, old, keeps)
  ends.of(y, max, st, ps, fine, s, hi, ss, m, r, g, new, old, z, b, 1n+q, Cs.Alloc(1n+q, b, m, r, g, fs), keeps, heap, eg, flats, hz,
    Aa.alloc(y, s, k, fs, core, b0, other, m, r, g, new, old, z, ss, sl, b, le, heap, spans, pz, He.flats.at(m, g, max, eg, flats), next.out(z, m, r, g, new, old, hz), tb, room, q, goal(y, fs, b0, found, b, le, m, r, g, new, old, k, heap, spans, q)))

# no step ends as one does, or comes short
def none.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +z: Sp.Tree, +b: Nat, +a: Nt.Res, +c: Nt.Res, same: Mo.Same(a, c), h: Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, 1n, c)) -> Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, 0n, a):
  match same h:
    case Inl{e} _:
      Inl{(e, {==})}
    case Inr{+e} Inl{Tuple{more, _}}:
      Inl{((%e : {_ == Nt.Res.more{} : Nt.Res}; more), {==})}
    case Inr{+e} Inr{rest}:
      Inr{(%e : Sp.Alt(Hp.Ex(Nt.State, t => {_ == Nt.Res.ret{Nt.Wd.none{}, t} : Nt.Res}), Goes(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, _)); rest)}

def any.at(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl.Slots, +ss: Th.Seens(), +m: Ws(), +r: Sp.Regs, +g: Hp.Eng, +z: Sp.Tree, +b: Nat, +fs: Cr.Fs(), p: Nat, one: @+q: Nat -> Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, 1n+q, Cs.Alloc(1n+q, b, m, r, g, fs))) ->
  Ends(y, Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, z, b, p, Cs.Alloc(p, b, m, r, g, fs)):
  match p:
    case 0n:
      none.of(y, max, st, ps, s, ss, m, z, b, Cs.Alloc(0n, b, m, r, g, fs), Cs.Alloc(1n, b, m, r, g, fs), Mo.same.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.alloc()}), 1n), c => Nt.Ins.run(0n, c, [Nt.Wd.num{b}], Cr.St(m, r, g), fs), c => Nt.Ins.run(1n, c, [Nt.Wd.num{b}], Cr.St(m, r, g), fs),
        +c => Mo.more.go(0n, c, 1n, [Nt.Wd.num{b}], Cr.St(m, r, g), fs)), one(0n))
    case 1n+(+q):
      one(q)

# LEMMA: Rt.alloc of the role of Prog.main, for b bytes. y: the layout of the target; z: what the word of Reg.next holds
def alloc(+y: Rt.Layout, +pays: Py0.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b0: Nat, asks: He.Asks(y, pays, b0, gs), +other: {Nt.Fun.find(gs, Nt.Fn.rt{Co.Code.alloc(Ma.Code.collect(b0))}) == Some{Co.Fun.alloc(Ma.Code.collect(b0), Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>},
  +ss: Th.Seens(), h: Ss.Here, keeps: He.Keeps(Sl.Slots.of(y), ss, h), live: Ss.Here.live(Ss.Fix{Sl.Layout.role(y), Sp.Lim.none{}, max, st, ps}, h), +z: Sp.Tree, +pz: Ak.Pure(z), hz: Sa.Next.holds(h, z), +b: Nat, +le: Cl.Ask(Sl.Layout.role(y), b), +p: Nat) ->
  Ends(Sl.Layout.role(y), Ss.Fix{Sl.Layout.role(y), Sp.Lim.none{}, max, st, ps}, Sl.Slots.of(y), ss, He.Here.words(h), z, b, p, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.alloc()}, [Nt.Wd.num{b}], Ss.Here.state(h), gs)):
  match asks h keeps live hz:
    case Tuple{+laid, Tuple{+fine, +linked}} Ss.Here{+m, +r, +g, +new, +old} +keeps Tuple{+live, +flats} +hz:
      +yr = Sl.Layout.role(y)
      +s = Sl.Slots.of(y)
      +eg = {He.live.max(yr, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
      +heap = {He.live.heap(yr, fine, max, r, g, new, old, He.Big(max), He.much.at(g, max, eg), live) : Ck.Heap(yr, r, g, new, old, He.Big(max))}
      any.at(yr, max, st, ps, s, ss, m, r, g, z, b, gs, p, +q => one.at(yr, max, st, ps, fine, s, Si.values.low(s, He.low.states(y, laid)), ss, m, r, g, new, old, z, pz, b, le, keeps, heap, eg, flats, hz, Rm.room(y, laid, 0n, {==}), gs, Cm.core(b0, y, pays, gs, linked),
        Ma.Code.collect(b0), Cm.start(b0, y, pays, gs, linked), other, q, slots.in(s, ss, m, r, g, new, old, keeps)))

# FACT: the premise other, from the own functions of a main (Main.built of main_row_spec.bend). yr: the layout of the role
def other(+y: Rt.Layout, +yr: Rt.Layout, +pays: Py0.Pays, +b: Nat, +blocks: Cl2.Funs(), +gs: Cl2.Funs(), h: Sp.Funs.in(Ma.Role.funs(b, yr, pays, Sl.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), blocks), gs)) ->
  {Nt.Fun.find(gs, Nt.Fn.rt{Co.Code.alloc(Ma.Code.collect(b))}) == Some{Co.Fun.alloc(Ma.Code.collect(b), Sl.Slots.of(y), Sl.Layout.role(y))} : Maybe<&2, Nt.Fun>}:
  Fu.find(Ma.Role.funs(b, yr, pays, Sl.Slots.of(y), Co.Collect.funs(Ma.Code.collect(b), y), blocks), 10n, Co.Fun.alloc(Ma.Code.collect(b), Sl.Slots.of(y), Sl.Layout.role(y)), gs, h, {==})
