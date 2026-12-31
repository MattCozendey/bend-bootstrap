# roles: a function of a main asks for room, in the words of state.bend
# ====================================================================
#
# A function that has no room for its cells jumps to Rt.collect with its words. LEMMA collect is about what stays then, for any slots ss: the
# numbers that steer the main, the slots, and the frame at the bottom. LEMMA runs and LEMMA cuts say so of Main.runs and of Main.cuts.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../collect.bend as Co
import ../main.bend as Ma
import ./closed.bend as Cl2
import ./mark.bend as Mk
import ./talk_held.bend as Th
import ./state.bend as Sa
import ./collect_run.bend as Cr
import ./collect_heap.bend as Ch
import ./collect_keeps.bend as Ck
import ./collect_role.bend as Cl
import ./collect_talk.bend as Ct
import ./collect_bottom.bend as Cb
import ./collect_site.bend as Cs
import ./collect_room.bend as Rm
import ./collect_main.bend as Cm
import ../pays.bend as Py
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu

def Ws() -> Data:
  List<&2, Nt.Wd>

# The heap
# --------

# what a collector needs of a heap that is live
def live.heap(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +max: Nat, +r: Sp.Regs, g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), +k: Nat, much: Ti.Much(g, k), h: Hp.Live(y, Sp.Lim.none{}, max, r, g, new, old)) -> Ck.Heap(y, r, g, new, old, k):
  match g much h:
    case Hp.Eng{+p, +mx, +oks} much Tuple{Tuple{_, Tuple{fit, Tuple{pg, Tuple{le, up}}}}, _}:
      (fine, (fit, (pg, ((le, Ft.upto.le(mx, Sp.Pages.most(), up)), much))))

def live.max(-y: Rt.Layout, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: Ch.Spots(), -old: Ch.Spots(), h: Hp.Live(y, Sp.Lim.none{}, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  (_, (_, e)) = h
  e

def live.make(+y: Rt.Layout, +max: Nat, +r: Sp.Regs, g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), fit: Sp.Regs.fit(y, r, new, old), pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, ok: En.Engine(g), e: {Hp.Eng.max(g) == max : Nat}) -> Hp.Live(y, Sp.Lim.none{}, max, r, g, new, old):
  match g pg ok e:
    case Hp.Eng{+p, +mx, +oks} pg +ok e:
      (({==}, (fit, (pg, En.engine.heap(Hp.Eng{p, mx, oks}, ok)))), ((Unit{}, Unit{}), e))

# The words before the slots
# --------------------------

def word.at(+n: Nat, +i: Nat, +a: Nat, +m: Ws(), +m0: Ws(), +le: Sp.Le(1n+i, n), +e: {Hp.Mem.words(n, m0, a) == Hp.Mem.words(n, m, a) : Ws()}) -> {Nt.Mem.get(m0, Nat.add(a, i)) == Nt.Mem.get(m, Nat.add(a, i)) : Nt.Wd}:
  %K.add.comm(i, a) : {Nt.Mem.get(m0, _) == Nt.Mem.get(m, _) : Nt.Wd}
  Ti.word.same(n, i, a, m0, m, le, e)

# a word from 2 to 27, and one from 29 on
def low.word(-s: Sl2.Slots, +m: Ws(), +n: Ws(), +j: Nat, +lt: Sp.Le(1n+j, 26n), h: Cs.Others(s, m, n)) -> {Nt.Mem.get(n, 2n+j) == Nt.Mem.get(m, 2n+j) : Nt.Wd}:
  (e, _) = h
  word.at(26n, j, 2n, m, n, lt, e)

def high.word(+s: Sl2.Slots, +m: Ws(), +n: Ws(), +j: Nat, +lt: Sp.Le(30n+j, Sl2.Slots.values(s)), h: Cs.Others(s, m, n)) -> {Nt.Mem.get(n, 29n+j) == Nt.Mem.get(m, 29n+j) : Nt.Wd}:
  (_, e) = h
  +v = Sl2.Slots.values(s)
  +k = Nat.sub(v, 29n)
  +q = {K.le.sub(29n, v, K.le.trans(29n, 30n+j, v, {==}, lt)) : {Nat.add(29n, k) == v : Nat}}
  word.at(k, j, 29n, m, n, (%Equal.sym(Nat, Nat.add(29n, k), v, q) : Sp.Le(30n+j, _); lt), e)

def bottom.move(+s: Sl2.Slots, +m: Ws(), +n: Ws(), +h: Cs.Others(s, m, n), w: Cb.Words(m)) -> Cb.Words(n):
  (a, b) = w
  (Equal.trans(Nt.Wd, Nt.Mem.get(n, 2n), Nt.Mem.get(m, 2n), Cb.Head(), low.word(s, m, n, 0n, {==}, h), a), Equal.trans(Nt.Wd, Nt.Mem.get(n, 3n), Nt.Mem.get(m, 3n), Nt.Wd.none{}, low.word(s, m, n, 1n, {==}, h), b))

# what main knows of its offers needs only the word with the next ticket
def main.move(t: Ro.Talk, +ms: List<&2, Th.Mine>, +ss: Th.Seens(), +m: Ws(), +n: Ws(), e: {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}, h: Th.Main.has(t, ms, ss, m)) -> Th.Main.has(t, ms, ss, n):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{c, d}}}:
      (a, (b, (Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(m, 26n), Nt.Wd.num{1n+List.length(&2, Th.Mine, ms)}, e, c), d)))

def next.is(r: Sp.Regs, +k: Nat, h: {Sp.Regs.next(r) == Nt.Wd.adr{k} : Nt.Wd}) -> {Mk.Regs.next(r) == Nt.Wd.adr{k} : Nt.Wd}:
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

# What stays
# ----------

# the slots stand for ss
def Keeps(+s: Sl2.Slots, +ss: Th.Seens(), +h: Ss.Here) -> Data:
  Sp.And(Sa.Free.at(h), Sp.And(Sa.Table.at(s, ss, h), Sa.Floor.at(h)))

# the number of the next ticket, and why the step ended
def Same(+m: Ws(), h: Ss.Here) -> Data:
  match h:
    case Ss.Here{+n, _, _, _, _}:
      Sp.And({Nt.Mem.get(n, Ma.Ticket.at()) == Nt.Mem.get(m, Ma.Ticket.at()) : Nt.Wd}, {Nt.Mem.get(n, Ma.Rest.at()) == Nt.Mem.get(m, Ma.Rest.at()) : Nt.Wd})

# the function f goes on with words that hold the trees xs, and there is room for a words
def Goes(+x: Ss.Fix, +s: Sl2.Slots, +ss: Th.Seens(), +m: Ws(), +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +p: Nat, +fs: Cr.Fs(), +res: Nt.Res) -> Data:
  Hp.Ex(Nat, q => Hp.Ex(Ss.Here, h => Hp.Ex(Ws(), ws => Sp.And({p == 1n+q : Nat}, Sp.And({res == Sp.Wd.run(q, Nt.Wd.hdr{0n, f}, ws, Ss.Here.state(h), fs) : Nt.Res}, Sp.And(Keeps(s, ss, h),
    Sp.And(Sp.And(Mk.Here.marked(h), Same(m, h)), Sp.And(Ss.Here.live(x, h), Sp.And(Ss.Here.room(h, a), Ss.Here.all(h, xs, ws))))))))))

# how a run of p steps ends
def Ends(+x: Ss.Fix, +s: Sl2.Slots, +ss: Th.Seens(), +m: Ws(), +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +p: Nat, +fs: Cr.Fs(), +res: Nt.Res) -> Data:
  Sp.Alt(Ss.Ends.more(Sp.Steps(Ss.Fix.max(x)), p, res), Sp.Alt(Hp.Ex(Nt.State, z => {res == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}), Goes(x, s, ss, m, xs, a, f, p, fs, res)))

def spans.in(+m: Ws(), r: Sp.Regs, +g: Hp.Eng, +new: Ch.Spots(), +old: Ch.Spots(), h: Ck.Spans(r)) -> Sa.Spans.at(Ss.Here{m, r, g, new, old}):
  match r h:
    case Sp.Regs{_, _, _, _, _, _, _, _} h:
      h

# the steps that are enough
def Big(+max: Nat) -> Nat:
  8n+Nat.double(Nat.double(Nat.mul(max, Nt.Page.words())))

def more.up(+max: Nat, +p: Nat, +res: Nt.Res, h: Sp.And({res == Nt.Res.more{} : Nt.Res}, Sp.Lt(p, 5n+Big(max)))) -> Ss.Ends.more(Sp.Steps(max), p, res):
  (e, lt) = h
  (e, K.lt.le.lt(p, 5n+Big(max), Sp.Steps(max), lt, L.le.up(51n, 5n+Big(max))))

# the state after it
def goes.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl2.Slots, +hi: Sp.Le(39n, Sl2.Slots.values(s)), +ss: Th.Seens(), +m: Ws(), +g: Hp.Eng, +eg: {Hp.Eng.max(g) == max : Nat}, +d: Nat, +o: Nat,
  +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +eo: {Nt.Mem.get(m, 38n) == Nt.Wd.num{o} : Nt.Wd}, +sd: Sa.Small(d), +so: Sp.Le(o, Ma.Offer.words()), +bt: Cb.Words(m), +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +q: Nat, +fs: Cr.Fs(), +res: Nt.Res, h: Cs.Goes(y, s, q, fs, m, g, xs, ss, a, f, res)) ->
  Goes(Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, xs, a, f, 1n+q, fs, res):
  (+n, (+r2, (+g2, (+ns, (+sm, (+ws, (+c, (+k, (run, (fit, (pg, (ok, (+gr, (room, (sp, (fl, (hx, (tb, (+ot, (ec, (sc, (en, kl)))))))))))))))))))))) = h
  +v = Sl2.Slots.values(s)
  +e2 = {Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(g), max, Re.max.later(g, g2, gr), eg) : {Hp.Eng.max(g2) == max : Nat}}
  (q, (Ss.Here{n, r2, g2, Nil{}, ns}, (ws, ({==}, (run, (
    ((d, (c, (o, ((Equal.trans(Nt.Wd, Nt.Mem.get(n, 25n), Nt.Mem.get(m, 25n), Nt.Wd.num{d}, low.word(s, m, n, 23n, {==}, ot), ed), (ec, Equal.trans(Nt.Wd, Nt.Mem.get(n, 38n), Nt.Mem.get(m, 38n), Nt.Wd.num{o}, high.word(s, m, n, 9n, hi, ot), eo))), (sd, (sc, so)))))),
      ((sm, tb), (Cb.make(n, Nil{}, ns, bottom.move(s, m, n, ot, bt)), spans.in(n, r2, g2, Nil{}, ns, sp)))),
    (((k, (next.is(r2, k, en), kl)), (low.word(s, m, n, 24n, {==}, ot), high.word(s, m, n, 1n, K.le.trans(31n, 39n, v, {==}, hi), ot))),
      ((live.make(y, max, r2, g2, Nil{}, ns, fit, pg, ok, e2), (%eg : Ah.Flats(n, _); fl)), (room, hx)))))))))

def ends.of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +s: Sl2.Slots, +hi: Sp.Le(39n, Sl2.Slots.values(s)), +ss: Th.Seens(), +m: Ws(), +g: Hp.Eng, +eg: {Hp.Eng.max(g) == max : Nat}, +d: Nat, +o: Nat,
  +ed: {Nt.Mem.get(m, 25n) == Nt.Wd.num{d} : Nt.Wd}, +eo: {Nt.Mem.get(m, 38n) == Nt.Wd.num{o} : Nt.Wd}, +sd: Sa.Small(d), +so: Sp.Le(o, Ma.Offer.words()), +bt: Cb.Words(m), +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +p: Nat, +fs: Cr.Fs(), +res: Nt.Res, h: Cs.Ends(y, s, p, 5n+Big(max), fs, m, g, xs, ss, a, f, res)) ->
  Ends(Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, xs, a, f, p, fs, res):
  match h:
    case Inl{short}:
      Inl{more.up(max, p, res, short)}
    case Inr{Inl{stop}}:
      Inr{Inl{stop}}
    case Inr{Inr{Tuple{+q, Tuple{+e, goes}}}}:
      %Equal.sym(Nat, p, 1n+q, e) : Ends(Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, m, xs, a, f, _, fs, res)
      Inr{Inr{goes.of(y, max, st, ps, s, hi, ss, m, g, eg, d, o, ed, eo, sd, so, bt, xs, a, f, q, fs, res, goes)}}

def flats.at(+m: Ws(), +g: Hp.Eng, +max: Nat, +e: {Hp.Eng.max(g) == max : Nat}, h: Ah.Flats(m, max)) -> Ah.Flats(m, Hp.Eng.max(g)):
  %Equal.sym(Nat, Hp.Eng.max(g), max, e) : Ah.Flats(m, _)
  h

def much.at(+g: Hp.Eng, +max: Nat, +e: {Hp.Eng.max(g) == max : Nat}) -> Ti.Much(g, Big(max)):
  %e : Ti.Much(g, Big(_))
  K.le.refl(Big(Hp.Eng.max(g)))

def Here.words(h: Ss.Here) -> Ws():
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

# LEMMA: Rt.collect of a main, for any slots ss and any number p of steps. y: the layout of the role; fs: its functions
def collect(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Sp.Layout.fine(y), +s: Sl2.Slots, +lo: Sp.Le(39n, Sl2.Slots.states(s)), +ss: Th.Seens(), h: Ss.Here, keeps: Keeps(s, ss, h), live: Ss.Here.live(Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, h),
  +ws: Ws(), +xs: Sp.Tree, +px: Ak.Pure(xs), hx: Ss.Here.all(h, xs, ws), +room: Ct.Room(y, s, Sp.Tree.count(xs)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +f: Nt.Fn, +u: Nat, +fs: Cr.Fs(), +core: Gc.Core(y, fs),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}) == Some{Co.Fun.collect(u, s, i => 0n, c => Ma.Mark.off(c), v => i => e => Ma.Collect.on(v, i, e), Sp.Tree.count(xs))} : Maybe<&2, Nt.Fun>}, +p: Nat) ->
  Ends(Ss.Fix{y, Sp.Lim.none{}, max, st, ps}, s, ss, Here.words(h), xs, a, f, p, fs, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}, Cl.Ls(ws, a, f), Ss.Here.state(h), fs)):
  match h keeps live hx:
    case Ss.Here{+m, +r, +g, +new, +old} Tuple{Tuple{+d, Tuple{+c, Tuple{+o, Tuple{Tuple{+ed, Tuple{+ec, +eo}}, Tuple{+sd, Tuple{+sc, +so}}}}}}, Tuple{Tuple{+sl, +tb}, Tuple{+bt, _}}} Tuple{+live, +flats} +hx:
      +eg = {live.max(y, max, r, g, new, old, live) : {Hp.Eng.max(g) == max : Nat}}
      ends.of(y, max, st, ps, s, Cs.values.low(s, lo), ss, m, g, eg, d, o, ed, eo, sd, so, Cb.words(y, fine, r, m, new, old, Wr.live.fit(y, Sp.Lim.none{}, max, r, g, new, old, live), bt), xs, a, f, p, fs, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}, Cl.Ls(ws, a, f), Cr.St(m, r, g), fs),
        Cs.run(y, s, Big(max), fs, core, u, m, r, g, new, old, ws, xs, ss, sl, a, f, c, found, live.heap(y, fine, max, r, g, new, old, Big(max), much.at(g, max, eg), live), px, flats.at(m, g, max, eg, flats), hx, tb, room, lo, ask, ec, sc, p))

# A main that asks for room
# -------------------------

# the role of Ma.Prog.main for the layout y of a target
def Of(+y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog) -> Sa.Role:
  Sa.Role{Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps}, gs, b, Sl2.Slots.of(y), cs, q}

# what a collection needs of it: the slots have their place, the nursery is fine, and the functions of the runtime are there
def Asks(+y: Rt.Layout, +pays: Py.Pays, +b: Nat, +gs: Cl2.Funs()) -> Data:
  Sp.And(Rm.Laid(y), Sp.And(Sp.Layout.fine(Sl2.Layout.role(y)), Sp.Funs.in(Cm.Funs(b, y, pays), gs)))

def low.states(+y: Rt.Layout, h: Rm.Laid(y)) -> Sp.Le(39n, Sl2.Slots.states(Sl2.Slots.of(y))):
  (+lo, _) = h
  K.le.trans(39n, 40n, Rt.Layout.start(y), {==}, lo)

def tight.room(h: Ss.Here, +a: Nat, room: Ss.Here.room(h, a)) -> Ss.Here.room(h, 0n):
  match h room:
    case Ss.Here{_, Sp.Regs{+hp, +lim, _, _, _, _, _, _}, _, _, _} room:
      K.le.trans(hp, Nat.add(a, hp), lim, L.le.up(a, hp), room)

def zero.back(h: Ss.Here, k: Ss.Here, +zero: Sa.Low.at(h, Ma.Rest.at(), 0n), same: Same(Here.words(h), k)) -> Sa.Low.at(k, Ma.Rest.at(), 0n):
  match h k zero same:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _} +zero Tuple{_, e}:
      Equal.trans(Nt.Wd, Nt.Mem.get(n, Ma.Rest.at()), Nt.Mem.get(m, Ma.Rest.at()), Nt.Wd.num{0n}, e, zero)

def Knows(+t: Ro.Talk, +rs: List<&2, Sa.Row>, +ss: Th.Seens(), h: Ss.Here) -> Data:
  Th.Main.has(t, Sa.Rows.mines(rs), ss, Here.words(h))

def knows.back(+t: Ro.Talk, +rs: List<&2, Sa.Row>, +ss: Th.Seens(), h: Ss.Here, k: Ss.Here, same: Same(Here.words(h), k), has: Knows(t, rs, ss, h)) -> Knows(t, rs, ss, k):
  match h k same has:
    case Ss.Here{+m, _, _, _, _} Ss.Here{+n, _, _, _, _} Tuple{e, _} has:
      main.move(t, Sa.Rows.mines(rs), ss, m, n, e, has)

# the parts of Main.keeps, and back
def main.in(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, Sa.Row>, +t: Ro.Talk, h: Ss.Here, k: Sa.Main.keeps(Sa.Role{x, gs, b, s, cs, q}, rs, t, h)) -> Hp.Ex(Th.Seens(), ss => Sp.And(Keeps(s, ss, h), Knows(t, rs, ss, h))):
  match h k:
    case Ss.Here{_, _, _, _, _} Tuple{free, Tuple{+ss, Tuple{tb, Tuple{has, floor}}}}:
      (ss, ((free, (tb, floor)), has))

def main.out(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, Sa.Row>, +t: Ro.Talk, h: Ss.Here, +ss: Th.Seens(), k: Keeps(s, ss, h), has: Knows(t, rs, ss, h)) -> Sa.Main.keeps(Sa.Role{x, gs, b, s, cs, q}, rs, t, h):
  match h k has:
    case Ss.Here{_, _, _, _, _} Tuple{free, Tuple{tb, floor}} has:
      (free, (ss, (tb, (has, floor))))

# those of Cut.keeps
def Value(+rs: List<&2, Sa.Row>, +y: Fl.Val, +ss: Th.Seens()) -> Data:
  Sp.And(Sp.Le(1n+List.length(&2, Th.Mine, Sa.Rows.mines(rs)), Ma.Open.most()), {Th.Seens.at(ss, Nat.mul(2n, 1n+List.length(&2, Th.Mine, Sa.Rows.mines(rs)))) == Some{Th.Now.seen(Th.Now.value{y})} : Maybe<&2, Th.Seen>})

def cut.in(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, Sa.Row>, +y: Fl.Val, +t: Ro.Talk, h: Ss.Here, k: Sa.Cut.keeps(Sa.Role{x, gs, b, s, cs, q}, rs, y, t, h)) ->
  Hp.Ex(Th.Seens(), ss => Sp.And(Keeps(s, ss, h), Sp.And(Knows(t, rs, ss, h), Value(rs, y, ss)))):
  match h k:
    case Ss.Here{_, _, _, _, _} Tuple{free, Tuple{+ss, Tuple{tb, Tuple{Tuple{has, floor}, v}}}}:
      (ss, ((free, (tb, floor)), (has, v)))

def cut.out(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +rs: List<&2, Sa.Row>, +y: Fl.Val, +t: Ro.Talk, h: Ss.Here, +ss: Th.Seens(), k: Keeps(s, ss, h), has: Knows(t, rs, ss, h), v: Value(rs, y, ss)) -> Sa.Cut.keeps(Sa.Role{x, gs, b, s, cs, q}, rs, y, t, h):
  match h k has v:
    case Ss.Here{_, _, _, _, _} Tuple{free, Tuple{tb, floor}} has v:
      (free, (ss, (tb, ((has, floor), v))))

# HOW A RUN OF p STEPS OF RT.COLLECT ENDS: it comes short, or there is no more memory, or the function f goes on with the words ws in a heap h that
# has room for a words, and all is as K says
def Asked(-K: Ss.Go -> Ws() -> Ss.Here -> Data, +max: Nat, +gs: Cl2.Funs(), +f: Nt.Fn, +a: Nat, +p: Nat, +res: Nt.Res) -> Data:
  Sp.Alt(Ss.Ends.more(Sp.Steps(max), p, res), Sp.Alt(Hp.Ex(Nt.State, z => {res == Nt.Res.ret{Nt.Status.memory(), z} : Nt.Res}),
    Hp.Ex(Nat, q => Hp.Ex(Ws(), ws => Hp.Ex(Ss.Here, h => Sp.And({p == 1n+q : Nat}, Sp.And({res == Ss.Go.run(q, Ss.Go.goto{Nt.Wd.hdr{0n, f}}, ws, Ss.Here.state(h), gs) : Nt.Res}, Sp.And(Ss.Here.room(h, a), K(Ss.Go.goto{Nt.Wd.hdr{0n, f}}, ws, h)))))))))

def Back(+x: Ss.Fix, +s: Sl2.Slots, +ss: Th.Seens(), +h0: Ss.Here, +xs: Sp.Tree, +ws: Ws(), +h: Ss.Here) -> Data:
  Sp.And(Keeps(s, ss, h), Sp.And(Sp.And(Mk.Here.marked(h), Same(Here.words(h0), h)), Sp.And(Ss.Here.tight(x, h), Ss.Here.all(h, xs, ws))))

def asked.of(-K: Ss.Go -> Ws() -> Ss.Here -> Data, +x: Ss.Fix, +s: Sl2.Slots, +ss: Th.Seens(), +h0: Ss.Here, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +p: Nat, +gs: Cl2.Funs(), +res: Nt.Res, h: Ends(x, s, ss, Here.words(h0), xs, a, f, p, gs, res),
  k: @+ws: Ws() -> @+h: Ss.Here -> Back(x, s, ss, h0, xs, ws, h) -> K(Ss.Go.goto{Nt.Wd.hdr{0n, f}}, ws, h)) -> Asked(K, Ss.Fix.max(x), gs, f, a, p, res):
  match h:
    case Inl{short}:
      Inl{short}
    case Inr{Inl{stop}}:
      Inr{Inl{stop}}
    case Inr{Inr{Tuple{+q, Tuple{+h, Tuple{+ws, Tuple{e, Tuple{run, Tuple{keeps, Tuple{more, Tuple{live, Tuple{+room, all}}}}}}}}}}}:
      Inr{Inr{(q, (ws, (h, (e, (run, (room, k(ws, h, (keeps, (more, ((live, tight.room(h, a, room)), all))))))))))}}

# Rt.collect of this role for the words of the trees xs
def asked(-K: Ss.Go -> Ws() -> Ss.Here -> Data, +y: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, asks: Asks(y, pays, b, gs), +ss: Th.Seens(), +h0: Ss.Here, keeps: Keeps(Sl2.Slots.of(y), ss, h0),
  live: Ss.Here.live(Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps}, h0), +ws: Ws(), +xs: Sp.Tree, +px: Ak.Pure(xs), hx: Ss.Here.all(h0, xs, ws), +few: Sp.Le(Sp.Tree.count(xs), U32.to_nat(40)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +f: Nt.Fn, +p: Nat,
  k: @+ws: Ws() -> @+h: Ss.Here -> Back(Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps}, Sl2.Slots.of(y), ss, h0, xs, ws, h) -> K(Ss.Go.goto{Nt.Wd.hdr{0n, f}}, ws, h)) ->
  Asked(K, max, gs, f, a, p, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}, Cl.Ls(ws, a, f), Ss.Here.state(h0), gs)):
  (+laid, (+fine, +linked)) = asks
  +x = {Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps} : Ss.Fix}
  asked.of(K, x, Sl2.Slots.of(y), ss, h0, xs, a, f, p, gs, Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(xs))}, Cl.Ls(ws, a, f), Ss.Here.state(h0), gs),
    collect(Sl2.Layout.role(y), max, st, ps, fine, Sl2.Slots.of(y), low.states(y, laid), ss, h0, keeps, live, ws, xs, px, hx, Rm.room(y, laid, Sp.Tree.count(xs), few), a, ask, f, Ma.Code.collect(b), gs, Cm.core(b, y, pays, gs, linked),
      Cm.collect(b, y, pays, gs, linked, Sp.Tree.count(xs), few), p), k)

def runs.back(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +n: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +h: Ss.Here, +ss: Th.Seens(), at: Sa.Run.at(run, i, Ss.Call.step(Fs.Prog.blocks(q), Sa.Now.on(n, Sa.Rows.real(rs)))), fine: Sa.Rows.fine(cs, run, rs),
  zero: Sa.Low.at(h, Ma.Rest.at(), 0n), good: Ss.T(Ss.Call.is_good(Sa.Now.on(n, Sa.Rows.role(b, rs)))), talks: Sa.Main.talks(t, i), has: Knows(t, rs, ss, h), +ws2: Ws(), +h2: Ss.Here, back: Back(x, s, ss, h, Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs))), ws2, h2)) ->
  Sa.Main.runs(Sa.Role{x, gs, b, s, cs, q}, run, i, n, rs, t, Ss.Go.goto{Nt.Wd.hdr{0n, Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs)))}}, ws2, h2):
  (kp, ((marked, +same), (tight, all))) = back
  (at, (fine, (main.out(x, gs, b, s, cs, q, rs, t, h2, ss, kp, knows.back(t, rs, ss, h, h2, same, has)), ((marked, zero.back(h, h2, zero, same)), ((({==}, {==}), (tight, (all, good))), talks)))))

def runs.at(+y: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, asks: Asks(y, pays, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +n: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  main: Sa.Main.runs(Of(y, max, st, ps, gs, b, cs, q), run, i, n, rs, t, o, ws, h), +few: Sp.Le(Sp.Tree.count(Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs)))), U32.to_nat(40)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +p: Nat, parts: Hp.Ex(Th.Seens(), ss => Sp.And(Keeps(Sl2.Slots.of(y), ss, h), Knows(t, rs, ss, h)))) ->
  Asked(o2 => ws2 => h2 => Sa.Main.runs(Of(y, max, st, ps, gs, b, cs, q), run, i, n, rs, t, o2, ws2, h2), max, gs, Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs))), a, p,
    Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs)))))}, Cl.Ls(ws, a, Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs)))), Ss.Here.state(h), gs)):
  (+at, (+fine, (_, ((_, +zero), ((_, ((live, _), (hx, +good))), +talks))))) = main
  (+ss, (kp, +has)) = parts
  +x = {Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps} : Ss.Fix}
  +s = Sl2.Slots.of(y)
  +c = Sa.Now.on(n, Sa.Rows.role(b, rs))
  asked(o2 => ws2 => h2 => Sa.Main.runs(Of(y, max, st, ps, gs, b, cs, q), run, i, n, rs, t, o2, ws2, h2), y, pays, max, st, ps, gs, b, asks, ss, h, kp, live, ws, Ss.Call.trees(c), Pu.call(c), hx, few, a, ask, Ss.Call.fn(c), p,
    +ws2 => +h2 => back => runs.back(x, gs, b, s, cs, q, run, i, n, rs, t, h, ss, at, fine, zero, good, talks, has, ws2, h2, back))

# LEMMA: a call c of the program asks for a words with p steps. The same call goes on
def runs(+y: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, asks: Asks(y, pays, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +n: Sa.Now, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +main: Sa.Main.runs(Of(y, max, st, ps, gs, b, cs, q), run, i, n, rs, t, o, ws, h), +few: Sp.Le(Sp.Tree.count(Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs)))), U32.to_nat(40)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +p: Nat) ->
  Asked(o2 => ws2 => h2 => Sa.Main.runs(Of(y, max, st, ps, gs, b, cs, q), run, i, n, rs, t, o2, ws2, h2), max, gs, Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs))), a, p,
    Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(Ss.Call.trees(Sa.Now.on(n, Sa.Rows.role(b, rs)))))}, Cl.Ls(ws, a, Ss.Call.fn(Sa.Now.on(n, Sa.Rows.role(b, rs)))), Ss.Here.state(h), gs)):
  (_, (_, (keeps, _))) = main
  +x = {Ss.Fix{Sl2.Layout.role(y), Sp.Lim.none{}, max, st, ps} : Ss.Fix}
  +s = Sl2.Slots.of(y)
  runs.at(y, pays, max, st, ps, gs, b, asks, cs, q, run, i, n, rs, t, o, ws, h, main, few, a, ask, p, main.in(x, gs, b, s, cs, q, rs, t, h, keeps))

def cuts.back(+x: Ss.Fix, +gs: Cl2.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +h: Ss.Here, +ss: Th.Seens(),
  at: Sa.Run.at(run, i, Ss.Call.step(Fs.Prog.blocks(q), Ss.Give.call(v, Con{f, Sa.Rows.real(rs)}))), fine: Sa.Rows.fine(cs, run, Con{Sa.Row{f, Some{Sa.Held.end(j, y)}}, rs}), zero: Sa.Low.at(h, Ma.Rest.at(), 0n), good: Ss.T(Ss.Call.is_good(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)}))),
  talks: Sa.Main.talks(t, i), has: Knows(t, rs, ss, h), val: Value(rs, y, ss), +ws2: Ws(), +h2: Ss.Here, back: Back(x, s, ss, h, Ss.Call.trees(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)})), ws2, h2)) ->
  Sa.Main.cuts(Sa.Role{x, gs, b, s, cs, q}, run, i, v, y, f, j, rs, t, Ss.Go.goto{Nt.Wd.hdr{0n, Sa.Held.cut(j)}}, ws2, h2):
  (kp, ((marked, +same), (tight, all))) = back
  (at, (fine, (cut.out(x, gs, b, s, cs, q, rs, y, t, h2, ss, kp, knows.back(t, rs, ss, h, h2, same, has), val), ((marked, zero.back(h, h2, zero, same)), (talks, ({==}, (tight, (all, good))))))))

def cuts.at(+z: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, asks: Asks(z, pays, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  main: Sa.Main.cuts(Of(z, max, st, ps, gs, b, cs, q), run, i, v, y, f, j, rs, t, o, ws, h), +few: Sp.Le(Sp.Tree.count(Ss.Call.trees(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)}))), U32.to_nat(40)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +p: Nat, parts: Hp.Ex(Th.Seens(), ss => Sp.And(Keeps(Sl2.Slots.of(z), ss, h), Sp.And(Knows(t, rs, ss, h), Value(rs, y, ss))))) ->
  Asked(o2 => ws2 => h2 => Sa.Main.cuts(Of(z, max, st, ps, gs, b, cs, q), run, i, v, y, f, j, rs, t, o2, ws2, h2), max, gs, Sa.Held.cut(j), a, p,
    Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(Ss.Call.trees(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)}))))}, Cl.Ls(ws, a, Sa.Held.cut(j)), Ss.Here.state(h), gs)):
  (+at, (+fine, (_, ((_, +zero), (+talks, (_, ((live, _), (hx, +good)))))))) = main
  (+ss, (kp, (+has, +val))) = parts
  +x = {Ss.Fix{Sl2.Layout.role(z), Sp.Lim.none{}, max, st, ps} : Ss.Fix}
  +s = Sl2.Slots.of(z)
  +c = Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)})
  asked(o2 => ws2 => h2 => Sa.Main.cuts(Of(z, max, st, ps, gs, b, cs, q), run, i, v, y, f, j, rs, t, o2, ws2, h2), z, pays, max, st, ps, gs, b, asks, ss, h, kp, live, ws, Ss.Call.trees(c), Pu.call(c), hx, few, a, ask, Sa.Held.cut(j), p,
    +ws2 => +h2 => back => cuts.back(x, gs, b, s, cs, q, run, i, v, y, f, j, rs, t, h, ss, at, fine, zero, good, talks, has, val, ws2, h2, back))

# LEMMA: the cut of a frame asks for a words with p steps. It goes on, and the value y is still there
def cuts(+z: Rt.Layout, +pays: Py.Pays, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl2.Funs(), +b: Nat, asks: Asks(z, pays, b, gs), +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +run: Ro.Run, +i: Sa.Place, +v: Fl.Val, +y: Fl.Val, +f: Fl.Frame, +j: Sa.Held, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +o: Ss.Go, +ws: Ws(), +h: Ss.Here,
  +main: Sa.Main.cuts(Of(z, max, st, ps, gs, b, cs, q), run, i, v, y, f, j, rs, t, o, ws, h), +few: Sp.Le(Sp.Tree.count(Ss.Call.trees(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)}))), U32.to_nat(40)), +a: Nat, +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +p: Nat) ->
  Asked(o2 => ws2 => h2 => Sa.Main.cuts(Of(z, max, st, ps, gs, b, cs, q), run, i, v, y, f, j, rs, t, o2, ws2, h2), max, gs, Sa.Held.cut(j), a, p,
    Sp.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(Sp.Tree.count(Ss.Call.trees(Ss.Give.call(v, Con{f, Sa.Rows.role(b, rs)}))))}, Cl.Ls(ws, a, Sa.Held.cut(j)), Ss.Here.state(h), gs)):
  (_, (_, (keeps, _))) = main
  +x = {Ss.Fix{Sl2.Layout.role(z), Sp.Lim.none{}, max, st, ps} : Ss.Fix}
  +s = Sl2.Slots.of(z)
  cuts.at(z, pays, max, st, ps, gs, b, asks, cs, q, run, i, v, y, f, j, rs, t, o, ws, h, main, few, a, ask, p, cut.in(x, gs, b, s, cs, q, rs, y, t, h, keeps))
