# roles: main goes on with its call and makes no offer
# ====================================================
#
# Fun.offer can find that no ticket is left, or that the block of the call would be too large. Then it moves the mark and goes to
# the call that main had. Here is that Sa.Main.runs holds there again.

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
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/turn_spec.bend as Ts
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../pays.bend as Py
import ../slots.bend as Sl
import ../main.bend as Ma
import ./closed.bend as Cl
import ./mark.bend as Mk
import ./block_spec.bend as S
import ./slots_table.bend as T
import ./offer_off.bend as Oo
import ./offer_levels.bend as Lv
import ./offer_slot.bend as Ot
import ./talk_held.bend as Th
import ./talk_slots.bend as Tl
import ./state.bend as Sa
import ./keep_state.bend as Ks

# Numbers
# -------

def carry.sum(+d: Nat, +hp: Nat, +l: Nat, +h: Gc.Le(hp, l), +g: Gc.Le(l, Nat.add(d, hp))) -> Gc.Le(Nat.sub(Nat.add(d, hp), l), d):
  +x = Nat.sub(Nat.add(d, hp), l)
  +e = {K.le.sub(l, Nat.add(d, hp), g) : {Nat.add(l, x) == Nat.add(d, hp) : Nat}}
  L.lin([x, d, l, hp], L.V{0n}, L.V{1n}, [L.F{L.V{3n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{0n}}, L.P{L.V{1n}, L.V{3n}}}], (h, (L.le.eq(Nat.add(l, x), Nat.add(d, hp), e), Unit{})), {==})

def carry.pick(b: Bool, +d: Nat, +hp: Nat, +l: Nat, +e: {Nat.is_lt(Nat.add(d, hp), l) == b : Bool}, +h: Gc.Le(hp, l)) -> Gc.Le(Oo.Pick(b, 0n, Nat.sub(Nat.add(d, hp), l)), d):
  match b:
    case True{}:
      K.le.of_zero(d)
    case False{}:
      carry.sum(d, hp, l, h, K.lt.not(Nat.add(d, hp), l, e))

# what is left of the distance after a collection is no more than the distance
def carry.le(+d: Nat, +r: Gc.Regs, +h: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r))) -> Gc.Le(Oo.Carry(d, r), d):
  carry.pick(Nat.is_lt(Oo.Past(d, r), Hp.Regs.lim(r)), d, Gc.Regs.hp(r), Hp.Regs.lim(r), {==}, h)

def mark.pick(b: Bool, +x: Nat, +l: Nat, +e: {Nat.is_lt(x, l) == b : Bool}) -> Gc.Le(Oo.Pick(b, x, l), l):
  match b:
    case True{}:
      K.lt.weak(x, l, e)
    case False{}:
      K.le.refl(l)

def marked.keep(r: Gc.Regs, +k: Nat, le: Gc.Le(k, Hp.Regs.lim(r))) -> Mk.Marked(Hp.Regs.keep(r, Nt.Wd.adr{k})):
  match r le:
    case Gc.Regs{_, _, _, _, _, _, _, _} le:
      (k, ({==}, le))

# the mark is an address before the end of the nursery
def marked.at(+d: Nat, +r: Gc.Regs) -> Mk.Marked(Hp.Regs.keep(r, Nt.Wd.adr{Oo.Mark(d, r)})):
  marked.keep(r, Oo.Mark(d, r), mark.pick(Nat.is_lt(Oo.Past(d, r), Hp.Regs.lim(r)), Oo.Past(d, r), Hp.Regs.lim(r), {==}))

def room.keep(r: Gc.Regs, +w: Nt.Wd, h: Gc.Regs.room(r, 0n)) -> Gc.Regs.room(Hp.Regs.keep(r, w), 0n):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

def room.zero(r: Gc.Regs, h: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r))) -> Gc.Regs.room(r, 0n):
  match r h:
    case Gc.Regs{_, _, _, _, _, _, _, _} h:
      h

# The low words
# -------------

# what the three writes leave
def off.mem(+pays: Py.Pays, +m: T.Mem(), +r: Gc.Regs, +d: Nat, +ss: Th.Seens(), +xs: T.Slots(), +new: Lv.Spots(), +old: Lv.Spots(), +a: Nat, +c: Nat, +la: Gc.Le(39n, a), +low: Tl.Low(new, old, Nat.add(c, Nat.add(a, c))), +h: Th.Table(ss, xs, m, new, old, a, c)) ->
  Gc.And(Th.Table(ss, xs, Oo.Mem(pays, m, r, d), new, old, a, c), Ah.Keeps(m, new, old, Oo.Mem(pays, m, r, d), new, old)):
  +e = Oo.Next(pays, d)
  +w1 = {Nt.Wd.num{e} : Nt.Wd}
  +w2 = {Nt.Wd.num{Oo.Few(pays, e)} : Nt.Wd}
  +w3 = {Nt.Wd.num{Oo.Carry(e, r)} : Nt.Wd}
  +m1 = {Nt.Wds.set(m, 25n, w1) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 38n, w2) : T.Mem()}
  +m3 = {Nt.Wds.set(m2, 28n, w3) : T.Mem()}
  +s1 = {Ks.low.set(ss, xs, m, new, old, a, c, 25n, w1, {==}, {==}, {==}, la, low, h) : Gc.And(Th.Table(ss, xs, m1, new, old, a, c), Ah.Keeps(m, new, old, m1, new, old))}
  +s2 = {Ks.low.set(ss, xs, m1, new, old, a, c, 38n, w2, {==}, {==}, {==}, la, low, L.fst(Th.Table(ss, xs, m1, new, old, a, c), Ah.Keeps(m, new, old, m1, new, old), s1)) : Gc.And(Th.Table(ss, xs, m2, new, old, a, c), Ah.Keeps(m1, new, old, m2, new, old))}
  +s3 = {Ks.low.set(ss, xs, m2, new, old, a, c, 28n, w3, {==}, {==}, {==}, la, low, L.fst(Th.Table(ss, xs, m2, new, old, a, c), Ah.Keeps(m1, new, old, m2, new, old), s2)) : Gc.And(Th.Table(ss, xs, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old))}
  (L.fst(Th.Table(ss, xs, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old), s3), Ah.keeps.trans(m, new, old, m2, new, old, m3, new, old,
    Ah.keeps.trans(m, new, old, m1, new, old, m2, new, old, L.snd(Th.Table(ss, xs, m1, new, old, a, c), Ah.Keeps(m, new, old, m1, new, old), s1), L.snd(Th.Table(ss, xs, m2, new, old, a, c), Ah.Keeps(m1, new, old, m2, new, old), s2)),
    L.snd(Th.Table(ss, xs, m3, new, old, a, c), Ah.Keeps(m2, new, old, m3, new, old), s3)))

# a word that is none of the three
def off.get(+pays: Py.Pays, +m: T.Mem(), +r: Gc.Regs, +d: Nat, +i: Nat, +n1: {Nat.is_eq(25n, i) == False{} : Bool}, +n2: {Nat.is_eq(38n, i) == False{} : Bool}, +n3: {Nat.is_eq(28n, i) == False{} : Bool}) -> {Nt.Mem.get(Oo.Mem(pays, m, r, d), i) == Nt.Mem.get(m, i) : Nt.Wd}:
  +e = Oo.Next(pays, d)
  +w1 = {Nt.Wd.num{e} : Nt.Wd}
  +w2 = {Nt.Wd.num{Oo.Few(pays, e)} : Nt.Wd}
  +w3 = {Nt.Wd.num{Oo.Carry(e, r)} : Nt.Wd}
  +m1 = {Nt.Wds.set(m, 25n, w1) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 38n, w2) : T.Mem()}
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m2, 28n, w3), i), Nt.Mem.get(m2, i), Nt.Mem.get(m, i), Me.get.other(m2, 28n, i, w3, n3),
    Equal.trans(Nt.Wd, Nt.Mem.get(m2, i), Nt.Mem.get(m1, i), Nt.Mem.get(m, i), Me.get.other(m1, 38n, i, w2, n2), Me.get.other(m, 25n, i, w1, n1)))

def off.steer(+pays: Py.Pays, +fine: Oo.Fine(pays), +m: T.Mem(), +r: Gc.Regs, +d: Nat, +dm: Gc.Le(d, Oo.Far()), +h: Gc.Le(Gc.Regs.hp(r), Hp.Regs.lim(r))) -> Ks.Steer(Oo.Mem(pays, m, r, d), Oo.Next(pays, d), Oo.Carry(Oo.Next(pays, d), r), Oo.Few(pays, Oo.Next(pays, d))):
  (+two, +least) = fine
  +e = Oo.Next(pays, d)
  +w1 = {Nt.Wd.num{e} : Nt.Wd}
  +w2 = {Nt.Wd.num{Oo.Few(pays, e)} : Nt.Wd}
  +w3 = {Nt.Wd.num{Oo.Carry(e, r)} : Nt.Wd}
  +m1 = {Nt.Wds.set(m, 25n, w1) : T.Mem()}
  +m2 = {Nt.Wds.set(m1, 38n, w2) : T.Mem()}
  +fe = {Oo.next.le(pays, d, dm, two) : Gc.Le(e, Oo.Far())}
  ((Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m2, 28n, w3), 25n), Nt.Mem.get(m2, 25n), w1, Me.get.other(m2, 28n, 25n, w3, {==}), Equal.trans(Nt.Wd, Nt.Mem.get(m2, 25n), Nt.Mem.get(m1, 25n), w1, Me.get.other(m1, 38n, 25n, w2, {==}), Me.get.same(m, 25n, w1))),
      (Me.get.same(m2, 28n, w3), Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m2, 28n, w3), 38n), Nt.Mem.get(m2, 38n), w2, Me.get.other(m2, 28n, 38n, w3, {==}), Me.get.same(m1, 38n, w2)))),
    (fe, (K.le.trans(Oo.Carry(e, r), e, Oo.Far(), carry.le(e, r, h), fe), Oo.few.le(pays, e, least))))

# The state
# ---------

# other frames change nothing of the function of a call, and any call can come by a goto
def on.fn(e: Ss.Call, +fs: List<&2, Fl.Frame>) -> {Ss.Call.fn(Sa.Call.on(e, fs)) == Ss.Call.fn(e) : Nt.Fn}:
  match e:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def goto.suits(+w: Nt.Wd, e: Ss.Call) -> {Ss.Go.suits(Ss.Go.goto{w}, e) == True{} : Bool}:
  match e:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{_, _, _, _}:
      {==}
    case Ss.Call.eval{_, _}:
      {==}
    case Ss.Call.apply{_, _, _, _}:
      {==}
    case Ss.Call.call{_, _, _, _, _}:
      {==}

def goto.at(+k: Nat, +e: Ss.Call, +fs: List<&2, Fl.Frame>) -> Gc.And({Ss.Go.fn(Ss.Go.goto{Nt.Wd.hdr{k, Ss.Call.fn(e)}}) == Some{Ss.Call.fn(Sa.Call.on(e, fs))} : Maybe<&2, Nt.Fn>}, Ss.T(Ss.Go.suits(Ss.Go.goto{Nt.Wd.hdr{k, Ss.Call.fn(e)}}, Sa.Call.on(e, fs)))):
  (Equal.cong(Nt.Fn, Maybe<&2, Nt.Fn>, f => Some{f}, Ss.Call.fn(e), Ss.Call.fn(Sa.Call.on(e, fs)), Equal.sym(Nt.Fn, Ss.Call.fn(Sa.Call.on(e, fs)), Ss.Call.fn(e), on.fn(e, fs))), goto.suits(Nt.Wd.hdr{k, Ss.Call.fn(e)}, Sa.Call.on(e, fs)))

def steer.free(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +d: Nat, +c: Nat, +k: Nat, h: Ks.Steer(m, d, c, k)) -> Sa.Free.at(Ss.Here{m, r, g, new, old}):
  (d, (c, (k, h)))

def flats.same(+m: T.Mem(), +n: T.Mem(), +max: Nat, +p: Nat, +le: Gc.Le(39n, p), +g: S.Same.below(p, m, n), h: Ah.Flats(m, max)) -> Ah.Flats(n, max):
  Ah.flats.move(m, n, max, Ot.below.get(p, m, n, 1n, K.le.trans(2n, 39n, p, {==}, le), g), h)

def live.keep(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +w: Nt.Wd, +live: Hp.Live(y, l, max, r, g, new, old)) -> Hp.Live(y, l, max, Hp.Regs.keep(r, w), g, new, old):
  Hp.next(y, l, max, r, g, new, old, live, w)

# FACT: main goes on. Before the end of an offer that is not made, the memory was mb, with the same words before the cells
def off.runs(+y: Rt.Layout, +l: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +gs: Cl.Funs(), +b: Nat, +a: Nat, +c: Nat, +cs: List<&2, Cu.Cut>, +q: Fs.Prog, +front: Ks.Front(y, a, c), +pays: Py.Pays, +fine: Oo.Fine(pays), +run: Ro.Run, +p: Sa.Place, +e: Ss.Call, +rs: List<&2, Sa.Row>, +t: Ro.Talk, +ws: T.Mem(), +k: Nat, +d: Nat, +dm: Gc.Le(d, Oo.Far()),
  +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +new: Lv.Spots(), +old: Lv.Spots(), +mb: T.Mem(), +r1: Gc.Regs, +i: Hp.Eng, +new2: Lv.Spots(), +old2: Lv.Spots(), +live: Hp.Live(y, l, max, r1, i, new2, old2), +room: Gc.Le(Gc.Regs.hp(r1), Hp.Regs.lim(r1)), +spans: Sa.Spans.at(Ss.Here{mb, r1, i, new2, old2}), +same: S.Same.below(Rt.Layout.start(y), m, mb), +keeps: Ah.Keeps(m, new, old, mb, new2, old2),
  h: Sa.Main.runs(Sa.Role{Ss.Fix{y, l, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, run, p, Sa.Now.call{e}, rs, t, Ss.Go.jump{Ss.Call.fn(e)}, ws, Ss.Here{m, r, g, new, old})) ->
  Sa.Main.runs(Sa.Role{Ss.Fix{y, l, max, st, ps}, gs, b, Sl.Slots{a, c}, cs, q}, run, p, Sa.Now.call{e}, rs, t, Ss.Go.goto{Nt.Wd.hdr{k, Ss.Call.fn(e)}}, ws, Ss.Here{Oo.Mem(pays, mb, r1, d), Oo.Regs(pays, r1, d), i, new2, old2}):
  match h:
    case Tuple{ra, Tuple{rf, Tuple{Tuple{_, Tuple{+ss, Tuple{Tuple{+xs, +tab}, Tuple{has, Tuple{bot, _}}}}}, Tuple{Tuple{_, +lr}, Tuple{Tuple{_, Tuple{Tuple{Tuple{_, +fl}, _}, Tuple{all, good}}}, talks}}}}}:
      +start = Rt.Layout.start(y)
      +n = Oo.Mem(pays, mb, r1, d)
      +e1 = Oo.Next(pays, d)
      +low = {Ks.front.low(y, a, c, front, l, max, r1, i, new2, old2, live) : Tl.Low(new2, old2, Nat.add(c, Nat.add(a, c)))}
      +la = {L.fst(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front) : Gc.Le(39n, a)}
      +past = {L.fst(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y)), L.snd(Gc.Le(39n, a), Gc.And(Gc.Le(Nat.add(c, Nat.add(a, c)), start), Gc.Le(start, Rt.Layout.old(y))), front)) : Gc.Le(Nat.add(c, Nat.add(a, c)), start)}
      +ls = {K.le.trans(39n, a, start, la, K.le.trans(a, Nat.add(c, Nat.add(a, c)), start, K.le.trans(a, Nat.add(a, c), Nat.add(c, Nat.add(a, c)), K.le.add(a, c), L.le.up(c, Nat.add(a, c))), past)) : Gc.Le(39n, start)}
      +tb = {Ks.table.same(ss, xs, start, m, mb, new, old, new2, old2, a, c, K.le.trans(32n, 39n, a, {==}, la), past, same, keeps, tab) : Th.Table(ss, xs, mb, new2, old2, a, c)}
      +two = {off.mem(pays, mb, r1, d, ss, xs, new2, old2, a, c, la, low, tb) : Gc.And(Th.Table(ss, xs, n, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n, new2, old2))}
      +kn = {Ah.keeps.trans(m, new, old, mb, new2, old2, n, new2, old2, keeps, L.snd(Th.Table(ss, xs, n, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n, new2, old2), two)) : Ah.Keeps(m, new, old, n, new2, old2)}
      +w = {Nt.Wd.adr{Oo.Mark(e1, r1)} : Nt.Wd}
      +e26 = {Equal.trans(Nt.Wd, Nt.Mem.get(n, 26n), Nt.Mem.get(mb, 26n), Nt.Mem.get(m, 26n), off.get(pays, mb, r1, d, 26n, {==}, {==}, {==}), Ot.below.get(start, m, mb, 26n, K.le.trans(27n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n, 26n) == Nt.Mem.get(m, 26n) : Nt.Wd}}
      +e30 = {Equal.trans(Nt.Wd, Nt.Mem.get(n, 30n), Nt.Mem.get(mb, 30n), Nt.Mem.get(m, 30n), off.get(pays, mb, r1, d, 30n, {==}, {==}, {==}), Ot.below.get(start, m, mb, 30n, K.le.trans(31n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n, 30n) == Nt.Mem.get(m, 30n) : Nt.Wd}}
      +e01 = {Equal.trans(Nt.Wd, Nt.Mem.get(n, 1n), Nt.Mem.get(mb, 1n), Nt.Mem.get(m, 1n), off.get(pays, mb, r1, d, 1n, {==}, {==}, {==}), Ot.below.get(start, m, mb, 1n, K.le.trans(2n, 39n, start, {==}, ls), same)) : {Nt.Mem.get(n, 1n) == Nt.Mem.get(m, 1n) : Nt.Wd}}
      (ra, (rf, ((steer.free(n, Hp.Regs.keep(r1, w), i, new2, old2, e1, Oo.Carry(e1, r1), Oo.Few(pays, e1), off.steer(pays, fine, mb, r1, d, dm, room)),
          (ss, ((xs, L.fst(Th.Table(ss, xs, n, new2, old2, a, c), Ah.Keeps(mb, new2, old2, n, new2, old2), two)), (Ks.has.ticket(t, Sa.Rows.mines(rs), ss, m, n, e26, has), (Ah.keep(Re.Frames.tree(Nil{}), m, new, old, n, new2, old2, kn, Ts.Turn.frame(), bot), Ks.spans.keep(mb, n, r1, w, i, i, new2, old2, new2, old2, spans)))))),
        ((marked.at(e1, r1), Equal.trans(Nt.Wd, Nt.Mem.get(n, 30n), Nt.Mem.get(m, 30n), Nt.Wd.num{0n}, e30, lr)),
          ((goto.at(k, e, Sa.Rows.role(b, rs)), (((live.keep(y, l, max, r1, i, new2, old2, w, live), Ah.flats.move(m, n, max, e01, fl)), room.keep(r1, w, room.zero(r1, room))),
            (Ah.keep.all(Ss.Call.trees(Sa.Call.on(e, Sa.Rows.role(b, rs))), m, new, old, n, new2, old2, kn, ws, all), good))), talks)))))
