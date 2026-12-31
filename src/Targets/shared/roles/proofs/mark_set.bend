# A main sets its mark
# ====================
#
# Mark.set puts an address in Reg.next, the address after which the next call is offered, and the words that are left for the time after a
# collection in Carry.at. LEMMA mark.run: then the next code runs. LEMMA mark.here: in this heap all is as it was, but for these two words, and
# it has a mark (Here.marked).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ./field_write.bend as Wo
import ../main.bend as Ma
import ./mark.bend as Mk

def MW() -> Data:
  Maybe<&2, Nt.Wd>

# The two numbers
# ---------------

# t: whether d words more end before the limit
def Point(t: Bool, far: Nat, lim: Nat) -> Nat:
  Bool.pick(Nat, t, far, lim)

def Over(t: Bool, far: Nat, lim: Nat) -> Nat:
  Bool.pick(Nat, t, 0n, Nat.sub(far, lim))

def Far(+r: Gc.Regs, +d: Nat) -> Nat:
  Nat.add(d, Gc.Regs.hp(r))

def Before(+r: Gc.Regs, +d: Nat) -> Bool:
  Nat.is_lt(Far(r, d), Hp.Regs.lim(r))

def Mark.point(+r: Gc.Regs, +d: Nat) -> Nat:
  Point(Before(r, d), Far(r, d), Hp.Regs.lim(r))

def Mark.over(+r: Gc.Regs, +d: Nat) -> Nat:
  Over(Before(r, d), Far(r, d), Hp.Regs.lim(r))

# the heap h with the mark d words after its cells
def Mark.here(h: Ss.Here, +d: Nat) -> Ss.Here:
  match h:
    case Ss.Here{m, +r, g, new, old}:
      Ss.Here{Nt.Mem.put([Nt.Wd.num{Mark.over(r, d)}], m, Ma.Carry.at()), Hp.Regs.keep(r, Nt.Wd.adr{Mark.point(r, d)}), g, new, old}

# Low words
# ---------

def start.low(+y: Rt.Layout, fine: Gc.Layout.fine(y)) -> Gc.Le(32n, Rt.Layout.start(y)):
  (low, _) = fine
  low

# the words below 32 are no part of a cell, and the memory has them
def low.apart(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +b: Nat, +le: Gc.Le(1n+b, 32n), fit: Gc.Regs.fit(y, r, new, old)) -> Gc.And(Hp.Spots.apart(new, b, 1n), Hp.Spots.apart(old, b, 1n)):
  match r fit:
    case Gc.Regs{+hp, _, +from, +to, +top, _, _, _} Inl{Tuple{_, Tuple{fn, Tuple{_, Tuple{fo, _}}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 32n, start, le, start.low(y, fine))
      (Hp.apart.below(new, start, hp, fn, b, 1n, low), Wr.old.below(from, to, old, Rt.Layout.old(y), top, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{e, Tuple{fo, _}}}}:
      +start = Rt.Layout.start(y)
      +low = K.le.trans(1n+b, 32n, start, le, start.low(y, fine))
      ((%Equal.sym(List<&2, Gc.Spot>, new, Nil{}, e) : Hp.Spots.apart(_, b, 1n); Unit{} : Hp.Spots.apart(new, b, 1n)), Wr.old.below(from, to, old, Rt.Layout.old(y), hp, fo, b, 1n, K.le.trans(1n+b, start, Rt.Layout.old(y), low, K.le.add(start, Rt.Layout.nursery(y)))))

def low.all(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(32n, Gc.Regs.end(r)):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{fo, te}}}}}:
      +start = Rt.Layout.start(y)
      +old1 = Rt.Layout.old(y)
      K.le.trans(32n, start, end, start.low(y, fine), K.le.trans(start, old1, end, K.le.add(start, Rt.Layout.nursery(y)), K.le.trans(old1, top, end, Wr.old.le(from, to, old, old1, top, fo), te)))
    case Gc.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{fo, Tuple{x, te}}}}}:
      +start = Rt.Layout.start(y)
      +old1 = Rt.Layout.old(y)
      K.le.trans(32n, hp, end, K.le.trans(32n, start, hp, start.low(y, fine), K.le.trans(start, old1, hp, K.le.add(start, Rt.Layout.nursery(y)), Wr.old.le(from, to, old, old1, hp, fo))), K.le.trans(hp, Nat.add(Rt.Layout.spare(y), lim), end, x, te))

# Expressions
# -----------

def Exp.far(+d: Nt.Exp) -> Nt.Exp:
  Rt.Plus(Rt.Reg(Nt.Reg.hp()), d)

def far.exp(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +d: Nat, he: {Nt.State.exp(Hp.State.of(m, r, g), e, ls) == Some{Nt.Wd.num{d}} : MW()}, fit: {Nt.Nat.fits(Far(r, d)) == True{} : Bool}) ->
  {Nt.State.exp(Hp.State.of(m, r, g), Exp.far(e), ls) == Some{Nt.Wd.adr{Far(r, d)}} : MW()}:
  match r:
    case Gc.Regs{+hp, +lim, +w1, +w2, +tp, +fu, +en, +nx}:
      %Equal.sym(MW(), Nt.State.exp(Hp.State.of(m, Gc.Regs{hp, lim, w1, w2, tp, fu, en, nx}, g), e, ls), Some{Nt.Wd.num{d}}, he) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{hp}}, _) == Some{Nt.Wd.adr{Nat.add(d, hp)}} : MW()}
      O.plus(hp, d, fit)

def lim.exp(+m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>) -> {Nt.State.exp(Hp.State.of(m, r, g), Rt.Reg(Nt.Reg.lim()), ls) == Some{Nt.Wd.adr{Hp.Regs.lim(r)}} : MW()}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def if.word(t: Bool, +a: Nat, +b: Nat, +x: MW(), +y: MW(), +e: {Nat.is_lt(a, b) == t : Bool}) -> {Nt.Exp.if.run(Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}), x, y) == Bool.pick(MW(), t, x, y) : MW()}:
  match t:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}), Some{True{}}, O.lt.yes(a, b, K.lt.le(a, b, e))) : {Nt.Exp.if.run(_, x, y) == x : MW()}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}), Some{False{}}, O.lt.no(a, b, K.lt.not(a, b, e))) : {Nt.Exp.if.run(_, x, y) == y : MW()}
      {==}

# the choice between p and q, when f and l have these addresses
def if.exp(s: Nt.State, +ls: List<&2, Nt.Wd>, +f: Nt.Exp, +l: Nt.Exp, +p: Nt.Exp, +q: Nt.Exp, +a: Nat, +b: Nat, hf: {Nt.State.exp(s, f, ls) == Some{Nt.Wd.adr{a}} : MW()}, hl: {Nt.State.exp(s, l, ls) == Some{Nt.Wd.adr{b}} : MW()}) ->
  {Nt.State.exp(s, Nt.Exp.if{Nt.Test.lt{}, f, l, p, q}, ls) == Bool.pick(MW(), Nat.is_lt(a, b), Nt.State.exp(s, p, ls), Nt.State.exp(s, q, ls)) : MW()}:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      +s0 = {Nt.State{m, gs, pg, max, oks} : Nt.State}
      +x = Nt.State.exp(s0, p, ls)
      +y = Nt.State.exp(s0, q, ls)
      +z = Bool.pick(MW(), Nat.is_lt(a, b), x, y)
      %Equal.sym(MW(), Nt.State.exp(s0, f, ls), Some{Nt.Wd.adr{a}}, hf) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, _, Nt.State.exp(s0, l, ls)), x, y) == z : MW()}
      %Equal.sym(MW(), Nt.State.exp(s0, l, ls), Some{Nt.Wd.adr{b}}, hl) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.adr{a}}, _), x, y) == z : MW()}
      if.word(Nat.is_lt(a, b), a, b, x, y, {==})

def two.exp(s: Nt.State, +ls: List<&2, Nt.Wd>, +o: Nt.Op, +p: Nt.Exp, +q: Nt.Exp, +x: Nt.Wd, +y: Nt.Wd, hp: {Nt.State.exp(s, p, ls) == Some{x} : MW()}, hq: {Nt.State.exp(s, q, ls) == Some{y} : MW()}) -> {Nt.State.exp(s, Nt.Exp.op{o, p, q}, ls) == Nt.Op.run(o, x, y) : MW()}:
  match s:
    case Nt.State{+m, +gs, +pg, +max, +oks}:
      +s0 = {Nt.State{m, gs, pg, max, oks} : Nt.State}
      %Equal.sym(MW(), Nt.State.exp(s0, p, ls), Some{x}, hp) : {Nt.Exp.op.run(o, _, Nt.State.exp(s0, q, ls)) == Nt.Op.run(o, x, y) : MW()}
      %Equal.sym(MW(), Nt.State.exp(s0, q, ls), Some{y}, hq) : {Nt.Exp.op.run(o, Some{x}, _) == Nt.Op.run(o, x, y) : MW()}
      {==}

def imm.exp(s: Nt.State, -ls: List<&2, Nt.Wd>, -w: Nt.Wd) -> {Nt.State.exp(s, Rt.W(w), ls) == Some{w} : MW()}:
  match s:
    case Nt.State{_, _, _, _, _}:
      {==}

def pick.point(t: Bool, +a: Nat, +b: Nat, -p: MW(), -q: MW(), hp: {p == Some{Nt.Wd.adr{a}} : MW()}, hq: {q == Some{Nt.Wd.adr{b}} : MW()}) -> {Bool.pick(MW(), t, p, q) == Some{Nt.Wd.adr{Point(t, a, b)}} : MW()}:
  match t:
    case True{}:
      hp
    case False{}:
      hq

def less.fits(+a: Nat, +b: Nat, +c: Nat, +le: Gc.Le(a, b), h: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(Nat.sub(a, c)) == True{} : Bool}:
  Wo.fits.less(Nat.sub(a, c), b, K.le.trans(Nat.sub(a, c), a, b, K.sub.le(a, c), le), h)

def pick.over(t: Bool, +a: Nat, +b: Nat, -p: MW(), -q: MW(), +e: {Nat.is_lt(a, b) == t : Bool}, +fit: {Nt.Nat.fits(a) == True{} : Bool}, hp: {p == Some{Nt.Wd.num{0n}} : MW()}, hq: {q == Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}) : MW()}) ->
  {Bool.pick(MW(), t, p, q) == Some{Nt.Wd.num{Over(t, a, b)}} : MW()}:
  match t:
    case True{}:
      hp
    case False{}:
      Equal.trans(MW(), q, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{a}, Nt.Wd.adr{b}), Some{Nt.Wd.num{Nat.sub(a, b)}}, hq, O.span(a, b, K.lt.not(a, b, e), less.fits(a, a, b, K.le.refl(a), fit)))

# e has the number d in the state of h
def Num(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +d: Nat) -> Data:
  {Nt.State.exp(Hp.State.of(m, r, g), e, ls) == Some{Nt.Wd.num{d}} : MW()}

def Point.exp(+d: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, Exp.far(d), Rt.Reg(Nt.Reg.lim()), Exp.far(d), Rt.Reg(Nt.Reg.lim())}

def Over.exp(+d: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.lt{}, Exp.far(d), Rt.Reg(Nt.Reg.lim()), Rt.N(0n), Rt.Span(Rt.Reg(Nt.Reg.lim()), Exp.far(d))}

def point.exp(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +d: Nat, +he: Num(m, r, g, ls, e, d), +fit: {Nt.Nat.fits(Far(r, d)) == True{} : Bool}) -> {Nt.State.exp(Hp.State.of(m, r, g), Point.exp(e), ls) == Some{Nt.Wd.adr{Mark.point(r, d)}} : MW()}:
  +s = Hp.State.of(m, r, g)
  +hf = far.exp(m, r, g, ls, e, d, he, fit)
  +hl = lim.exp(m, r, g, ls)
  Equal.trans(MW(), Nt.State.exp(s, Point.exp(e), ls), Bool.pick(MW(), Before(r, d), Nt.State.exp(s, Exp.far(e), ls), Nt.State.exp(s, Rt.Reg(Nt.Reg.lim()), ls)), Some{Nt.Wd.adr{Mark.point(r, d)}},
    if.exp(s, ls, Exp.far(e), Rt.Reg(Nt.Reg.lim()), Exp.far(e), Rt.Reg(Nt.Reg.lim()), Far(r, d), Hp.Regs.lim(r), hf, hl), pick.point(Before(r, d), Far(r, d), Hp.Regs.lim(r), Nt.State.exp(s, Exp.far(e), ls), Nt.State.exp(s, Rt.Reg(Nt.Reg.lim()), ls), hf, hl))

def over.exp(+m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +d: Nat, +he: Num(m, r, g, ls, e, d), +fit: {Nt.Nat.fits(Far(r, d)) == True{} : Bool}) -> {Nt.State.exp(Hp.State.of(m, r, g), Over.exp(e), ls) == Some{Nt.Wd.num{Mark.over(r, d)}} : MW()}:
  +s = Hp.State.of(m, r, g)
  +l = Rt.Reg(Nt.Reg.lim())
  +hf = far.exp(m, r, g, ls, e, d, he, fit)
  +hl = lim.exp(m, r, g, ls)
  Equal.trans(MW(), Nt.State.exp(s, Over.exp(e), ls), Bool.pick(MW(), Before(r, d), Nt.State.exp(s, Rt.N(0n), ls), Nt.State.exp(s, Rt.Span(l, Exp.far(e)), ls)), Some{Nt.Wd.num{Mark.over(r, d)}},
    if.exp(s, ls, Exp.far(e), l, Rt.N(0n), Rt.Span(l, Exp.far(e)), Far(r, d), Hp.Regs.lim(r), hf, hl),
    pick.over(Before(r, d), Far(r, d), Hp.Regs.lim(r), Nt.State.exp(s, Rt.N(0n), ls), Nt.State.exp(s, Rt.Span(l, Exp.far(e)), ls), {==}, fit, imm.exp(s, ls, Nt.Wd.num{0n}), two.exp(s, ls, Nt.Op.span{}, Exp.far(e), l, Nt.Wd.adr{Far(r, d)}, Nt.Wd.adr{Hp.Regs.lim(r)}, hf, hl)))

# The run
# -------

# the registers with another word in Reg.next have the same mark
def point.keep(r: Gc.Regs, -w: Nt.Wd, -d: Nat) -> {Mark.over(Hp.Regs.keep(r, w), d) == Mark.over(r, d) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def far.keep(r: Gc.Regs, -w: Nt.Wd, -d: Nat, h: {Nt.Nat.fits(Far(r, d)) == True{} : Bool}) -> {Nt.Nat.fits(Far(Hp.Regs.keep(r, w), d)) == True{} : Bool}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

def set.run(q: Nat, +i: Nat, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, he: {Nt.State.exp(s, e, ls) == Some{w} : MW()}) -> {Nt.Ins.run(q, Nt.Ins.set{i, e, c}, ls, s, fs) == Nt.Ins.run(q, c, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  match q:
    case 0n:
      Do.word.to(Nt.State.exp(s, e, ls), w, v => Nt.Ins.run(0n, c, ls, Nt.State.set(s, i, v), fs), Nt.Ins.run(0n, c, ls, Nt.State.set(s, i, w), fs), he, {==})
    case 1n+(+p):
      Do.word.to(Nt.State.exp(s, e, ls), w, v => Nt.Ins.run(1n+p, c, ls, Nt.State.set(s, i, v), fs), Nt.Ins.run(1n+p, c, ls, Nt.State.set(s, i, w), fs), he, {==})

# a store at a fixed address
def Stored(+s: Nt.State, +a: Nat, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +q: Nat, +w: Nt.Wd, +t: Nt.State) -> Data:
  {Nt.Res.word(Nt.State.exp(s, e, ls), v => Nt.Res.state(Nt.State.store(s, a, v), s2 => Nt.Ins.run(q, c, ls, s2, fs))) == Nt.Ins.run(q, c, ls, t, fs) : Nt.Res}

def stored(+s: Nt.State, +a: Nat, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>, +q: Nat, +w: Nt.Wd, +t: Nt.State, he: {Nt.State.exp(s, e, ls) == Some{w} : MW()}, ht: {Nt.State.store(s, a, w) == Some{t} : Maybe<&2, Nt.State>}) -> Stored(s, a, e, c, ls, fs, q, w, t):
  Do.word.to(Nt.State.exp(s, e, ls), w, v => Nt.Res.state(Nt.State.store(s, a, v), s2 => Nt.Ins.run(q, c, ls, s2, fs)), Nt.Ins.run(q, c, ls, t, fs), he,
    Do.state.to(Nt.State.store(s, a, w), t, s2 => Nt.Ins.run(q, c, ls, s2, fs), Nt.Ins.run(q, c, ls, t, fs), ht, {==}))

def put.run(q: Nat, +a: Nat, +e: Nt.Exp, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, he: {Nt.State.exp(Hp.State.of(m, r, g), e, ls) == Some{w} : MW()}, ht: {Nt.State.store(Hp.State.of(m, r, g), a, w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Ins.run(q, Ma.Low.put(a, e, c), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(q, c, ls, t, fs) : Nt.Res}:
  match q:
    case 0n:
      stored(Hp.State.of(m, r, g), a, e, c, ls, fs, 0n, w, t, he, ht)
    case 1n+(+p):
      stored(Hp.State.of(m, r, g), a, e, c, ls, fs, 1n+p, w, t, he, ht)

def low.end(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old), +a: Nat, +le: Gc.Le(1n+a, 32n)) -> Gc.Lt(a, Gc.Regs.end(r)):
  K.le.lt(a, Gc.Regs.end(r), K.le.trans(1n+a, 32n, Gc.Regs.end(r), le, low.all(y, fine, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live))))

# LEMMA. e: the number d of the words, before the mark is set and after it
def mark.run(+n: Nat, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +e: Nt.Exp, +d: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +fs: List<&2, Nt.Fun>,
  +e1: Num(m, r, g, ls, e, d), +e2: Num(m, Hp.Regs.keep(r, Nt.Wd.adr{Mark.point(r, d)}), g, ls, e, d), +fit: {Nt.Nat.fits(Far(r, d)) == True{} : Bool}) ->
  {Nt.Ins.run(n, Ma.Mark.set(e, c), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(n, c, ls, Ss.Here.state(Mark.here(Ss.Here{m, r, g, new, old}, d)), fs) : Nt.Res}:
  +w = {Nt.Wd.adr{Mark.point(r, d)} : Nt.Wd}
  +r2 = Hp.Regs.keep(r, w)
  +v = {Nt.Wd.num{Mark.over(r, d)} : Nt.Wd}
  +next = Ma.Low.put(Ma.Carry.at(), Over.exp(e), c)
  +s2 = Hp.State.of(m, r2, g)
  +t = Hp.State.of(Nt.Mem.put([v], m, Ma.Carry.at()), r2, g)
  +live2 = Hp.next(y, q, max, r, g, new, old, live, w)
  Equal.trans(Nt.Res, Nt.Ins.run(n, Ma.Mark.set(e, c), ls, Hp.State.of(m, r, g), fs), Nt.Ins.run(n, next, ls, s2, fs), Nt.Ins.run(n, c, ls, t, fs),
    (%Hp.set.next(m, r, g, w) : {Nt.Ins.run(n, Ma.Mark.set(e, c), ls, Hp.State.of(m, r, g), fs) == Nt.Ins.run(n, next, ls, _, fs) : Nt.Res};
      set.run(n, Nt.Reg.next(), Point.exp(e), next, ls, Hp.State.of(m, r, g), fs, w, point.exp(m, r, g, ls, e, d, e1, fit))),
    put.run(n, Ma.Carry.at(), Over.exp(e), c, ls, m, r2, g, fs, v, t, (%point.keep(r, w, d) : {Nt.State.exp(s2, Over.exp(e), ls) == Some{Nt.Wd.num{_}} : MW()}; over.exp(m, r2, g, ls, e, d, e2, far.keep(r, w, d, fit))),
      Hp.store(y, q, max, m, r2, g, new, old, live2, Ma.Carry.at(), v, low.end(y, fine, q, max, r2, g, new, old, live2, Ma.Carry.at(), {==}), {==})))

# What stays
# ----------

def point.le(t: Bool, +far: Nat, +lim: Nat, +e: {Nat.is_lt(far, lim) == t : Bool}) -> Gc.Le(Point(t, far, lim), lim):
  match t:
    case True{}:
      K.lt.weak(far, lim, e)
    case False{}:
      K.le.refl(lim)

def lim.keep(r: Gc.Regs, -w: Nt.Wd) -> {Hp.Regs.lim(Hp.Regs.keep(r, w)) == Hp.Regs.lim(r) : Nat}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

def next.is(r: Gc.Regs, -w: Nt.Wd) -> {Mk.Regs.next(Hp.Regs.keep(r, w)) == w : Nt.Wd}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA
def mark.marked(h: Ss.Here, +d: Nat) -> Mk.Here.marked(Mark.here(h, d)):
  match h:
    case Ss.Here{_, +r, _, _, _}:
      +w = {Nt.Wd.adr{Mark.point(r, d)} : Nt.Wd}
      (Mark.point(r, d), (next.is(r, w), (%Equal.sym(Nat, Hp.Regs.lim(Hp.Regs.keep(r, w)), Hp.Regs.lim(r), lim.keep(r, w)) : Gc.Le(Mark.point(r, d), _); point.le(Before(r, d), Far(r, d), Hp.Regs.lim(r), {==}))))

# LEMMA: what a word holds, it holds with the mark
def mark.keeps(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, live: Ss.Here.live(x, h), +d: Nat, +z: Gc.Tree, +w: Nt.Wd, +hz: Ss.Here.holds(h, z, w)) -> Ss.Here.holds(Mark.here(h, d), z, w):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +live0 = Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)
      +v = {Nt.Wd.num{Mark.over(r, d)} : Nt.Wd}
      +ap = low.apart(y, layout, r, new, old, Ma.Carry.at(), {==}, Wr.live.fit(y, q, max, r, g, new, old, live0))
      Ah.keep(z, m, new, old, Nt.Mem.put([v], m, Ma.Carry.at()), new, old, Ah.put(m, new, old, [v], Ma.Carry.at(), {==}, L.fst(Hp.Spots.apart(new, Ma.Carry.at(), 1n), Hp.Spots.apart(old, Ma.Carry.at(), 1n), ap), L.snd(Hp.Spots.apart(new, Ma.Carry.at(), 1n), Hp.Spots.apart(old, Ma.Carry.at(), 1n), ap)), w, hz)

def room.keep(r: Gc.Regs, -w: Nt.Wd, h: Gc.Regs.room(r, 0n)) -> Gc.Regs.room(Hp.Regs.keep(r, w), 0n):
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      h

# LEMMA: the heap is good, and has the room that it had
def mark.tight(x: Ss.Fix, h: Ss.Here, live: Ss.Here.tight(x, h), +d: Nat) -> Ss.Here.tight(x, Mark.here(h, d)):
  match x h live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, room}:
      +w = {Nt.Wd.adr{Mark.point(r, d)} : Nt.Wd}
      +v = {Nt.Wd.num{Mark.over(r, d)} : Nt.Wd}
      (Sh.live.in(y, q, max, st, ps, Nt.Mem.put([v], m, Ma.Carry.at()), Hp.Regs.keep(r, w), g, new, old, Hp.next(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, lv), w),
        Ah.flats.put([v], m, Ma.Carry.at(), max, {==}, Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, lv))), room.keep(r, w, room))

def Here.word(h: Ss.Here, +a: Nat) -> Nt.Wd:
  match h:
    case Ss.Here{m, _, _, _, _}:
      Nt.Mem.get(m, a)

# LEMMA: any other word is as it was
def mark.other(h: Ss.Here, +d: Nat, +a: Nat, +ne: {Nat.is_eq(Ma.Carry.at(), a) == False{} : Bool}) -> {Here.word(Mark.here(h, d), a) == Here.word(h, a) : Nt.Wd}:
  match h:
    case Ss.Here{+m, +r, _, _, _}:
      M.get.other(m, Ma.Carry.at(), a, Nt.Wd.num{Mark.over(r, d)}, ne)
