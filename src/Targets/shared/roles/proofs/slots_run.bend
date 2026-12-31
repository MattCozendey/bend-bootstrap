# roles: what the functions of the slots do
# =========================================
#
# Put, free and trim of slots.bend, and the two expressions that read a slot, run on a memory that holds a table (slots_table.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as Me
import ../../../../Compiler/Runtime/proofs/gc_does.bend as Do
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../slots.bend as Ss
import ./slots_table.bend as T

def Funs() -> Data:
  List<&2, Nt.Fun>

def St(m: T.Mem(), r: Gc.Regs, +g: Hp.Eng) -> Nt.State:
  Hp.State.of(m, r, g)

# the pages end at the address end, and c slots are from a on, past the words with numbers
def Place(+a: Nat, +c: Nat, +end: Nat, +g: Hp.Eng) -> Data:
  Gc.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Gc.And(Ft.Cap(Gc.Pages.most(), end), Gc.And(Gc.Le(32n, a), Gc.Le(Nat.add(c, Nat.add(a, c)), end))))

def in.state(+i: Nat, +a: Nat, +c: Nat, +end: Nat, +le: Gc.Le(Nat.add(c, Nat.add(a, c)), end), +hi: Gc.Le(1n+i, c)) -> Gc.Le(1n+Nat.add(i, a), end):
  L.lin([i, a, c, end], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hi, (le, Unit{})), {==})

def in.value(+i: Nat, +a: Nat, +c: Nat, +end: Nat, +le: Gc.Le(Nat.add(c, Nat.add(a, c)), end), +hi: Gc.Le(1n+i, c)) -> Gc.Le(1n+Nat.add(i, Nat.add(a, c)), end):
  L.lin([i, a, c, end], L.P{L.C{1n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}, L.V{3n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.V{2n}, L.P{L.V{1n}, L.V{2n}}}, L.V{3n}}], (hi, (le, Unit{})), {==})

def past.state(+i: Nat, +a: Nat, +lo: Gc.Le(32n, a)) -> Gc.Le(32n, Nat.add(i, a)):
  K.le.trans(32n, a, Nat.add(i, a), lo, L.le.up(i, a))

def past.value(+i: Nat, +a: Nat, +c: Nat, +lo: Gc.Le(32n, a)) -> Gc.Le(32n, Nat.add(i, Nat.add(a, c))):
  L.lin([i, a, c], L.C{32n}, L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, [L.F{L.C{32n}, L.V{1n}}], (lo, Unit{}), {==})

def low.end(+a: Nat, +c: Nat, +end: Nat, +lo: Gc.Le(32n, a), +le: Gc.Le(Nat.add(c, Nat.add(a, c)), end)) -> Gc.Le(32n, end):
  L.lin([a, c, end], L.C{32n}, L.V{2n}, [L.F{L.C{32n}, L.V{0n}}, L.F{L.P{L.V{1n}, L.P{L.V{0n}, L.V{1n}}}, L.V{2n}}], (lo, (le, Unit{})), {==})

def two(+b: Nat, h: Gc.Le(32n, b)) -> Gc.Le(2n, b):
  K.le.trans(2n, 32n, b, {==}, h)

def fits(+n: Nat, +end: Nat, +cap: Ft.Cap(Gc.Pages.most(), end), +h: Gc.Le(1n+n, end)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  Ft.below(n, end, cap, K.le.trans(n, 1n+n, end, L.le.up(1n, n), h))

# Expressions
# -----------

def used.keep(+m: T.Mem(), +b: Nat, +w: Nt.Wd, +n: Nat, +lo: Gc.Le(32n, b), hu: T.Used(m, n)) -> T.Used(Nt.Wds.set(m, b, w), n):
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Wds.set(m, b, w), 31n), Nt.Mem.get(m, 31n), Nt.Wd.num{n}, Me.get.other(m, b, 31n, w, Me.ne.gt(b, 31n, lo)), hu)

def used.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Gc.Le(32n, end), +n: Nat, +ls: T.Mem(), +hu: T.Used(m, n)) ->
  {Nt.State.exp(St(m, r, g), Ss.Exp.used(), ls) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}:
  %hu : {Nt.State.exp(St(m, r, g), Ss.Exp.used(), ls) == Some{_} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, 31n, 0n, e, le)

# the expression i gives the number k
def Num(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +k: Nat) -> Data:
  {Nt.State.exp(St(m, r, g), i, ls) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}

def adr.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +b: Nat, +hi: Num(m, r, g, ls, i, k), +f: {Nt.Nat.fits(Nat.add(k, b)) == True{} : Bool}) ->
  {Nt.State.exp(St(m, r, g), Rt.Plus(Rt.A(b), i), ls) == Some{Nt.Wd.adr{Nat.add(k, b)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), i, ls), Some{Nt.Wd.num{k}}, hi) : {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{b}}, _) == Some{Nt.Wd.adr{Nat.add(k, b)}} : Maybe<&2, Nt.Wd>}
  O.plus(b, k, f)

def load.exp(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +b: Nat, +hi: Num(m, r, g, ls, i, k),
  +le: Gc.Le(1n+Nat.add(k, b), end)) -> {Nt.State.exp(St(m, r, g), Nt.Exp.load{Rt.Plus(Rt.A(b), i), 0n}, ls) == Some{Nt.Mem.get(m, Nat.add(k, b))} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), Rt.Plus(Rt.A(b), i), ls), Some{Nt.Wd.adr{Nat.add(k, b)}}, adr.exp(m, r, g, ls, i, k, b, hi, fits(Nat.add(k, b), end, cap, le))) :
    {Nt.Exp.load.run(m, Hp.Eng.pages(g), _, 0n) == Some{Nt.Mem.get(m, Nat.add(k, b))} : Maybe<&2, Nt.Wd>}
  O.load(m, Hp.Eng.pages(g), end, Nat.add(k, b), 0n, e, le)

def test.of(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +ls: T.Mem(), +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +j: Nat, +k: Nat, +b: Bool, +hx: Num(m, r, g, ls, x, j), +hy: Num(m, r, g, ls, y, k),
  h: {Nt.Test.run(o, Nt.Wd.num{j}, Nt.Wd.num{k}) == Some{b} : Maybe<&2, Bool>}) -> {Nt.State.test(St(m, r, g), o, x, y, ls) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), x, ls), Some{Nt.Wd.num{j}}, hx) : {Nt.Exp.test.run(o, _, Nt.State.exp(St(m, r, g), y, ls)) == Some{b} : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), y, ls), Some{Nt.Wd.num{k}}, hy) : {Nt.Exp.test.run(o, Some{Nt.Wd.num{j}}, _) == Some{b} : Maybe<&2, Bool>}
  h

def state.of(x: T.Slot(), +m: T.Mem(), +s: Nat, +v: Nat, h: T.Slot.in(x, m, s, v)) -> {Nt.Mem.get(m, s) == T.Slot.word(x) : Nt.Wd}:
  match x h:
    case None{} h:
      h
    case Some{T.Full{_, _}} Tuple{h, _}:
      h

def value.of(+x: T.Slot(), +t: Nat, +w: Nt.Wd, +m: T.Mem(), +s: Nat, +v: Nat, e: {x == Some{T.Full{t, w}} : T.Slot()}, h: T.Slot.in(x, m, s, v)) -> {Nt.Mem.get(m, v) == w : Nt.Wd}:
  K.p2.snd({Nt.Mem.get(m, s) == Nt.Wd.num{1n+t} : Nt.Wd}, {Nt.Mem.get(m, v) == w : Nt.Wd}, (%e : T.Slot.in(_, m, s, v); h))

# the state of a slot below n, the number of those that are used
def state.yes(+xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +n: Nat, +hu: T.Used(m, n), +hn: Gc.Le(n, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c),
  +h: T.Has(xs, m, a, Nat.add(a, c)), +hi: Num(m, r, g, ls, i, k), +lt: Gc.Le(1n+k, n)) -> Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(T.At(xs, k))):
  match p:
    case Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}}:
      +kl = {K.le.trans(1n+k, n, T.Len(xs), lt, hn) : Gc.Le(1n+k, T.Len(xs))}
      +val = {Nt.State.exp(St(m, r, g), Nt.Exp.load{Rt.Plus(Rt.A(a), i), 0n}, ls) : Maybe<&2, Nt.Wd>}
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(St(m, r, g), Nt.Test.lt{}, i, Ss.Exp.used(), ls), Some{True{}},
        test.of(m, r, g, ls, Nt.Test.lt{}, i, Ss.Exp.used(), k, n, True{}, hi, used.exp(m, r, g, end, e, low.end(a, c, end, lo, le), n, ls, hu), O.less.yes(k, n, lt))) :
        {Nt.Exp.if.run(_, val, Some{Nt.Wd.num{0n}}) == Some{T.Slot.word(T.At(xs, k))} : Maybe<&2, Nt.Wd>}
      %state.of(T.At(xs, k), m, Nat.add(k, a), Nat.add(k, Nat.add(a, c)), T.has.at(xs, k, m, a, Nat.add(a, c), kl, h)) : {val == Some{_} : Maybe<&2, Nt.Wd>}
      load.exp(m, r, g, end, e, cap, ls, i, k, a, hi, in.state(k, a, c, end, le, K.le.trans(1n+k, T.Len(xs), c, kl, hc)))

def state.if(b: Bool, +xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, +hu: T.Used(m, T.Len(xs)), +hc: Gc.Le(T.Len(xs), c),
  +h: T.Has(xs, m, a, Nat.add(a, c)), +hi: Num(m, r, g, ls, i, k), +lt: {Nat.is_lt(k, T.Len(xs)) == b : Bool}) -> Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(T.At(xs, k))):
  match b p:
    case True{} +p:
      state.yes(xs, m, r, g, a, c, end, p, ls, i, k, T.Len(xs), hu, K.le.refl(T.Len(xs)), hc, h, hi, K.lt.le(k, T.Len(xs), lt))
    case False{} Tuple{+e, Tuple{_, Tuple{+lo, +le}}}:
      +n = T.Len(xs)
      +out = {K.lt.not(k, n, lt) : Gc.Le(n, k)}
      %Equal.sym(Maybe<&2, Bool>, Nt.State.test(St(m, r, g), Nt.Test.lt{}, i, Ss.Exp.used(), ls), Some{False{}},
        test.of(m, r, g, ls, Nt.Test.lt{}, i, Ss.Exp.used(), k, n, False{}, hi, used.exp(m, r, g, end, e, low.end(a, c, end, lo, le), n, ls, hu), O.less.no(k, n, out))) :
        {Nt.Exp.if.run(_, Nt.State.exp(St(m, r, g), Nt.Exp.load{Rt.Plus(Rt.A(a), i), 0n}, ls), Some{Nt.Wd.num{0n}}) == Some{T.Slot.word(T.At(xs, k))} : Maybe<&2, Nt.Wd>}
      %Equal.sym(T.Slot(), T.At(xs, k), None{}, T.at.past(xs, k, out)) : {Some{Nt.Wd.num{0n}} == Some{T.Slot.word(_)} : Maybe<&2, Nt.Wd>}
      {==}

# FACT: Slot.state gives the state of any slot, 0 when it is free or past the last one
def state.exp(+xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, t: T.Table(xs, m, a, c), +hi: Num(m, r, g, ls, i, k)) ->
  Num(m, r, g, ls, Ss.Slot.state(Ss.Slots{a, c}, i), T.Slot.state(T.At(xs, k))):
  match t:
    case Tuple{+hu, Tuple{+hc, +h}}:
      state.if(Nat.is_lt(k, T.Len(xs)), xs, m, r, g, a, c, end, p, ls, i, k, hu, hc, h, hi, {==})

def full.in(xs: T.Slots(), k: Nat, +f: T.Full, +e: {T.At(xs, k) == Some{f} : T.Slot()}) -> Gc.Le(1n+k, T.Len(xs)):
  match xs k:
    case Nil{} _:
      K.ff(Gc.Le(1n+k, 0n), Equal.cong(T.Slot(), Bool, x => Maybe.is_some(&2, T.Full, x), None{}, Some{f}, e))
    case Con{_, +rest} 0n:
      K.le.of_zero(T.Len(rest))
    case Con{_, +rest} 1n+(+q):
      full.in(rest, q, f, e)

# FACT: Slot.value gives the value of a slot that is not free
def value.exp(+xs: T.Slots(), +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, p: Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +k: Nat, t: T.Table(xs, m, a, c), +hi: Num(m, r, g, ls, i, k),
  +s: Nat, +w: Nt.Wd, +has: {T.At(xs, k) == Some{T.Full{s, w}} : T.Slot()}) -> {Nt.State.exp(St(m, r, g), Ss.Slot.value(Ss.Slots{a, c}, i), ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p t:
    case Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}} Tuple{_, Tuple{+hc, +h}}:
      +kl = {full.in(xs, k, T.Full{s, w}, has) : Gc.Le(1n+k, T.Len(xs))}
      %value.of(T.At(xs, k), s, w, m, Nat.add(k, a), Nat.add(k, Nat.add(a, c)), has, T.has.at(xs, k, m, a, Nat.add(a, c), kl, h)) : {Nt.State.exp(St(m, r, g), Ss.Slot.value(Ss.Slots{a, c}, i), ls) == Some{_} : Maybe<&2, Nt.Wd>}
      load.exp(m, r, g, end, e, cap, ls, i, k, Nat.add(a, c), hi, in.value(k, a, c, end, le, K.le.trans(1n+k, T.Len(xs), c, kl, hc)))

# A slot is written
# -----------------

def Slot.mem(+m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, x: T.Slot()) -> T.Mem():
  T.Mem.slot(m, Nat.add(i, a), Nat.add(i, Nat.add(a, c)), x)

def does.set(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, p: Place(a, c, end, g), +ls: T.Mem(), +i: Nt.Exp, +t: Nt.Exp, +v: Nt.Exp, +d: Nt.Ins, +k: Nat, +x: T.Slot(), +q: Nat, +fs: Funs(), +z: Nt.Res, +hk: Gc.Le(1n+k, c),
  +hi: Num(m, r, g, ls, i, k), +hj: Num(Nt.Wds.set(m, Nat.add(k, a), T.Slot.word(x)), r, g, ls, i, k), +ht: {Nt.State.exp(St(m, r, g), t, ls) == Some{T.Slot.word(x)} : Maybe<&2, Nt.Wd>},
  +hv: {Nt.State.exp(St(Nt.Wds.set(m, Nat.add(k, a), T.Slot.word(x)), r, g), v, ls) == Some{T.Slot.value(x)} : Maybe<&2, Nt.Wd>}, h: Do.Does(d, q, ls, St(Slot.mem(m, a, c, k, x), r, g), fs, z)) ->
  Do.Does(Ss.Slots.set(Ss.Slots{a, c}, i, t, v, d), q, ls, St(m, r, g), fs, z):
  match p:
    case Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}}:
      +s = Nat.add(k, a)
      +u = Nat.add(k, Nat.add(a, c))
      +n = {Nt.Wds.set(m, s, T.Slot.word(x)) : T.Mem()}
      +ls1 = in.state(k, a, c, end, le, hk)
      +ls2 = in.value(k, a, c, end, le, hk)
      (s, (T.Slot.word(x), (St(n, r, g), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), Rt.Plus(Rt.A(a), i), ls), Some{Nt.Wd.adr{s}}, adr.exp(m, r, g, ls, i, k, a, hi, fits(s, end, cap, ls1))) : {Nt.Wd.plus(_, 0n) == Some{s} : Maybe<&2, Nat>}; {==}),
        (ht, (O.store(m, r, g, end, s, T.Slot.word(x), e, ls1, two(s, past.state(k, a, lo))),
          (u, (T.Slot.value(x), (St(Slot.mem(m, a, c, k, x), r, g), ((%Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(n, r, g), Rt.Plus(Rt.A(Nat.add(a, c)), i), ls), Some{Nt.Wd.adr{u}}, adr.exp(n, r, g, ls, i, k, Nat.add(a, c), hj, fits(u, end, cap, ls2))) :
            {Nt.Wd.plus(_, 0n) == Some{u} : Maybe<&2, Nat>}; {==}), (hv, (O.store(n, r, g, end, u, T.Slot.value(x), e, ls2, two(u, past.value(k, a, c, lo))), h))))))))))))

# Put
# ---

# k: how many slots get a place first, the ones from n on
def Put.mem(k: Nat, +m: T.Mem(), +a: Nat, +c: Nat, +n: Nat, +i: Nat, x: T.Slot()) -> T.Mem():
  match k:
    case 0n:
      Slot.mem(m, a, c, i, x)
    case 1n+p:
      Put.mem(p, Nt.Wds.set(Slot.mem(m, a, c, n, None{}), 31n, Nt.Wd.num{1n+n}), a, c, 1n+n, i, x)

def Far(k: Nat, +n: Nat, +i: Nat) -> Data:
  match k:
    case 0n:
      Gc.Le(1n+i, n)
    case 1n+p:
      {Nat.add(p, n) == i : Nat}

def far.next(p: Nat, +n: Nat, +i: Nat, h: Far(1n+p, n, i)) -> Far(p, 1n+n, i):
  match p:
    case 0n:
      %h : Gc.Le(1n+_, 1n+n)
      K.le.refl(1n+n)
    case 1n+(+q):
      %Equal.sym(Nat, Nat.add(q, 1n+n), 1n+Nat.add(q, n), K.add.succ(q, n)) : {_ == i : Nat}
      h

def far.le(+p: Nat, +n: Nat, +i: Nat, h: Far(1n+p, n, i)) -> Gc.Le(n, i):
  %h : Gc.Le(n, _)
  L.le.up(p, n)

def Put.args(+i: Nat, +x: T.Slot()) -> T.Mem():
  [Nt.Wd.num{i}, T.Slot.word(x), T.Slot.value(x)]

def used.slot(+m: T.Mem(), +a: Nat, +c: Nat, +i: Nat, +x: T.Slot(), +n: Nat, +lo: Gc.Le(32n, a), hu: T.Used(m, n)) -> T.Used(Slot.mem(m, a, c, i, x), n):
  used.keep(Nt.Wds.set(m, Nat.add(i, a), T.Slot.word(x)), Nat.add(i, Nat.add(a, c)), T.Slot.value(x), n, past.value(i, a, c, lo), used.keep(m, Nat.add(i, a), T.Slot.word(x), n, past.state(i, a, lo), hu))

def used.more(+m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +cap: Ft.Cap(Gc.Pages.most(), end), +le: Gc.Le(32n, end), +n: Nat, +ls: T.Mem(), +hu: T.Used(m, n), +hn: Gc.Le(1n+n, end)) ->
  Num(m, r, g, ls, Nt.Exp.op{Nt.Op.add{}, Ss.Exp.used(), Rt.N(1n)}, 1n+n):
  %Equal.sym(Maybe<&2, Nt.Wd>, Nt.State.exp(St(m, r, g), Ss.Exp.used(), ls), Some{Nt.Wd.num{n}}, used.exp(m, r, g, end, e, le, n, ls, hu)) : {Nt.Exp.op.run(Nt.Op.add{}, _, Some{Nt.Wd.num{1n}}) == Some{Nt.Wd.num{1n+n}} : Maybe<&2, Nt.Wd>}
  O.add(n, 1n, Ft.below(1n+n, end, cap, hn))

# FACT: put writes the slot i, when there is such a slot. The slots before it that had no place are free
def put.run(k: Nat, q: Nat, +b: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, +p: Place(a, c, end, g), +fs: Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(b)}) == Some{Ss.Fun.put(b, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
  +n: Nat, +i: Nat, +x: T.Slot(), +hu: T.Used(m, n), +hi: Gc.Le(1n+i, c), +far: Far(k, n, i), +steps: Gc.Le(1n+k, q)) ->
  {Gc.Fn.run(q, Nt.Fn.rt{Ss.Code.put(b)}, Put.args(i, x), St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(Put.mem(k, m, a, c, n, i, x), r, g)} : Nt.Res}:
  match k q p:
    case k 0n _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ss.Code.put(b)}, Put.args(i, x), St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(Put.mem(k, m, a, c, n, i, x), r, g)} : Nt.Res}, steps)
    case 0n 1n+(+u) Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}}:
      +ls = Put.args(i, x)
      +z = {Nt.Res.ret{Nt.Wd.num{0n}, St(Slot.mem(m, a, c, i, x), r, g)} : Nt.Res}
      Do.fun.run(Ss.Fun.put(b, Ss.Slots{a, c}), u, ls, St(m, r, g), fs, z, found, {==},
        Inl{(test.of(m, r, g, ls, Nt.Test.lt{}, Rt.L(0n), Ss.Exp.used(), i, n, True{}, {==}, used.exp(m, r, g, end, e, low.end(a, c, end, lo, le), n, ls, hu), O.less.yes(i, n, far)),
          does.set(m, r, g, a, c, end, (e, (cap, (lo, le))), ls, Rt.L(0n), Rt.L(1n), Rt.L(2n), Rt.Ret(Nt.Wd.num{0n}), i, x, u, fs, z, hi, {==}, {==}, {==}, {==}, (Nt.Wd.num{0n}, ({==}, {==}))))})
    case 1n+(+j) 1n+(+u) Tuple{+e, Tuple{+cap, Tuple{+lo, +le}}}:
      +ls = Put.args(i, x)
      +low = {low.end(a, c, end, lo, le) : Gc.Le(32n, end)}
      +ni = {far.le(j, n, i, far) : Gc.Le(n, i)}
      +nc = {K.le.trans(1n+n, 1n+i, c, ni, hi) : Gc.Le(1n+n, c)}
      +m1 = {Nt.Wds.set(m, Nat.add(n, a), Nt.Wd.num{0n}) : T.Mem()}
      +m2 = {Slot.mem(m, a, c, n, None{}) : T.Mem()}
      +m3 = {Nt.Wds.set(m2, 31n, Nt.Wd.num{1n+n}) : T.Mem()}
      +z = {Nt.Res.ret{Nt.Wd.num{0n}, St(Put.mem(j, m3, a, c, 1n+n, i, x), r, g)} : Nt.Res}
      +hu1 = {used.keep(m, Nat.add(n, a), Nt.Wd.num{0n}, n, past.state(n, a, lo), hu) : T.Used(m1, n)}
      +hu2 = {used.slot(m, a, c, n, None{}, n, lo, hu) : T.Used(m2, n)}
      +out = {K.le.trans(1n+n, Nat.add(n, 1n+a), end, L.lin([n, a], L.P{L.C{1n}, L.V{0n}}, L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, [], Unit{}, {==}), (%Equal.sym(Nat, Nat.add(n, 1n+a), 1n+Nat.add(n, a), K.add.succ(n, a)) : Gc.Le(_, end); in.state(n, a, c, end, le, nc))) : Gc.Le(1n+n, end)}
      Do.fun.run(Ss.Fun.put(b, Ss.Slots{a, c}), u, ls, St(m, r, g), fs, z, found, {==},
        Inr{(test.of(m, r, g, ls, Nt.Test.lt{}, Rt.L(0n), Ss.Exp.used(), i, n, False{}, {==}, used.exp(m, r, g, end, e, low, n, ls, hu), O.less.no(i, n, ni)),
          Inl{(O.less.yes(i, c, hi),
            does.set(m, r, g, a, c, end, (e, (cap, (lo, le))), ls, Ss.Exp.used(), Rt.N(0n), Rt.W(Nt.Wd.nil{}), Nt.Ins.store{Rt.A(Ss.Used.at()), 0n, Nt.Exp.op{Nt.Op.add{}, Ss.Exp.used(), Rt.N(1n)}, Rt.Go(Ss.Code.put(b), [Rt.L(0n), Rt.L(1n), Rt.L(2n)])},
              n, None{}, u, fs, z, nc, used.exp(m, r, g, end, e, low, n, ls, hu), used.exp(m1, r, g, end, e, low, n, ls, hu1), {==}, {==},
              (31n, (Nt.Wd.num{1n+n}, (St(m3, r, g), ({==}, (used.more(m2, r, g, end, e, cap, low, n, ls, hu2, out), (O.store(m2, r, g, end, 31n, Nt.Wd.num{1n+n}, e, low, {==}),
                (ls, ({==}, put.run(j, u, b, m3, r, g, a, c, end, (e, (cap, (lo, le))), fs, found, 1n+n, i, x, Me.get.same(m2, 31n, Nt.Wd.num{1n+n}), hi, far.next(j, n, i, far), steps)))))))))))})})

# FACT: and it gives none when there is no such slot
def put.none(q: Nat, +b: Nat, +m: T.Mem(), +r: Gc.Regs, +g: Hp.Eng, +a: Nat, +c: Nat, +end: Nat, p: Place(a, c, end, g), +fs: Funs(), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Ss.Code.put(b)}) == Some{Ss.Fun.put(b, Ss.Slots{a, c})} : Maybe<&2, Nt.Fun>},
  +n: Nat, +i: Nat, +x: T.Slot(), +hu: T.Used(m, n), +hn: Gc.Le(n, c), +hi: Gc.Le(c, i), steps: Gc.Le(1n, q)) -> {Gc.Fn.run(q, Nt.Fn.rt{Ss.Code.put(b)}, Put.args(i, x), St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, St(m, r, g)} : Nt.Res}:
  match q p:
    case 0n _:
      K.ff({Gc.Fn.run(0n, Nt.Fn.rt{Ss.Code.put(b)}, Put.args(i, x), St(m, r, g), fs) == Nt.Res.ret{Nt.Wd.none{}, St(m, r, g)} : Nt.Res}, steps)
    case 1n+(+u) Tuple{+e, Tuple{_, Tuple{+lo, +le}}}:
      +ls = Put.args(i, x)
      Do.fun.run(Ss.Fun.put(b, Ss.Slots{a, c}), u, ls, St(m, r, g), fs, Nt.Res.ret{Nt.Wd.none{}, St(m, r, g)}, found, {==},
        Inr{(test.of(m, r, g, ls, Nt.Test.lt{}, Rt.L(0n), Ss.Exp.used(), i, n, False{}, {==}, used.exp(m, r, g, end, e, low.end(a, c, end, lo, le), n, ls, hu), O.less.no(i, n, K.le.trans(n, c, i, hn, hi))),
          Inr{(O.less.no(i, c, hi), (Nt.Wd.none{}, ({==}, {==})))})})
