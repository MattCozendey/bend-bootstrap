# collector: Rt.scan, one word at a time
# ======================================
#
# A call looks at one word, and at the next one when this is no pointer. Each fact says that a
# run at one of them goes on at the next word, and in which state.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv

def Scan(+k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs)

def one(-a: Maybe<&2, Nt.Wd>, -x: Nt.Wd, e: {a == Some{x} : Maybe<&2, Nt.Wd>}) -> {Nt.Wds.cons(a, Some{Nil{}}) == Some{[x]} : Maybe<&2, List<&2, Nt.Wd>>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Wds.cons(_, Some{Nil{}}) == Some{[x]} : Maybe<&2, List<&2, Nt.Wd>>}
  {==}

# the code for the second word of a call
def Other() -> Nt.Ins:
  Rt.Scan.word(Rt.Plus(Rt.L(0n), Rt.N(1n)), 1n, Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(2n))]))

# where a scan is: at a, the first word of a call; or at the one after a, whose word is w
type At is Data:
  At.first{a: Nat}
  At.second{a: Nat, w: Nt.Wd}

def At.at(u: At) -> Nat:
  match u:
    case At.first{a}:
      a
    case At.second{a, _}:
      1n+a

# the run from there on. q: the steps of the calls that it makes
def Run(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match u:
    case At.first{+a}:
      Scan(1n+q, a, m, r, g, fs)
    case At.second{+a, +w}:
      Nt.Ins.run(1n+q, Other(), [Nt.Wd.adr{a}, w], Hp.State.of(m, r, g), fs)

# a test of an address that an operation gives
def here(-x: Maybe<&2, Nt.Wd>, -b: Nat, -t: Nat, -ok: Bool, e: {x == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{b}, Nt.Wd.adr{t}) == Some{ok} : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(Nt.Test.lt{}, x, Some{Nt.Wd.adr{t}}) == Some{ok} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, x, Some{Nt.Wd.adr{b}}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, _, Some{Nt.Wd.adr{t}}) == Some{ok} : Maybe<&2, Bool>}
  h

# Runs
# ----

# the run of a function is that of its code
def body.run(d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(d), List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {Sp.Fn.run(1n+q, D.Fun.name(d), ws, s, fs) == Nt.Ins.run(1n+q, D.Fun.body(d), ws, s, fs) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == Nt.Ins.run(1n+q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Nt.Ins.run(1n+q, c, ws, s, fs)) == Nt.Ins.run(1n+q, c, ws, s, fs) : Nt.Res}
      {==}

# a code that goes on with c2 when its first test holds and its second one, of a new word w, does not
def skip.run(+q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +e: Nt.Exp, +o2: Nt.Test, +x2: Nt.Exp, +y2: Nt.Exp, +h2: Nt.Ins, +c2: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e1: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, e2: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, e3: {Nt.State.test(s, o2, x2, y2, Nt.Wds.snoc(ls, w)) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Nt.Ins.run(1n+q, Nt.Ins.if{o, x, y, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, m}, ls, s, fs) == Nt.Ins.run(1n+q, c2, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  +r = Nt.Ins.run(1n+q, c2, Nt.Wds.snoc(ls, w), s, fs)
  D.if.to(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+q, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, ls, s, fs), u => Nt.Ins.run(1n+q, m, ls, s, fs), r, e1,
    D.word.to(Nt.State.exp(s, e, ls), w, v => Nt.Ins.run(1n+q, Nt.Ins.if{o2, x2, y2, h2, c2}, Nt.Wds.snoc(ls, v), s, fs), r, e2,
      D.if.to(Nt.State.test(s, o2, x2, y2, Nt.Wds.snoc(ls, w)), False{}, u => Nt.Ins.run(1n+q, h2, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Ins.run(1n+q, c2, Nt.Wds.snoc(ls, w), s, fs), r, e3, {==})))

# The end
# -------

def end.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(a, end), le: Sp.Le(top, a)) -> {Run(At.first{a}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{a}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==},
    Inr{(O.lt.no(a, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

def end.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(1n+a, end), le: Sp.Le(top, 1n+a)) -> {Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  D.does.ok(Other(), q, [Nt.Wd.adr{a}, w], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s},
    Inr{(here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, False{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.no(1n+a, top, le)), (Nt.Wd.num{0n}, ({==}, {==})))})

def pass.end(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(At.at(u), end), +le: Sp.Le(top, At.at(u))) ->
  {Run(u, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  match u:
    case At.first{+a}:
      end.first(q, a, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, il, le)
    case At.second{+a, +w}:
      end.second(q, a, w, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, il, le)

# A word that is no pointer
# -------------------------

# after the first word, the same call looks at the second one
def plain.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) -> {Run(At.first{a}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Run(At.second{a, Nt.Mem.get(m, a)}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) : Nt.Res}:
  +w = Nt.Mem.get(m, a)
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  +go = Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(1n))])
  +ptr = {Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(1n)), Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.from()), go, Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.to()), Nt.Ins.call{Rt.Rt.move(), [Rt.L(1n)], Nt.Ins.store{Rt.L(0n), 0n, Rt.L(3n), go}}, go))} : Nt.Ins}
  Equal.trans(Nt.Res, Scan(1n+q, a, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs), Nt.Ins.run(1n+q, D.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{a}], s, fs), Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs),
    body.run(Rt.Fun.scan(), q, [Nt.Wd.adr{a}], s, fs, found, {==}),
    skip.run(q, Nt.Test.lt{}, Rt.L(0n), Rt.Reg(Nt.Reg.top()), Nt.Exp.load{Rt.L(0n), 0n}, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), ptr, Other(), Rt.Ret(Nt.Wd.num{0n}), [Nt.Wd.adr{a}], s, fs, w,
      O.lt.yes(a, top, lt), O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), no))

# after the second one there is a new call
def plain.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, 1n+a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) -> {Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Scan(q, 2n+a, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
  D.does.ok(Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, r, g), fs, Scan(q, 2n+a, m, r, g, fs),
    Inl{(here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Mem.get(m, 1n+a), (O.load(m, Hp.Eng.pages(g), end, a, 1n, e, le), Inr{(no, ([Nt.Wd.adr{2n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), {==})))})))})

# A pointer
# ---------

# what a pointer does: the code after the load
def Point.first(+q: Nat, +a: Nat, +x: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  +next = Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(1n))])
  D.Does(Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(1n)), Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.from()), next, Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.to()),
        Nt.Ins.call{Rt.Rt.move(), [Rt.L(1n)], Nt.Ins.store{Rt.L(0n), 0n, Rt.L(3n), next}},
        next))}, q, [Nt.Wd.adr{a}, x], s, fs, r)

def ptr.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b} : Nt.Wd},
  h: Point.first(q, a, Nt.Wd.ptr{t, d, b}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs, res)) -> {Run(At.first{a}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == res : Nt.Res}:
  D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs, res, found, {==},
    Inl{(O.lt.yes(a, top, lt), (Nt.Wd.ptr{t, d, b}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b}}, O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le),
      O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b}, v)), Inl{({==}, h)})))})

# what a pointer does: the code after the load
def Point.second(+q: Nat, +a: Nat, +w: Nt.Wd, +x: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  +next = Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(2n))])
  D.Does(Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Lt(Rt.L(3n), Rt.Reg(Nt.Reg.from()), next, Rt.Lt(Rt.L(3n), Rt.Reg(Nt.Reg.to()),
        Nt.Ins.call{Rt.Rt.move(), [Rt.L(2n)], Nt.Ins.store{Rt.L(0n), 1n, Rt.L(4n), next}},
        next))}, q, [Nt.Wd.adr{a}, w, x], s, fs, r)

def ptr.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, 1n+a) == Nt.Wd.ptr{t, d, b} : Nt.Wd},
  h: Point.second(q, a, w, Nt.Wd.ptr{t, d, b}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs, res)) -> {Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == res : Nt.Res}:
  +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
  D.does.ok(Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs, res,
    Inl{(here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Wd.ptr{t, d, b}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 1n), Some{Nt.Mem.get(m, 1n+a)}, Some{Nt.Wd.ptr{t, d, b}}, O.load(m, Hp.Eng.pages(g), end, a, 1n, e, le),
      O.some(Nt.Wd, Nt.Mem.get(m, 1n+a), Nt.Wd.ptr{t, d, b}, v)), Inl{({==}, h)})))})

# to a cell that stays
def out.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) -> {Run(At.first{a}, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match still:
    case Inl{x}:
      ptr.first(q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, c, lt, le, t, d, b, v,
        (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inl{(O.lt.yes(b, lo, x), ([Nt.Wd.adr{1n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+a}, O.plus(a, 1n, Ft.below(1n+a, end, c, le))), {==})))})))
    case Inr{+x}:
      ptr.first(q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, c, lt, le, t, d, b, v,
        (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), ([Nt.Wd.adr{1n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+a}, O.plus(a, 1n, Ft.below(1n+a, end, c, le))), {==})))})})))

# to a cell that stays
def out.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, 1n+a) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) -> {Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 2n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match still:
    case Inl{x}:
      ptr.second(q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 2n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, c, lt, le, t, d, b, v,
        (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inl{(O.lt.yes(b, lo, x), ([Nt.Wd.adr{2n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), {==})))})))
    case Inr{+x}:
      ptr.second(q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 2n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, c, lt, le, t, d, b, v,
        (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), ([Nt.Wd.adr{2n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), {==})))})})))

def pass.out(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) ->
  {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+At.at(u), m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case At.first{+a}:
      out.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, ord, lb, still)
    case At.second{+a, +w}:
      out.second(q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, ord, lb, still)

# to a cell that moves, or has moved, to z
def move.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) -> {Run(At.first{a}, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  +x = {Nt.Wd.ptr{t, d, z} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  ptr.first(q, a, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+a, Nt.Wds.set(m2, a, x), r2, g, fs), found, end, e, c, lt, le, t, d, b, v,
    (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to),
      ([Nt.Wd.ptr{t, d, b}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (a, (x, (Hp.State.of(Nt.Wds.set(m2, a, x), r2, g), ({==}, ({==}, (O.store(m2, r2, g, end, a, x, e, le, two),
        ([Nt.Wd.adr{1n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+a}, O.plus(a, 1n, Ft.below(1n+a, end, c, le))), {==}))))))))))))))})})))

# to a cell that moves, or has moved, to z
def move.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), +two: Sp.Le(2n, 1n+a), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, 1n+a) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) -> {Run(At.second{a, w}, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 2n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  +x = {Nt.Wd.ptr{t, d, z} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  ptr.second(q, a, w, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 2n+a, Nt.Wds.set(m2, 1n+a, x), r2, g, fs), found, end, e, c, lt, le, t, d, b, v,
    (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to),
      ([Nt.Wd.ptr{t, d, b}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (1n+a, (x, (Hp.State.of(Nt.Wds.set(m2, 1n+a, x), r2, g), ({==}, ({==}, (O.store(m2, r2, g, end, 1n+a, x, e, le, two),
        ([Nt.Wd.adr{2n+a}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), {==}))))))))))))))})})))

def pass.move(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +two: Sp.Le(2n, At.at(u)), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) ->
  {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+At.at(u), Nt.Wds.set(m2, At.at(u), Nt.Wd.ptr{t, d, z}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case At.first{+a}:
      move.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, two, t, d, b, v, from, to, lb, z, m2, top2, call)
    case At.second{+a, +w}:
      move.second(q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, two, t, d, b, v, from, to, lb, z, m2, top2, call)
