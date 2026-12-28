# collector: Rt.scan and Rt.follow, one word at a time
# ====================================================
#
# A call of Rt.scan looks at one word, and at the next one when this is no pointer. Each fact
# says that a run at one of them goes on at the next word, and in which state. Rt.follow looks
# at the last word, and goes on when this has moved a cell.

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

# the next call after the word i of this one, and Rt.follow before it
def Next(+i: Nat) -> Nt.Ins:
  Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(1n+i))])

def More(+i: Nat) -> Nt.Ins:
  Nt.Ins.call{Rt.Rt.follow(), Rt.Scan.last(), Next(i)}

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
  +ptr = Rt.Scan.move(0n, Next(0n), More(0n))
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

# x is the word i of a call at a: 1 + i words are bound before it

# after a move: more, when the old space is longer now, else nx
def Longer(+nx: Nt.Ins, +more: Nt.Ins, +top: Nat, +top2: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{True{}} : Maybe<&2, Bool>}, D.Does(more, q, ls, s, fs, res)),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{False{}} : Maybe<&2, Bool>}, D.Does(nx, q, ls, s, fs, res)))

# to a cell that stays
def out.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D.Does(nx, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res)) -> D.Does(Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

# to a cell that moves, or has moved, to z
def move.first(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +b: Nat, +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(nx, more, top, top2, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), fs, res)) -> D.Does(Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, False{}} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, False{}}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (a, (x, (Hp.State.of(Nt.Wds.set(m2, a, x), r2, g), ({==}, ({==}, (O.store(m2, r2, g, end, a, x, e, le, two), h))))))))))))))})}))

# to a cell that stays
def out.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D.Does(nx, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res)) -> D.Does(Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

# to a cell that moves, or has moved, to z
def move.second(+q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +b: Nat, +le: Sp.Le(1n+1n+a, end), +two: Sp.Le(2n, 1n+a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(nx, more, top, top2, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], Hp.State.of(Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), fs, res)) -> D.Does(Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, False{}} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, False{}}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (1n+a, (x, (Hp.State.of(Nt.Wds.set(m2, 1n+a, x), r2, g), ({==}, ({==}, (O.store(m2, r2, g, end, 1n+a, x, e, le, two), h))))))))))))))})}))

# the next call
def next.does(+i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end)) ->
  D.Does(Next(i), q, Con{Nt.Wd.adr{a}, ls}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Scan(q, 1n+Nat.add(i, a), m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs)):
  ([Nt.Wd.adr{1n+Nat.add(i, a)}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n+i}), Nt.Wd.adr{1n+Nat.add(i, a)}, O.plus(a, 1n+i, Ft.below(1n+Nat.add(i, a), end, c, le))), {==}))

# the address of the last word
def sub.none(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def last(+a: Nat, h: {Nt.Nat.fits(a) == True{} : Bool}) -> {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+a}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  +s = sub.none(a)
  %s : {Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+a}, Nt.Wd.num{1n}) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
  O.minus(1n+a, 1n, K.le.of_zero(a), (%Equal.sym(Nat, Nat.sub(a, 0n), a, s) : {Nt.Nat.fits(_) == True{} : Bool}; h : {Nt.Nat.fits(Nat.sub(a, 0n)) == True{} : Bool}))

def Follow(+k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.follow()}, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs)

# Rt.follow at the last word z, and then the next call
def more.does(+i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +z: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end), +lz: Sp.Le(z, end), +m2: List<&2, Nt.Wd>, +top2: Nat,
  +follow: {Follow(q, z, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) -> D.Does(More(i), q, Con{Nt.Wd.adr{a}, ls}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, full, en, next}, g), fs, Scan(q, 1n+Nat.add(i, a), m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs)):
  ([Nt.Wd.adr{z}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), (one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+z}, Nt.Wd.num{1n}), Nt.Wd.adr{z}, last(z, Ft.below(z, end, c, lz))),
    (follow, next.does(i, q, a, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), m2, hp, lim, lo, hi, top2, full, en, next, g, fs, end, e, c, le))))))

# A pointer in a scan
# -------------------

# the code of a scan at a pointer: ls are the words before it
def Point(u: At, +q: Nat, +x: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match u:
    case At.first{+a}:
      D.Does(Rt.Scan.move(0n, Next(0n), More(0n)), q, [Nt.Wd.adr{a}, x], s, fs, r)
    case At.second{+a, +w}:
      D.Does(Rt.Scan.move(1n, Next(1n), More(1n)), q, [Nt.Wd.adr{a}, w, x], s, fs, r)

def ptr.any(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +res: Nt.Res,
  h: Point(u, q, Nt.Wd.ptr{t, d, b, False{}}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res)) -> {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == res : Nt.Res}:
  match u:
    case At.first{+a}:
      D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res, found, {==},
        Inl{(O.lt.yes(a, top, lt), (Nt.Wd.ptr{t, d, b, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le),
          O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, False{}}, v)), Inl{({==}, h)})))})
    case At.second{+a, +w}:
      +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
      D.does.ok(Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res,
        Inl{(here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Wd.ptr{t, d, b, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 1n), Some{Nt.Mem.get(m, 1n+a)}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.load(m, Hp.Eng.pages(g), end, a, 1n, e, le),
          O.some(Nt.Wd, Nt.Mem.get(m, 1n+a), Nt.Wd.ptr{t, d, b, False{}}, v)), Inl{({==}, h)})))})

def pass.out(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) ->
  {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+At.at(u), m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case At.first{+a}:
      ptr.any(At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), out.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, ord, lb, Next(0n), More(0n), Scan(q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), still, next.does(0n, q, a, [Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, le)))
    case At.second{+a, +w}:
      ptr.any(At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), out.second(q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, ord, lb, Next(1n), More(1n), Scan(q, 1n+1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), still, next.does(1n, q, a, [w, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, le)))

# the old space is no longer than before
def pass.old(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +two: Sp.Le(2n, At.at(u)), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +same: Sp.Le(top2, top)) ->
  {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+At.at(u), Nt.Wds.set(m2, At.at(u), Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case At.first{+a}:
      ptr.any(At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), move.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, top2, call, Next(0n), More(0n), Scan(q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), Inr{(O.lt.no(top, top2, same), next.does(0n, q, a, [Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), hp, lim, lo, hi, top2, full, en, next, g, fs, end, e, c, le))}))
    case At.second{+a, +w}:
      ptr.any(At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), move.second(q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, top2, call, Next(1n), More(1n), Scan(q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), Inr{(O.lt.no(top, top2, same), next.does(1n, q, a, [w, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, False{}}), hp, lim, lo, hi, top2, full, en, next, g, fs, end, e, c, le))}))

# it is longer, and y is its last word
def pass.new(u: At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+At.at(u), top), +le: Sp.Le(1n+At.at(u), end), +two: Sp.Le(2n, At.at(u)), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, At.at(u)) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end), +m4: List<&2, Nt.Wd>, +top4: Nat,
  +follow: {Follow(q, y, Nt.Wds.set(m2, At.at(u), Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g)} : Nt.Res}) -> {Run(u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+At.at(u), m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case At.first{+a}:
      ptr.any(At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), move.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, 1n+y, call, Next(0n), More(0n), Scan(q, 1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), more.does(0n, q, a, [Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), hp, lim, lo, hi, 1n+y, full, en, next, g, fs, end, e, c, le, ly, m4, top4, follow))}))
    case At.second{+a, +w}:
      ptr.any(At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, b, v, Scan(q, 1n+1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), move.second(q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, 1n+y, call, Next(1n), More(1n), Scan(q, 1n+1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), more.does(1n, q, a, [w, Nt.Wd.ptr{t, d, b, False{}}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, False{}}], y, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, False{}}), hp, lim, lo, hi, 1n+y, full, en, next, g, fs, end, e, c, le, ly, m4, top4, follow))}))

# Rt.follow
# ---------

def follow.plain(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Follow(1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)} : Nt.Res}:
  D.fun.run(Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, found, {==},
    (Nt.Mem.get(m, a), (O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), Inr{(no, (Nt.Wd.num{0n}, ({==}, {==})))})))

def follow.out(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: Sp.Le(b, end), still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b))) ->
  {Follow(1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)} : Nt.Res}:
  D.fun.run(Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, False{}}, v)), Inl{({==}, out.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, ord, lb, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, still, (Nt.Wd.num{0n}, ({==}, {==}))))})))

def follow.old(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +same: Sp.Le(top2, top)) ->
  {Follow(1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}:
  D.fun.run(Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, False{}}, v)), Inl{({==}, move.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, top2, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)}, Inr{(O.lt.no(top, top2, same), (Nt.Wd.num{0n}, ({==}, {==})))}))})))

def follow.new(+q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, False{}}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, False{}}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end)) ->
  {Follow(1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Follow(q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs) : Nt.Res}:
  D.fun.run(Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Follow(q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs), found, {==},
    (Nt.Wd.ptr{t, d, b, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, False{}}}, O.load(m, Hp.Eng.pages(g), end, a, 0n, e, le), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, False{}}, v)), Inl{({==}, move.first(q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, b, le, two, from, to, lb, z, m2, 1n+y, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Follow(q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, False{}}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), ([Nt.Wd.adr{y}], (one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+y}, Nt.Wd.num{1n}), Nt.Wd.adr{y}, last(y, Ft.below(y, end, c, ly))), {==})))}))})))
