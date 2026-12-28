# collector: Rt.slide
# ===================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_words.bend as W
import ./gc_move.bend as Mv

# What it does
# ------------

# the word w, when the words from the address to on go down by x
def Shift.word(+x: Nat, +to: Nat, w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.ptr{t, d, +a, +uw1745}:
      Nt.Wd.ptr{t, d, Bool.pick(Nat, Nat.is_lt(a, to), a, Nat.sub(a, x)), False{}}
    case w0:
      w0

def Shift.words(+x: Nat, +to: Nat, ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Shift.word(x, to, w), Shift.words(x, to, rest)}

# the word w is no pointer, or it points below to or between to and top
def Slides.word(+x: Nat, +to: Nat, +top: Nat, +w: Nt.Wd) -> Data:
  Sp.Alt(Sp.And(Hd.Plain(to, top, w), {Shift.word(x, to, w) == w : Nt.Wd}),
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Sp.And({w == Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}, Sp.Alt(Sp.Le(1n+a, to), Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top))))))))

def Slides(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(Slides.word(x, to, top, Nt.Mem.get(m, a)), Slides(p, x, to, top, m, 1n+a))

# One word
# --------

def Slide(+k: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs)

def Next.code() -> Nt.Ins:
  Rt.Go(Rt.Rt.slide(), [Rt.Plus(Rt.L(0n), Rt.N(1n)), Rt.Plus(Rt.L(1n), Rt.N(1n))])

# the word v goes to j; then the next word
def store.next(+q: Nat, +i: Nat, +j: Nat, +w: Nt.Wd, +v: Nt.Wd, +x: Nt.Exp, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), val: {Nt.State.exp(Hp.State.of(m, r, g), x, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w]) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  D.Does(Nt.Ins.store{Rt.L(1n), 0n, x, Next.code()}, q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w], Hp.State.of(m, r, g), fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs)):
  (j, (v, (Hp.State.of(Nt.Wds.set(m, j, v), r, g), ({==}, (val, (O.store(m, r, g, end, j, v, e, lj, two), ([Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}],
    (Mv.two(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}, O.plus(i, 1n, Ft.below(1n+i, end, c, li)), O.plus(j, 1n, Ft.below(1n+j, end, c, lj))), {==}))))))))

# the end
def slide.end(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, i)) ->
  {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  D.fun.run(Rt.Fun.slide(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==}, Inr{(O.lt.no(i, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

# a word that is no pointer
def slide.plain(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Mem.get(m, i)), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +w = Nt.Mem.get(m, i)
  D.fun.run(Rt.Fun.slide(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, w), r, g, fs), found, {==},
    Inl{(O.lt.yes(i, top, lt), (w, (O.load(m, Hp.Eng.pages(g), end, i, 0n, e, li), Inr{(no, store.next(q, i, j, w, w, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}))})))})

# a pointer: v is what its code stores
def slide.ptr(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd},
  h: D.Does(Rt.Lt(Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Reg(Nt.Reg.to()), Nt.Ins.store{Rt.L(1n), 0n, Rt.L(2n), Next.code()},
    Nt.Ins.store{Rt.L(1n), 0n, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Span(Rt.L(1n), Rt.L(0n))}}, Next.code()}), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, Nt.Wd.ptr{t, d, a, False{}}],
    Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res)) -> {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == res : Nt.Res}:
  D.fun.run(Rt.Fun.slide(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res, found, {==},
    Inl{(O.lt.yes(i, top, lt), (Nt.Wd.ptr{t, d, a, False{}}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{i}, 0n), Some{Nt.Mem.get(m, i)}, Some{Nt.Wd.ptr{t, d, a, False{}}}, O.load(m, Hp.Eng.pages(g), end, i, 0n, e, li),
      O.some(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, False{}}, w)), Inl{({==}, h)})))})

# whether the address of a pointer is below to
def test.adr(-a: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -b: Bool, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Exp.test.run(Nt.Test.lt{}, a, Some{y}) == Some{b} : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Exp.test.run(Nt.Test.lt{}, _, Some{y}) == Some{b} : Maybe<&2, Bool>}
  h

def slide.low(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}, +la: Sp.Le(a, end), +low: Sp.Le(1n+a, to)) ->
  {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, False{}}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +v = {Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}
  slide.ptr(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, a, w,
    Inl{(test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, True{}, O.adr.ptr(t, d, a, Hd.any(), Ft.below(a, end, c, la)), O.lt.yes(a, to, low)),
      store.next(q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}))})

def both(-o: Nt.Op, -a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Nt.Wd>, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, g: {b == Some{y} : Maybe<&2, Nt.Wd>}, h: {Nt.Op.run(o, x, y) == r : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.op.run(o, a, b) == r : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Exp.op.run(o, _, b) == r : Maybe<&2, Nt.Wd>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, g) : {Nt.Exp.op.run(o, Some{x}, _) == r : Maybe<&2, Nt.Wd>}
  h

def sub.le(+a: Nat, +x: Nat, +le: Sp.Le(x, a)) -> Sp.Le(Nat.sub(a, x), a):
  %K.le.sub(x, a, le) : Sp.Le(Nat.sub(a, x), _)
  L.le.up(x, Nat.sub(a, x))

def span.eq(-i: Nat, -j: Nat, -x: Nat, r: Maybe<&2, Nt.Wd>, dx: {Nat.sub(i, j) == x : Nat}, h: {r == Some{Nt.Wd.num{Nat.sub(i, j)}} : Maybe<&2, Nt.Wd>}) -> {r == Some{Nt.Wd.num{x}} : Maybe<&2, Nt.Wd>}:
  %dx : {r == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}
  h

def slide.high(+q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}, +la: Sp.Le(1n+a, end), +xt: Sp.Le(x, to), +high: Sp.Le(to, a)) ->
  {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Nat.sub(a, x), False{}}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +w0 = {Nt.Wd.ptr{t, d, a, False{}} : Nt.Wd}
  +b = Nat.sub(a, x)
  +v = {Nt.Wd.ptr{t, d, b, False{}} : Nt.Wd}
  +xa = K.le.trans(x, to, a, xt, high)
  +ba = sub.le(a, x, xa)
  +be = K.le.trans(1n+b, 1n+a, end, ba, la)
  +ai = K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), la)
  +ie = K.le.trans(i, 1n+i, end, K.le.succ(i, i, K.le.refl(i)), li)
  +adr = O.adr.ptr(t, d, a, Hd.any(), Ft.below(a, end, c, ai))
  slide.ptr(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, a, w,
    Inr{(test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, adr, O.lt.no(a, to, high)),
      store.next(q, i, j, w0, v, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Span(Rt.L(1n), Rt.L(0n))}}, m, r, g, fs, end, e, c, two, li, K.le.trans(1n+j, 1n+i, end, ji, li),
        Mv.with.at(Nt.Op.move{}, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j})), w0, Nt.Wd.adr{b}, Some{v},
          both(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), Nt.Wd.adr{a}, Nt.Wd.num{x}, Some{Nt.Wd.adr{b}}, adr,
            span.eq(i, j, x, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), dx, O.span(i, j, ji, Ft.below(Nat.sub(i, j), end, c, K.le.trans(Nat.sub(i, j), i, end, sub.le(i, j, ji), ie)))),
            O.minus(a, x, xa, Ft.below(b, end, c, K.le.trans(b, a, end, ba, ai)))),
          O.move(t, d, a, b, Ft.eight(b, end, c, be)))))})

# All words
# ---------

def lt.false(+a: Nat, +to: Nat, h: Sp.Le(to, a)) -> {Nat.is_lt(a, to) == False{} : Bool}:
  O.not.lt(a, to, h)

def slide.step(+q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), h: Slides.word(x, to, top, Nt.Mem.get(m, i))) ->
  {Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, Nt.Mem.get(m, i))), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  match h:
    case Inl{((no, _), fixed)}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Shift.word(x, to, Nt.Mem.get(m, i)), Nt.Mem.get(m, i), fixed) : {Slide(1n+q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, _), r, g, fs) : Nt.Res}
      slide.plain(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), no)
    case Inr{(+t, (+d, (+a, (+w, Inl{+low}))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, False{}}, w) : {Slide(1n+q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), True{}, K.le.lt(a, to, low)) : {Slide(1n+q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Nat.sub(a, x)), False{}}), r, g, fs) : Nt.Res}
      slide.low(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, a, w, K.le.trans(a, to, end, K.le.trans(a, 1n+a, to, K.le.succ(a, a, K.le.refl(a)), low), tt), low)
    case Inr{(+t, (+d, (+a, (+w, Inr{(+high, la)}))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, False{}}, w) : {Slide(1n+q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, lt.false(a, to, high)) : {Slide(1n+q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Nat.sub(a, x)), False{}}), r, g, fs) : Nt.Res}
      slide.high(q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, ji, dx, t, d, a, w, K.le.trans(1n+a, top, end, la, te), xt, high)

def slides.words(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +a: Nat, +same: {Hp.Mem.words(n, m2, a) == Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}, h: Slides(n, x, to, top, m, a)) -> Slides(n, x, to, top, m2, a):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, t}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, a), Nt.Mem.get(m, a), W.same.first(p, m, a, m2, a, same)) : Slides.word(x, to, top, _); w : Slides.word(x, to, top, Nt.Mem.get(m2, a))),
        slides.words(p, x, to, top, m, m2, 1n+a, W.same.rest(p, m, a, m2, a, same), t))

def slide.run(k: Nat, n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Rt.Fun.slide()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Slides(n, x, to, top, m, i)) ->
  {Slide(k, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  match k n:
    case 0n +n0:
      K.ff({Slide(0n, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
        Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, Hp.Mem.words(n0, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}, fuel)
    case 1n+(+q) 0n:
      slide.end(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, L.eq.le(top, i, sum))
    case 1n+(+q) 1n+(+p):
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, i)
      +v = Shift.word(x, to, w)
      +m2 = Nt.Wds.set(m, j, v)
      +same = M.words.high(p, m, j, v, 1n+i, ji)
      +hw = L.fst(Slides.word(x, to, top, w), Slides(p, x, to, top, m, 1n+i), h)
      +ht = L.snd(Slides.word(x, to, top, w), Slides(p, x, to, top, m, 1n+i), h)
      +lt = {(%sum : Sp.Le(1n+i, _); L.le.up(p, i)) : Sp.Le(1n+i, top)}
      Equal.trans(Nt.Res, Slide(1n+q, i, j, m, r, g, fs), Slide(q, 1n+i, 1n+j, m2, r, g, fs), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)},
        slide.step(q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, te, ji, dx, xt, tt, hw),
        (%same : {Slide(q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, _), m2, 1n+j), r, g)} : Nt.Res};
          slide.run(q, p, x, 1n+i, 1n+j, m2, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, K.le.succ(2n, j, two), te, ji, dx, xt, tt, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), top, K.add.succ(p, i), sum), fuel,
            slides.words(p, x, to, top, m, m2, 1n+i, same, ht))
          : {Slide(q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)} : Nt.Res}))
