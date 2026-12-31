# collector of a lane: Rt.slide
# =============================
#
# Slide.code of ../lanes.bend. The memory of other lanes may lie past the old space, so a pointer that is not below top stays as it
# is, as one that is below to does.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_sim.bend as Sm
import ./gc_words.bend as W
import ./gc_list.bend as Li
import ./gc_move.bend as Mv
import ./gc_slide.bend as Sl
import ./gc_down.bend as Dw
import ./gc_done.bend as Dn
import ./gc_low.bend as Lw
import ./lane_regs.bend as Lr

# What it does
# ------------

# the word w, when the words from the address to on and below top go down by x
def Shift.word(+x: Nat, +to: Nat, +top: Nat, w: Nt.Wd) -> Nt.Wd:
  match w:
    case Nt.Wd.ptr{t, d, +a, o}:
      Nt.Wd.ptr{t, d, Bool.pick(Nat, Nat.is_lt(a, to), a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}
    case w0:
      w0

def Shift.words(+x: Nat, +to: Nat, +top: Nat, ws: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{w, rest}:
      Con{Shift.word(x, to, top, w), Shift.words(x, to, top, rest)}

# where a pointer may point to: below to, between to and top, or past top
def Side(+a: Nat, +to: Nat, +top: Nat) -> Data:
  Sp.Alt(Sp.Le(1n+a, to), Sp.Alt(Sp.And(Sp.Le(to, a), Sp.Le(1n+a, top)), Sp.And(Sp.Le(top, a), {Nt.Nat.fits(a) == True{} : Bool})))

def Slides.word(+x: Nat, +to: Nat, +top: Nat, +w: Nt.Wd) -> Data:
  Sp.Alt(Sp.And(Hd.Plain(to, top, w), {Shift.word(x, to, top, w) == w : Nt.Wd}),
    Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, a => Hp.Ex(Bool, o => Sp.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Side(a, to, top)))))))

def Slides(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Sp.And(Slides.word(x, to, top, Nt.Mem.get(m, a)), Slides(p, x, to, top, m, 1n+a))

# the function of a lane
def Slide.fun() -> Nt.Fun:
  Nt.Fun{Nt.Fn.rt{Rt.Rt.slide()}, 2n, Rl.Slide.code()}

# One word
# --------

# the end
def slide.end(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, i)) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  D.fun.run(Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==}, Inr{(O.lt.no(i, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

# a word that is no pointer
def slide.plain(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Mem.get(m, i)), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +w = Nt.Mem.get(m, i)
  D.fun.run(Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs, Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, w), r, g, fs), found, {==},
    Inl{(O.lt.yes(i, top, lt), (w, (O.load(m, Hp.Eng.pages(g), end, i, 0n, e, li), Inr{(no, Sl.store.next(q, i, j, w, w, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}))})))})

# the code for a pointer
def Ptr.code() -> Nt.Ins:
  +a = Rt.Op1(Nt.Op.adr{}, Rt.L(2n))
  +same = {Nt.Ins.store{Rt.L(1n), 0n, Rt.L(2n), Sl.Next.code()} : Nt.Ins}
  Rt.Lt(a, Rt.Reg(Nt.Reg.to()), same, Rt.Lt(a, Rt.Reg(Nt.Reg.top()),
    Nt.Ins.store{Rt.L(1n), 0n, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, a, Rt.Span(Rt.L(1n), Rt.L(0n))}}, Sl.Next.code()}, same))

# a pointer: v is what its code stores
def slide.ptr(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd},
  h: D.Does(Ptr.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, Nt.Wd.ptr{t, d, a, o}],
    Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res)) -> {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == res : Nt.Res}:
  D.fun.run(Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res, found, {==},
    Inl{(O.lt.yes(i, top, lt), (Nt.Wd.ptr{t, d, a, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{i}, 0n), Some{Nt.Mem.get(m, i)}, Some{Nt.Wd.ptr{t, d, a, o}}, O.load(m, Hp.Eng.pages(g), end, i, 0n, e, li),
      O.some(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w)), Inl{({==}, h)})))})

# one that points below to
def slide.low(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +la: Sp.Le(a, end), +low: Sp.Le(1n+a, to)) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, True{}, O.adr.ptr(t, d, a, o, Hd.any(), Ft.below(a, end, c, la)), O.lt.yes(a, to, low)),
      Sl.store.next(q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}))})

# one that points past top
def slide.past(+q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +to2: Sp.Le(to, top), +la: {Nt.Nat.fits(a) == True{} : Bool}, +high: Sp.Le(top, a)) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, to, K.le.trans(to, top, a, to2, high))),
      Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, top, high)),
        Sl.store.next(q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}))})})

# one that points to a word that moves
def slide.high(+q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +at: Sp.Le(1n+a, top), +la: Sp.Le(1n+a, end), +xt: Sp.Le(x, to), +high: Sp.Le(to, a)) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +w0 = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  +b = Nat.sub(a, x)
  +v = {Nt.Wd.ptr{t, d, b, o} : Nt.Wd}
  +xa = K.le.trans(x, to, a, xt, high)
  +ba = Sl.sub.le(a, x, xa)
  +be = K.le.trans(1n+b, 1n+a, end, ba, la)
  +ai = K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), la)
  +ie = K.le.trans(i, 1n+i, end, K.le.succ(i, i, K.le.refl(i)), li)
  +adr = O.adr.ptr(t, d, a, o, Hd.any(), Ft.below(a, end, c, ai))
  slide.ptr(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, adr, O.lt.no(a, to, high)),
      Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, True{}, adr, O.lt.yes(a, top, at)),
      Sl.store.next(q, i, j, w0, v, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Span(Rt.L(1n), Rt.L(0n))}}, m, r, g, fs, end, e, c, two, li, K.le.trans(1n+j, 1n+i, end, ji, li),
        Mv.with.at(Nt.Op.move{}, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j})), w0, Nt.Wd.adr{b}, Some{v},
          Sl.both(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), Nt.Wd.adr{a}, Nt.Wd.num{x}, Some{Nt.Wd.adr{b}}, adr,
            Sl.span.eq(i, j, x, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), dx, O.span(i, j, ji, Ft.below(Nat.sub(i, j), end, c, K.le.trans(Nat.sub(i, j), i, end, Sl.sub.le(i, j, ji), ie)))),
            O.minus(a, x, xa, Ft.below(b, end, c, K.le.trans(b, a, end, ba, ai)))),
          O.move(t, d, a, o, b, Ft.eight(b, end, c, be)))))})})

# All words
# ---------

def slide.step(+q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +lt: Sp.Le(1n+i, top), +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), h: Slides.word(x, to, top, Nt.Mem.get(m, i))) ->
  {Sl.Slide(1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, top, Nt.Mem.get(m, i))), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  match h:
    case Inl{((no, _), fixed)}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Shift.word(x, to, top, Nt.Mem.get(m, i)), Nt.Mem.get(m, i), fixed) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, _), r, g, fs) : Nt.Res}
      slide.plain(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), no)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inl{+low})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), True{}, K.le.lt(a, to, low)) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      slide.low(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, K.le.trans(a, to, end, K.le.trans(a, 1n+a, to, K.le.succ(a, a, K.le.refl(a)), low), tt), low)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inl{(+high, +la)}})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, high)) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), True{}, K.le.lt(a, top, la)) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g, fs) : Nt.Res}
      slide.high(q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, ji, dx, t, d, o, a, w, la, K.le.trans(1n+a, top, end, la, te), xt, high)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inr{(+high, +la)}})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, K.le.trans(to, top, a, to2, high))) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), False{}, O.not.lt(a, top, high)) : {Sl.Slide(1n+q, i, j, m, r, g, fs) == Sl.Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g, fs) : Nt.Res}
      slide.past(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, to2, la, high)

def slides.words(n: Nat, +x: Nat, +to: Nat, +top: Nat, +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +a: Nat, +same: {Hp.Mem.words(n, m2, a) == Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}, h: Slides(n, x, to, top, m, a)) -> Slides(n, x, to, top, m2, a):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{w, t}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, a), Nt.Mem.get(m, a), W.same.first(p, m, a, m2, a, same)) : Slides.word(x, to, top, _); w : Slides.word(x, to, top, Nt.Mem.get(m2, a))),
        slides.words(p, x, to, top, m, m2, 1n+a, W.same.rest(p, m, a, m2, a, same), t))

def slide.run(k: Nat, n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Slides(n, x, to, top, m, i)) ->
  {Sl.Slide(k, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  match k n:
    case 0n +n0:
      K.ff({Sl.Slide(0n, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
        Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(n0, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}, fuel)
    case 1n+(+q) 0n:
      slide.end(q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, L.eq.le(top, i, sum))
    case 1n+(+q) 1n+(+p):
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, i)
      +v = Shift.word(x, to, top, w)
      +m2 = Nt.Wds.set(m, j, v)
      +same = M.words.high(p, m, j, v, 1n+i, ji)
      +hw = L.fst(Slides.word(x, to, top, w), Slides(p, x, to, top, m, 1n+i), h)
      +ht = L.snd(Slides.word(x, to, top, w), Slides(p, x, to, top, m, 1n+i), h)
      +lt = {(%sum : Sp.Le(1n+i, _); L.le.up(p, i)) : Sp.Le(1n+i, top)}
      Equal.trans(Nt.Res, Sl.Slide(1n+q, i, j, m, r, g, fs), Sl.Slide(q, 1n+i, 1n+j, m2, r, g, fs), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)},
        slide.step(q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, te, ji, dx, xt, tt, to2, hw),
        (%same : {Sl.Slide(q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, _), m2, 1n+j), r, g)} : Nt.Res};
          slide.run(q, p, x, 1n+i, 1n+j, m2, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, K.le.succ(2n, j, two), te, ji, dx, xt, tt, to2, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), top, K.add.succ(p, i), sum), fuel,
            slides.words(p, x, to, top, m, m2, 1n+i, same, ht))
          : {Sl.Slide(q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)} : Nt.Res}))

# The run of a lane
# -----------------
#
# The code names no register of a lane, so xs stay

def Slide.entries(+y: Rt.Layout, +q: Lr.Places, +gs: List<&2, Nt.Fun>, found: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}) -> Lr.Entries([12n], y, q, [12n], [Slide.fun()], gs):
  ((2n, (Rl.Slide.code(), (found, ({==}, {==})))), Unit{})

# n words from i on go to j, by x words down. A state of a lane is one of Hp.State.of with the registers xs behind its own
def slide.lane(+k: Nat, +n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +y: Rt.Layout, +ps: Lr.Places, +xs: List<&2, Nt.Wd>, +placed: Lr.Placed(xs, ps), +gs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Slides(n, x, to, top, m, i)) ->
  {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Lr.State.wide(Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs), gs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +t = Hp.State.of(Nt.Mem.put(Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +ws = {[Nt.Wd.adr{i}, Nt.Wd.adr{j}] : List<&2, Nt.Wd>}
  +one = {[Slide.fun()] : List<&2, Nt.Fun>}
  Equal.trans(Nt.Res, Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, ws, Lr.State.wide(s, xs), gs), Lr.Res.wide(Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), xs), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(t, xs)},
    Lr.same(12n, k, ws, s, {==}, y, ps, xs, placed, [12n], one, gs, Slide.entries(y, ps, gs, found), {==}),
    Equal.cong(Nt.Res, Nt.Res, r => Lr.Res.wide(r, xs), Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), Nt.Res.ret{Nt.Wd.num{0n}, t},
      slide.run(k, n, x, i, j, m, hp, lim, from, to, top, full, en, next, g, one, {==}, end, e, c, two, te, ji, dx, xt, tt, to2, sum, fuel, h)))
