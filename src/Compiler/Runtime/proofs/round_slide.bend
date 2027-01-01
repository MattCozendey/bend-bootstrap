# collector: a round of Rt.slide
# ==============================
#
# ./lane_slide.bend for one round under a rule (./round_kit.bend): it stores the word at i where j is, and goes on with the next ones

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Native/proofs/checked_hop.bend as Hoc
import ../../Native/proofs/hop.bend as Ho
import ../impl.bend as Rt
import ../lanes.bend as Rl
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_move.bend as Mv
import ./gc_slide.bend as Sl
import ./lane_slide.bend as Me0
import ../../Native/proofs/limits.bend as Nl
import ./round_kit.bend as Rk
import ./round_does.bend as D0

def Run(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Hoc.run(rl, 1n+q, Rl.Slide.code(), [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Rk.State.of(m, r, g), fs)

# the round goes on at i and j
def Slide(+k: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng) -> Nt.Res:
  Ho.tail(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Rk.State.of(m, r, g))

# the word v goes to j; then the next word
def store.next(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +w: Nt.Wd, +v: Nt.Wd, +x: Nt.Exp, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, val: {Ck.State.exp(rl, Rk.State.of(m, r, g), x, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w]) == Some{v} : Maybe<&2, Nt.Wd>}) ->
  D0.Does(True{}, rl, Nt.Ins.store{Rt.L(1n), 0n, x, Sl.Next.code()}, q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, w], Rk.State.of(m, r, g), fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g)):
  (j, (v, (Rk.State.of(Nt.Wds.set(m, j, v), r, g), ({==}, (val, (Rk.store(rl, m, r, g, end, j, v, e, lj, two, fj), ([Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}],
    (Mv.two(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{j}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}, O.plus(i, 1n, Ft.below(1n+i, end, c, li)), O.plus(j, 1n, Ft.below(1n+j, end, c, lj))), D0.jump.to(q, Me0.Slide.fun(), [Nt.Wd.adr{1n+i}, Nt.Wd.adr{1n+j}], Rk.State.of(Nt.Wds.set(m, j, v), r, g), fs, found, {==})))))))))

# the end
def slide.end(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, i)) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Ho.done(Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g)) : Nt.Res}:
  +s = Rk.State.of(m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g)
  D0.does.hop(rl, Rl.Slide.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Ho.done(Nt.Wd.num{0n}, s), Inr{(O.lt.no(i, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

# a word that is no pointer
def slide.plain(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Mem.get(m, i)), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
  +w = Nt.Mem.get(m, i)
  D0.does.hop(rl, Rl.Slide.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Rk.State.of(m, r, g), fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, w), r, g), 
    Inl{(O.lt.yes(i, top, lt), (w, (Rk.load(rl, m, Hp.Eng.pages(g), end, i, 0n, e, li, ti, fi), Inr{(no, store.next(rl, q, i, j, w, w, Rt.L(2n), m, r, g, fs, end, e, c, two, fj, li, lj, found, {==}))})))})

# a pointer: v is what its code stores
def slide.ptr(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd},
  h: D0.Does(True{}, rl, Me0.Ptr.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, Nt.Wd.ptr{t, d, a, o}],
    Rk.State.of(m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g), fs, res)) -> {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == res : Nt.Res}:
  D0.does.hop(rl, Rl.Slide.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Rk.State.of(m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g), fs, res, 
    Inl{(O.lt.yes(i, top, lt), (Nt.Wd.ptr{t, d, a, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{i}, 0n), Some{Nt.Mem.get(m, i)}, Some{Nt.Wd.ptr{t, d, a, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, i, 0n, e, li, ti, fi),
      O.some(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w)), Inl{({==}, h)})))})

# one that points below to
def slide.low(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +la: Sp.Le(a, end), +low: Sp.Le(1n+a, to)) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g), found, end, e, ti, fi, lt, li, t, d, o, a, w,
    Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, True{}, O.adr.ptr(t, d, a, o, Hd.any(), Ft.below(a, end, c, la)), O.lt.yes(a, to, low)),
      store.next(rl, q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, fj, li, lj, found, {==}))})

# one that points past top
def slide.past(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +to2: Sp.Le(to, top), +la: {Nt.Nat.fits(a) == True{} : Bool}, +high: Sp.Le(top, a)) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g), found, end, e, ti, fi, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, to, K.le.trans(to, top, a, to2, high))),
      Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, top, high)),
        store.next(rl, q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, fj, li, lj, found, {==}))})})

# one that points to a word that moves
def slide.high(+rl: Ck.Rule, +q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +at: Sp.Le(1n+a, top), +la: Sp.Le(1n+a, end), +xt: Sp.Le(x, to), +high: Sp.Le(to, a)) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
  +w0 = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  +b = Nat.sub(a, x)
  +v = {Nt.Wd.ptr{t, d, b, o} : Nt.Wd}
  +xa = K.le.trans(x, to, a, xt, high)
  +ba = Sl.sub.le(a, x, xa)
  +be = K.le.trans(1n+b, 1n+a, end, ba, la)
  +ai = K.le.trans(a, 1n+a, end, K.le.succ(a, a, K.le.refl(a)), la)
  +ie = K.le.trans(i, 1n+i, end, K.le.succ(i, i, K.le.refl(i)), li)
  +adr = O.adr.ptr(t, d, a, o, Hd.any(), Ft.below(a, end, c, ai))
  slide.ptr(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g), found, end, e, ti, fi, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, adr, O.lt.no(a, to, high)),
      Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, True{}, adr, O.lt.yes(a, top, at)),
      store.next(rl, q, i, j, w0, v, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Span(Rt.L(1n), Rt.L(0n))}}, m, r, g, fs, end, e, c, two, fj, li, K.le.trans(1n+j, 1n+i, end, ji, li), found,
        Mv.with.at(Nt.Op.move{}, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j})), w0, Nt.Wd.adr{b}, Some{v},
          Sl.both(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), Nt.Wd.adr{a}, Nt.Wd.num{x}, Some{Nt.Wd.adr{b}}, adr,
            Sl.span.eq(i, j, x, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), dx, O.span(i, j, ji, Ft.below(Nat.sub(i, j), end, c, K.le.trans(Nat.sub(i, j), i, end, Sl.sub.le(i, j, ji), ie)))),
            O.minus(a, x, xa, Ft.below(b, end, c, K.le.trans(b, a, end, ba, ai)))),
          O.move(t, d, a, o, b, Ft.eight(b, end, c, be)))))})})

# All words
# ---------

def slide.step(+rl: Ck.Rule, +q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(2n, j), +fj: Rk.Free(rl, j, 1n),
  +ti: Sp.Le(2n, i), +fi: Rk.Free(rl, i, 1n), +lt: Sp.Le(1n+i, top), +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), h: Me0.Slides.word(x, to, top, Nt.Mem.get(m, i))) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) ==
    Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, Nt.Mem.get(m, i))), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  match h:
    case Inl{((no, _), fixed)}:
      +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Me0.Shift.word(x, to, top, Nt.Mem.get(m, i)), Nt.Mem.get(m, i), fixed) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, _), r, g) : Nt.Res}
      slide.plain(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, found, end, e, c, two, fj, ti, fi, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), no)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inl{+low})))))}:
      +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), True{}, K.le.lt(a, to, low)) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g) : Nt.Res}
      slide.low(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, found, end, e, c, two, fj, ti, fi, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, K.le.trans(a, to, end, K.le.trans(a, 1n+a, to, K.le.succ(a, a, K.le.refl(a)), low), tt), low)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inl{(+high, +la)}})))))}:
      +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, high)) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), True{}, K.le.lt(a, top, la)) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g) : Nt.Res}
      slide.high(rl, q, x, i, j, m, hp, lim, from, to, top, us, g, fs, found, end, e, c, two, fj, ti, fi, lt, li, ji, dx, t, d, o, a, w, la, K.le.trans(1n+a, top, end, la, te), xt, high)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inr{(+high, +la)}})))))}:
      +r = {Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us} : Rk.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, K.le.trans(to, top, a, to2, high))) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), False{}, O.not.lt(a, top, high)) : {Run(rl, q, i, j, m, r, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g) : Nt.Res}
      slide.past(rl, q, i, j, m, hp, lim, from, to, top, us, g, fs, found, end, e, c, two, fj, ti, fi, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, to2, la, high)

# LEMMA: a word that the machine holds is one that the round moves
def side.if(b: Bool, d: Bool, +a: Nat, +to: Nat, +top: Nat, +e1: {Nat.is_lt(a, to) == b : Bool}, +e2: {Nat.is_lt(a, top) == d : Bool}, +f: {Nt.Nat.fits(a) == True{} : Bool}) -> Me0.Side(a, to, top):
  match b d:
    case True{} _:
      Inl{K.lt.le(a, to, e1)}
    case False{} True{}:
      Inr{Inl{(K.lt.not(a, to, e1), K.lt.le(a, top, e2))}}
    case False{} False{}:
      Inr{Inr{(K.lt.not(a, top, e2), f)}}

def up(a: Nat) -> Sp.Le(a, Nat.double(a)):
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.succ(p, Nat.double(p), up(p))

def fits.of(+a: Nat, +h: {Nt.Nat.fits8(a) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  Nl.fits.le(a, Nat.double(Nat.double(Nat.double(a))), K.le.trans(a, Nat.double(a), Nat.double(Nat.double(Nat.double(a))), up(a), K.le.trans(Nat.double(a), Nat.double(Nat.double(a)), Nat.double(Nat.double(Nat.double(a))), up(Nat.double(a)), up(Nat.double(Nat.double(a))))), h)

def fit.if(b: Bool, -w: Nt.Wd, h: {Nt.Op.fit(b, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h)

def word.of(w: Nt.Wd, +x: Nat, +to: Nat, +top: Nat, b: Bool, +ask: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, +fit: {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}) -> Me0.Slides.word(x, to, top, w):
  match w:
    case Nt.Wd.ptr{+t, +d, +a, +o}:
      Inr{(t, (d, (a, (o, ({==}, side.if(Nat.is_lt(a, to), Nat.is_lt(a, top), a, to, top, {==}, {==}, fits.of(a, fit.if(Nt.Nat.fits8(a), Nt.Wd.ptr{t, d, a, o}, fit))))))))}
    case Nt.Wd.ctor{+k}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.odd{+k}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.lab{+k}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.rfl{}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.opq{}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.nil{}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.nat{+n}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.word{+n, +v}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.u32{+v}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.fun{+f}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.exp{+f}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.none{}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.none{}), b, ask)
    case Nt.Wd.hdr{+n, +f}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.fwd{+a}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.adr{+a}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.adr{a}), b, ask)
    case Nt.Wd.num{+n}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.num{n}), b, ask)
    case Nt.Wd.arr{+a, +s, +k, +u}:
      Inl{(({==}, Unit{}), {==})}
    case Nt.Wd.flat{+ws, +p}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.flat{ws, p}), b, ask)
    case Nt.Wd.slot{+a, +n}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.slot{a, n}), b, ask)
    case Nt.Wd.raw{+bs}:
      K.none.some(Bool, Me0.Slides.word(x, to, top, Nt.Wd.raw{bs}), b, ask)

# LEMMA: a round of Rt.slide, when there is a word to move
def round(+rl: Ck.Rule, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>},
  +e: Sp.Le(top, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), top), +two: Sp.Le(2n, j), +sp: Rk.Span(rl, j, top), +lt: Sp.Le(1n+i, top), +ji: Sp.Le(j, i), +xt: Sp.Le(Nat.sub(i, j), to), +to2: Sp.Le(to, top), +b: Bool,
  +ask: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}, +fit: {Nt.Wd.fit(Nt.Mem.get(m, i)) == Some{Nt.Mem.get(m, i)} : Maybe<&2, Nt.Wd>}) ->
  {Run(rl, q, i, j, m, Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g, fs) == Slide(q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(Nat.sub(i, j), to, top, Nt.Mem.get(m, i))), Rk.Regs{hp, lim, from, Nt.Wd.adr{to}, top, us}, g) : Nt.Res}:
  slide.step(rl, q, Nat.sub(i, j), i, j, m, hp, lim, from, to, top, us, g, fs, found, top, e, c, two, Rk.span.at(rl, j, top, j, 1n, sp, K.le.refl(j), K.le.trans(1n+j, 1n+i, top, ji, lt)), K.le.trans(2n, j, i, two, ji), Rk.span.at(rl, j, top, i, 1n, sp, ji, lt), lt, K.le.refl(top), ji, {==}, xt, to2, to2, word.of(Nt.Mem.get(m, i), Nat.sub(i, j), to, top, b, ask, fit))
