# lane_slide.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_slide.bend as Me0
import ./plain_gc_slide.bend as Sl0
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ../../../../../Compiler/Runtime/proofs/gc_slide.bend as Sl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_move.bend as Mv
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./plain_gc_spec.bend as Sp0
import ./plain_lane_regs.bend as Lr0
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr

def slide.end(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, i)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  D0.fun.run(own9, Me0.Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==}, Inr{(O.lt.no(i, top, le), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def slide.plain(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), i), +fr9: Gv9.Free(own9, j, 1n)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Mem.get(m, i)), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +w = Nt.Mem.get(m, i)
  D0.fun.run(own9, Me0.Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, r, g), fs, Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, w), r, g, fs), found, {==},
    Inl{(O.lt.yes(i, top, lt), (w, (O0.load(own9, m, Hp.Eng.pages(g), end, i, 0n, e, li, low9), Inr{(no, Sl0.store.next(own9, q, i, j, w, w, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}, fr9))})))}, {==})

def slide.ptr(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd},
  h: D0.Does(own9, Me0.Ptr.code(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}, Nt.Wd.ptr{t, d, a, o}],
    Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res), +low9: Sp.Le(Gv9.Lo(own9), i)) -> {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == res : Nt.Res}:
  D0.fun.run(own9, Me0.Slide.fun(), q, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), fs, res, found, {==},
    Inl{(O.lt.yes(i, top, lt), (Nt.Wd.ptr{t, d, a, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{i}, 0n), Some{Nt.Mem.get(m, i)}, Some{Nt.Wd.ptr{t, d, a, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, i, 0n, e, li, low9),
      O.some(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w)), Inl{({==}, h)})))}, {==})

def slide.low(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +la: Sp.Le(a, end), +low: Sp.Le(1n+a, to), +low9: Sp.Le(Gv9.Lo(own9), i), +fr9: Gv9.Free(own9, j, 1n)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, True{}, O.adr.ptr(t, d, a, o, Hd.any(), Ft.below(a, end, c, la)), O.lt.yes(a, to, low)),
      Sl0.store.next(own9, q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}, fr9))}, low9)

def slide.past(+own9: Gv9.Low, +q: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +lj: Sp.Le(1n+j, end), +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +to2: Sp.Le(to, top), +la: {Nt.Nat.fits(a) == True{} : Bool}, +high: Sp.Le(top, a), +low9: Sp.Le(Gv9.Lo(own9), i), +fr9: Gv9.Free(own9, j, 1n)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, a, o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
  +v = {Nt.Wd.ptr{t, d, a, o} : Nt.Wd}
  slide.ptr(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, to, K.le.trans(to, top, a, to2, high))),
      Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, v, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, False{}, O.adr.ptr(t, d, a, o, Hd.any(), la), O.lt.no(a, top, high)),
        Sl0.store.next(own9, q, i, j, v, v, Rt.L(2n), m, r, g, fs, end, e, c, two, li, lj, {==}, fr9))})}, low9)

def slide.high(+own9: Gv9.Low, +q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +lt: Sp.Le(1n+i, top), +li: Sp.Le(1n+i, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +t: Nt.Cell, +d: Bool, +o: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, +at: Sp.Le(1n+a, top), +la: Sp.Le(1n+a, end), +xt: Sp.Le(x, to), +high: Sp.Le(to, a), +low9: Sp.Le(Gv9.Lo(own9), i), +fr9: Gv9.Free(own9, j, 1n)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Nat.sub(a, x), o}), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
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
  slide.ptr(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, v), r, g, fs), found, end, e, lt, li, t, d, o, a, w,
    Inr{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{to}, False{}, adr, O.lt.no(a, to, high)),
      Inl{(Sl.test.adr(Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Wd.adr{a}, Nt.Wd.adr{top}, True{}, adr, O.lt.yes(a, top, at)),
      Sl0.store.next(own9, q, i, j, w0, v, Nt.Exp.op{Nt.Op.move{}, Rt.L(2n), Nt.Exp.op{Nt.Op.minus{}, Rt.Op1(Nt.Op.adr{}, Rt.L(2n)), Rt.Span(Rt.L(1n), Rt.L(0n))}}, m, r, g, fs, end, e, c, two, li, K.le.trans(1n+j, 1n+i, end, ji, li),
        Mv.with.at(Nt.Op.move{}, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j})), w0, Nt.Wd.adr{b}, Some{v},
          Sl.both(Nt.Op.minus{}, Nt.Op.run(Nt.Op.adr{}, w0, Hd.any()), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), Nt.Wd.adr{a}, Nt.Wd.num{x}, Some{Nt.Wd.adr{b}}, adr,
            Sl.span.eq(i, j, x, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{i}, Nt.Wd.adr{j}), dx, O.span(i, j, ji, Ft.below(Nat.sub(i, j), end, c, K.le.trans(Nat.sub(i, j), i, end, Sl.sub.le(i, j, ji), ie)))),
            O.minus(a, x, xa, Ft.below(b, end, c, K.le.trans(b, a, end, ba, ai)))),
          O.move(t, d, a, o, b, Ft.eight(b, end, c, be))), fr9))})}, low9)

def slide.step(+own9: Gv9.Low, +q: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +lt: Sp.Le(1n+i, top), +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), h: Me0.Slides.word(x, to, top, Nt.Mem.get(m, i)), +fr9: Gv9.Free(own9, j, 1n)) ->
  {Sl0.Slide(own9, 1n+q, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, Nt.Mem.get(m, i))), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) : Nt.Res}:
  match h:
    case Inl{((no, _), fixed)}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Me0.Shift.word(x, to, top, Nt.Mem.get(m, i)), Nt.Mem.get(m, i), fixed) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, _), r, g, fs) : Nt.Res}
      slide.plain(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), no, K.le.trans(Gv9.Lo(own9), j, i, two, ji), fr9)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inl{+low})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), True{}, K.le.lt(a, to, low)) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      slide.low(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, K.le.trans(a, to, end, K.le.trans(a, 1n+a, to, K.le.succ(a, a, K.le.refl(a)), low), tt), low, K.le.trans(Gv9.Lo(own9), j, i, two, ji), fr9)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inl{(+high, +la)}})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, high)) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), True{}, K.le.lt(a, top, la)) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g, fs) : Nt.Res}
      slide.high(own9, q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, ji, dx, t, d, o, a, w, la, K.le.trans(1n+a, top, end, la, te), xt, high, K.le.trans(Gv9.Lo(own9), j, i, two, ji), fr9)
    case Inr{(+t, (+d, (+a, (+o, (+w, Inr{Inr{(+high, +la)}})))))}:
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +li = K.le.trans(1n+i, top, end, lt, te)
      %Equal.sym(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a, o}, w) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Me0.Shift.word(x, to, top, _)), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, to), False{}, O.not.lt(a, to, K.le.trans(to, top, a, to2, high))) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, a, Bool.pick(Nat, Nat.is_lt(a, top), Nat.sub(a, x), a)), o}), r, g, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_lt(a, top), False{}, O.not.lt(a, top, high)) : {Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs) == Sl0.Slide(own9, q, 1n+i, 1n+j, Nt.Wds.set(m, j, Nt.Wd.ptr{t, d, Bool.pick(Nat, _, Nat.sub(a, x), a), o}), r, g, fs) : Nt.Res}
      slide.past(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, li, K.le.trans(1n+j, 1n+i, end, ji, li), t, d, o, a, w, to2, la, high, K.le.trans(Gv9.Lo(own9), j, i, two, ji), fr9)

def slide.run(+own9: Gv9.Low, k: Nat, n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Me0.Slides(n, x, to, top, m, i), +fr9: Gv9.Free(own9, j, n)) ->
  {Sl0.Slide(own9, k, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}:
  match k n:
    case 0n +n0:
      K.ff({Sl0.Slide(own9, 0n, i, j, m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g, fs) ==
        Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n0, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)} : Nt.Res}, fuel)
    case 1n+(+q) 0n:
      slide.end(own9, q, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, L.eq.le(top, i, sum))
    case 1n+(+q) 1n+(+p):
      +r = {Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next} : Sp.Regs}
      +w = Nt.Mem.get(m, i)
      +v = Me0.Shift.word(x, to, top, w)
      +m2 = Nt.Wds.set(m, j, v)
      +same = M.words.high(p, m, j, v, 1n+i, ji)
      +hw = L.fst(Me0.Slides.word(x, to, top, w), Me0.Slides(p, x, to, top, m, 1n+i), h)
      +ht = L.snd(Me0.Slides.word(x, to, top, w), Me0.Slides(p, x, to, top, m, 1n+i), h)
      +lt = {(%sum : Sp.Le(1n+i, _); L.le.up(p, i)) : Sp.Le(1n+i, top)}
      Equal.trans(Nt.Res, Sl0.Slide(own9, 1n+q, i, j, m, r, g, fs), Sl0.Slide(own9, q, 1n+i, 1n+j, m2, r, g, fs), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)},
        slide.step(own9, q, x, i, j, m, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, two, lt, te, ji, dx, xt, tt, to2, hw, Gv9.cut(own9, j, 1n+p, 0n, 1n, K.le.of_zero(p), fr9)),
        (%same : {Sl0.Slide(own9, q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, _), m2, 1n+j), r, g)} : Nt.Res};
          slide.run(own9, q, p, x, 1n+i, 1n+j, m2, hp, lim, from, to, top, full, en, next, g, fs, found, end, e, c, K.le.succ(Gv9.Lo(own9), j, two), te, ji, dx, xt, tt, to2, Equal.trans(Nat, Nat.add(p, 1n+i), 1n+Nat.add(p, i), top, K.add.succ(p, i), sum), fuel,
            Me0.slides.words(p, x, to, top, m, m2, 1n+i, same, ht), Gv9.cut(own9, j, 1n+p, 1n, p, K.le.refl(1n+p), fr9))
          : {Sl0.Slide(own9, q, 1n+i, 1n+j, m2, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(p, m, 1n+i)), m2, 1n+j), r, g)} : Nt.Res}))

def slide.lane(+own9: Gv9.Low, +k: Nat, +n: Nat, +x: Nat, +i: Nat, +j: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +y: Rt.Layout, +ps: Lr.Places, +xs: List<&2, Nt.Wd>, +placed: Lr.Placed(xs, ps), +gs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(gs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Me0.Slide.fun()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +two: Sp.Le(Gv9.Lo(own9), j),
  +te: Sp.Le(top, end), +ji: Sp.Le(j, i), +dx: {Nat.sub(i, j) == x : Nat}, +xt: Sp.Le(x, to), +tt: Sp.Le(to, end), +to2: Sp.Le(to, top), +sum: {Nat.add(n, i) == top : Nat}, +fuel: Sp.Le(1n+n, k), +h: Me0.Slides(n, x, to, top, m, i), +fr9: Gv9.Free(own9, j, n)) ->
  {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{i}, Nt.Wd.adr{j}], Lr.State.wide(Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs), gs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g), xs)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +t = Hp.State.of(Nt.Mem.put(Me0.Shift.words(x, to, top, Hp.Mem.words(n, m, i)), m, j), Sp.Regs{hp, lim, from, Nt.Wd.adr{to}, top, full, en, next}, g)
  +ws = {[Nt.Wd.adr{i}, Nt.Wd.adr{j}] : List<&2, Nt.Wd>}
  +one = {[Me0.Slide.fun()] : List<&2, Nt.Fun>}
  Equal.trans(Nt.Res, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, Lr.State.wide(s, xs), gs), Lr.Res.wide(Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), xs), Nt.Res.ret{Nt.Wd.num{0n}, Lr.State.wide(t, xs)},
    Lr0.same(own9, 12n, k, ws, s, {==}, y, ps, xs, placed, [12n], one, gs, Me0.Slide.entries(y, ps, gs, found), {==}),
    Equal.cong(Nt.Res, Nt.Res, r => Lr.Res.wide(r, xs), Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, ws, s, one), Nt.Res.ret{Nt.Wd.num{0n}, t},
      slide.run(own9, k, n, x, i, j, m, hp, lim, from, to, top, full, en, next, g, one, {==}, end, e, c, two, te, ji, dx, xt, tt, to2, sum, fuel, h, fr9)))
