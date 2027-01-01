# gc_pass.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_pass.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./plain_gc_ops.bend as O0
import ../../../../../Compiler/Runtime/proofs/gc_held.bend as Hd
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Shared/proofs/kit.bend as K

def Scan(+own9: Gv9.Low, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs)

def Run(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match u:
    case Me0.At.first{+a}:
      Scan(own9, 1n+q, a, m, r, g, fs)
    case Me0.At.second{+a, +w}:
      Gv9.Ins.run(own9, 1n+q, Me0.Other(), [Nt.Wd.adr{a}, w], Hp.State.of(m, r, g), fs)

def body.run(+own9: Gv9.Low, d: Nt.Fun, +q: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, find: {Nt.Fun.find(fs, D.Fun.name(d)) == Some{d} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(D.Fun.takes(d), List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {Sp0.Fn.run(own9, 1n+q, D.Fun.name(d), ws, s, fs) == Gv9.Ins.run(own9, 1n+q, D.Fun.body(d), ws, s, fs) : Nt.Res}:
  match d:
    case Nt.Fun{+f, +n, +c}:
      %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, find) : {Nt.Res.code(Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)), c => Gv9.Ins.run(own9, 1n+q, c, ws, s, fs)) == Gv9.Ins.run(own9, 1n+q, c, ws, s, fs) : Nt.Res}
      %Equal.sym(Bool, Nat.is_eq(n, List.length(&2, Nt.Wd, ws)), True{}, len) : {Nt.Res.code(Nt.Fun.code.if(_, c), c => Gv9.Ins.run(own9, 1n+q, c, ws, s, fs)) == Gv9.Ins.run(own9, 1n+q, c, ws, s, fs) : Nt.Res}
      {==}

def skip.run(+own9: Gv9.Low, +q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +e: Nt.Exp, +o2: Nt.Test, +x2: Nt.Exp, +y2: Nt.Exp, +h2: Nt.Ins, +c2: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e1: {Gv9.State.test(own9, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, e2: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, e3: {Gv9.State.test(own9, s, o2, x2, y2, Nt.Wds.snoc(ls, w)) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Gv9.Ins.run(own9, 1n+q, Nt.Ins.if{o, x, y, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, m}, ls, s, fs) == Gv9.Ins.run(own9, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  +r = Gv9.Ins.run(own9, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs)
  D.if.to(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 1n+q, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, ls, s, fs), u => Gv9.Ins.run(own9, 1n+q, m, ls, s, fs), r, e1,
    D.word.to(Gv9.State.exp(own9, s, e, ls), w, v => Gv9.Ins.run(own9, 1n+q, Nt.Ins.if{o2, x2, y2, h2, c2}, Nt.Wds.snoc(ls, v), s, fs), r, e2,
      D.if.to(Gv9.State.test(own9, s, o2, x2, y2, Nt.Wds.snoc(ls, w)), False{}, u => Gv9.Ins.run(own9, 1n+q, h2, Nt.Wds.snoc(ls, w), s, fs), u => Gv9.Ins.run(own9, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs), r, e3, {==})))

def end.first(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, a)) -> {Run(own9, Me0.At.first{a}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  D0.fun.run(own9, Rt.Fun.scan(), q, [Nt.Wd.adr{a}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==},
    Inr{(O.lt.no(a, top, le), (Nt.Wd.num{0n}, ({==}, {==})))}, {==})

def end.second(+own9: Gv9.Low, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(1n+a, end), le: Sp.Le(top, 1n+a)) -> {Run(own9, Me0.At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  D0.does.ok(own9, Me0.Other(), q, [Nt.Wd.adr{a}, w], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s},
    Inr{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, False{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.no(1n+a, top, le)), (Nt.Wd.num{0n}, ({==}, {==})))})

def pass.end(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(Me0.At.at(u), end), +le: Sp.Le(top, Me0.At.at(u))) ->
  {Run(own9, u, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      end.first(own9, q, a, m, hp, lim, from, to, top, full, en, next, g, fs, found, le)
    case Me0.At.second{+a, +w}:
      end.second(own9, q, a, w, m, hp, lim, from, to, top, full, en, next, g, fs, end, c, il, le)

def plain.first(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), a)) -> {Run(own9, Me0.At.first{a}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Run(own9, Me0.At.second{a, Nt.Mem.get(m, a)}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) : Nt.Res}:
  +w = Nt.Mem.get(m, a)
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  +ptr = Rt.Scan.move(0n, Me0.Next(0n), Me0.More(0n))
  Equal.trans(Nt.Res, Scan(own9, 1n+q, a, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs), Gv9.Ins.run(own9, 1n+q, D.Fun.body(Rt.Fun.scan()), [Nt.Wd.adr{a}], s, fs), Run(own9, Me0.At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs),
    body.run(own9, Rt.Fun.scan(), q, [Nt.Wd.adr{a}], s, fs, found, {==}),
    skip.run(own9, q, Nt.Test.lt{}, Rt.L(0n), Rt.Reg(Nt.Reg.top()), Nt.Exp.load{Rt.L(0n), 0n}, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), ptr, Me0.Other(), Rt.Ret(Nt.Wd.num{0n}), [Nt.Wd.adr{a}], s, fs, w,
      O.lt.yes(a, top, lt), O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9), no))

def plain.second(+own9: Gv9.Low, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, 1n+a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), 1n+a)) -> {Run(own9, Me0.At.second{a, w}, q, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Scan(own9, q, 2n+a, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
  D0.does.ok(own9, Me0.Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, r, g), fs, Scan(own9, q, 2n+a, m, r, g, fs),
    Inl{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Mem.get(m, 1n+a), (O0.load(own9, m, Hp.Eng.pages(g), end, a, 1n, e, le, low9), Inr{(no, ([Nt.Wd.adr{2n+a}], (Me0.one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), {==})))})))})

def Longer(+own9: Gv9.Low, +nx: Nt.Ins, +more: Nt.Ins, +top: Nat, +top2: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{True{}} : Maybe<&2, Bool>}, D0.Does(own9, more, q, ls, s, fs, res)),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{False{}} : Maybe<&2, Bool>}, D0.Does(own9, nx, q, ls, s, fs, res)))

def out.first(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D0.Does(own9, nx, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res)) -> D0.Does(own9, Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

def move.first(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +le: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(own9, nx, more, top, top2, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), fs, res), +fr9: Gv9.Free(own9, a, 1n)) -> D0.Does(own9, Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, o} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, o}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (a, (x, (Hp.State.of(Nt.Wds.set(m2, a, x), r2, g), ({==}, ({==}, (O0.store(own9, m2, r2, g, end, a, x, e, le, two, fr9), h))))))))))))))})}))

def out.second(+own9: Gv9.Low, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D0.Does(own9, nx, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res)) -> D0.Does(own9, Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

def move.second(+own9: Gv9.Low, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +le: Sp.Le(1n+1n+a, end), +two: Sp.Le(Gv9.Lo(own9), 1n+a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(own9, nx, more, top, top2, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Hp.State.of(Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), fs, res), +fr9: Gv9.Free(own9, 1n+a, 1n)) -> D0.Does(own9, Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, o} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, o}], (x, (Hp.State.of(m2, r2, g), ({==}, (call, (1n+a, (x, (Hp.State.of(Nt.Wds.set(m2, 1n+a, x), r2, g), ({==}, ({==}, (O0.store(own9, m2, r2, g, end, 1n+a, x, e, le, two, fr9), h))))))))))))))})}))

def next.does(+own9: Gv9.Low, +i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end)) ->
  D0.Does(own9, Me0.Next(i), q, Con{Nt.Wd.adr{a}, ls}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Scan(own9, q, 1n+Nat.add(i, a), m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs)):
  ([Nt.Wd.adr{1n+Nat.add(i, a)}], (Me0.one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n+i}), Nt.Wd.adr{1n+Nat.add(i, a)}, O.plus(a, 1n+i, Ft.below(1n+Nat.add(i, a), end, c, le))), {==}))

def Follow(+own9: Gv9.Low, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.follow()}, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs)

def more.does(+own9: Gv9.Low, +i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +z: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end), +lz: Sp.Le(z, end), +m2: List<&2, Nt.Wd>, +top2: Nat,
  +follow: {Follow(own9, q, z, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) -> D0.Does(own9, Me0.More(i), q, Con{Nt.Wd.adr{a}, ls}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, full, en, next}, g), fs, Scan(own9, q, 1n+Nat.add(i, a), m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs)):
  ([Nt.Wd.adr{z}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g), (Me0.one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+z}, Nt.Wd.num{1n}), Nt.Wd.adr{z}, Me0.last(z, Ft.below(z, end, c, lz))),
    (follow, next.does(own9, i, q, a, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), m2, hp, lim, lo, hi, top2, full, en, next, g, fs, end, c, le))))))

def Point(+own9: Gv9.Low, u: Me0.At, +q: Nat, +x: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match u:
    case Me0.At.first{+a}:
      D0.Does(own9, Rt.Scan.move(0n, Me0.Next(0n), Me0.More(0n)), q, [Nt.Wd.adr{a}, x], s, fs, r)
    case Me0.At.second{+a, +w}:
      D0.Does(own9, Rt.Scan.move(1n, Me0.Next(1n), Me0.More(1n)), q, [Nt.Wd.adr{a}, w, x], s, fs, r)

def ptr.any(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +res: Nt.Res,
  h: Point(own9, u, q, Nt.Wd.ptr{t, d, b, o}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res), +low9: Sp.Le(Gv9.Lo(own9), Me0.At.at(u))) -> {Run(own9, u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == res : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      D0.fun.run(own9, Rt.Fun.scan(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res, found, {==},
        Inl{(O.lt.yes(a, top, lt), (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9),
          O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, h)})))}, {==})
    case Me0.At.second{+a, +w}:
      +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
      D0.does.ok(own9, Me0.Other(), q, [Nt.Wd.adr{a}, w], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, res,
        Inl{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 1n), Some{Nt.Mem.get(m, 1n+a)}, Some{Nt.Wd.ptr{t, d, b, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, a, 1n, e, le, low9),
          O.some(Nt.Wd, Nt.Mem.get(m, 1n+a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, h)})))})

def pass.out(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +low9: Sp.Le(Gv9.Lo(own9), Me0.At.at(u))) ->
  {Run(own9, u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(own9, q, 1n+Me0.At.at(u), m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(own9, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), out.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, c, t, d, o, b, ord, lb, Me0.Next(0n), Me0.More(0n), Scan(own9, q, 1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), still, next.does(own9, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, full, en, next, g, fs, end, c, le)), low9)
    case Me0.At.second{+a, +w}:
      ptr.any(own9, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), out.second(own9, q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, c, t, d, o, b, ord, lb, Me0.Next(1n), Me0.More(1n), Scan(own9, q, 1n+1n+a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), still, next.does(own9, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, full, en, next, g, fs, end, c, le)), low9)

def pass.old(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +two: Sp.Le(Gv9.Lo(own9), Me0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +same: Sp.Le(top2, top), +fr9: Gv9.Free(own9, Me0.At.at(u), 1n)) ->
  {Run(own9, u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(own9, q, 1n+Me0.At.at(u), Nt.Wds.set(m2, Me0.At.at(u), Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(own9, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), move.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Me0.Next(0n), Me0.More(0n), Scan(own9, q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), Inr{(O.lt.no(top, top2, same), next.does(own9, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, top2, full, en, next, g, fs, end, c, le))}, fr9), two)
    case Me0.At.second{+a, +w}:
      ptr.any(own9, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), move.second(own9, q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Me0.Next(1n), Me0.More(1n), Scan(own9, q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs), Inr{(O.lt.no(top, top2, same), next.does(own9, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, top2, full, en, next, g, fs, end, c, le))}, fr9), two)

def pass.new(+own9: Gv9.Low, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +two: Sp.Le(Gv9.Lo(own9), Me0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end), +m4: List<&2, Nt.Wd>, +top4: Nat,
  +follow: {Follow(own9, q, y, Nt.Wds.set(m2, Me0.At.at(u), Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g)} : Nt.Res}, +fr9: Gv9.Free(own9, Me0.At.at(u), 1n)) -> {Run(own9, u, q, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(own9, q, 1n+Me0.At.at(u), m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(own9, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), move.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Me0.Next(0n), Me0.More(0n), Scan(own9, q, 1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), more.does(own9, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, full, en, next, g, fs, end, c, le, ly, m4, top4, follow))}, fr9), two)
    case Me0.At.second{+a, +w}:
      ptr.any(own9, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, full, en, next, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(own9, q, 1n+1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), move.second(own9, q, a, w, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Me0.Next(1n), Me0.More(1n), Scan(own9, q, 1n+1n+a, m4, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), more.does(own9, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], y, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, full, en, next, g, fs, end, c, le, ly, m4, top4, follow))}, fr9), two)

def follow.plain(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(Gv9.Lo(own9), a)) ->
  {Follow(own9, 1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)} : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, found, {==},
    (Nt.Mem.get(m, a), (O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9), Inr{(no, (Nt.Wd.num{0n}, ({==}, {==})))})), {==})

def follow.out(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +low9: Sp.Le(Gv9.Lo(own9), a)) ->
  {Follow(own9, 1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)} : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, out.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, c, t, d, o, b, ord, lb, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g)}, still, (Nt.Wd.num{0n}, ({==}, {==}))))})), {==})

def follow.old(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}, +same: Sp.Le(top2, top), +fr9: Gv9.Free(own9, a, 1n)) ->
  {Follow(own9, 1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, two), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, move.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)}, Inr{(O.lt.no(top, top2, same), (Nt.Wd.num{0n}, ({==}, {==})))}, fr9))})), {==})

def follow.new(+own9: Gv9.Low, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {Sp0.Fn.run(own9, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end), +fr9: Gv9.Free(own9, a, 1n)) ->
  {Follow(own9, 1n+q, a, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Follow(own9, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs) : Nt.Res}:
  D0.fun.run(own9, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs, Follow(own9, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs), found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, O0.load(own9, m, Hp.Eng.pages(g), end, a, 0n, e, le, two), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, move.first(own9, q, a, m, hp, lim, lo, hi, top, full, en, next, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Follow(own9, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, full, en, next}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), ([Nt.Wd.adr{y}], (Me0.one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+y}, Nt.Wd.num{1n}), Nt.Wd.adr{y}, Me0.last(y, Ft.below(y, end, c, ly))), {==})))}, fr9))})), {==})
