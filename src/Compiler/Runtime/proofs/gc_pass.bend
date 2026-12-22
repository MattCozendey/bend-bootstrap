# collector: Rt.scan, one word at a time
# ======================================
#
# Each fact says that a run at the address i goes on at 1 + i, and in which state.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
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

# the end
def pass.end(+q: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, i)) ->
  {Scan(1n+q, i, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)} : Nt.Res}:
  +s = Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g)
  D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{i}], s, fs, Nt.Res.ret{Nt.Wd.num{0n}, s}, found, {==}, Inr{(O.lt.no(i, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

# a word that is no pointer
def pass.plain(+q: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+i, top), +le: Sp.Le(1n+i, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, i), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Scan(1n+q, i, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == Scan(q, 1n+i, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs, Scan(q, 1n+i, m, r, g, fs), found, {==},
    Inl{(O.lt.yes(i, top, lt), (Nt.Mem.get(m, i), (O.load(m, Hp.Eng.pages(g), end, i, 0n, e, le), Inr{(no,
      ([Nt.Wd.adr{1n+i}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, O.plus(i, 1n, Ft.below(1n+i, end, c, le))), {==})))})))})

# what a pointer to the address a does: the code after the load
def Point(+q: Nat, +i: Nat, +w: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  +next = Rt.Go(Rt.Rt.scan(), [Rt.Plus(Rt.L(0n), Rt.N(1n))])
  D.Does(Nt.Ins.let{Rt.Op1(Nt.Op.adr{}, Rt.L(1n)), Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.from()), next, Rt.Lt(Rt.L(2n), Rt.Reg(Nt.Reg.to()),
        Nt.Ins.call{Rt.Rt.move(), [Rt.L(1n)], Nt.Ins.store{Rt.L(0n), 0n, Rt.L(3n), next}},
        next))}, q, [Nt.Wd.adr{i}, w], s, fs, r)

def pass.ptr(+q: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +res: Nt.Res,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +lt: Sp.Le(1n+i, top), +le: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a} : Nt.Wd},
  h: Point(q, i, Nt.Wd.ptr{t, d, a}, Hp.State.of(m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g), fs, res)) -> {Scan(1n+q, i, m, Sp.Regs{hp, lim, from, to, top, full, en, next}, g, fs) == res : Nt.Res}:
  +r = {Sp.Regs{hp, lim, from, to, top, full, en, next} : Sp.Regs}
  D.fun.run(Rt.Fun.scan(), q, [Nt.Wd.adr{i}], Hp.State.of(m, r, g), fs, res, found, {==},
    Inl{(O.lt.yes(i, top, lt), (Nt.Wd.ptr{t, d, a}, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.adr{i}, 0n), Some{Nt.Mem.get(m, i)}, Some{Nt.Wd.ptr{t, d, a}}, O.load(m, Hp.Eng.pages(g), end, i, 0n, e, le),
      O.some(Nt.Wd, Nt.Mem.get(m, i), Nt.Wd.ptr{t, d, a}, w)), Inl{({==}, h)})))})

# a pointer to a cell that stays
def pass.out(+q: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+i, top), +le: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, +ord: Sp.Le(lo, hi), +la: Sp.Le(a, end), still: Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a))) ->
  {Scan(1n+q, i, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) == Scan(q, 1n+i, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) : Nt.Res}:
  match still:
    case Inl{x}:
      pass.ptr(q, i, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+i, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, lt, le, t, d, a, w,
        (Nt.Wd.adr{a}, (O.adr.ptr(t, d, a, Hd.any(), Ft.below(a, end, c, la)), Inl{(O.lt.yes(a, lo, x),
          ([Nt.Wd.adr{1n+i}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, O.plus(i, 1n, Ft.below(1n+i, end, c, le))), {==})))})))
    case Inr{+x}:
      pass.ptr(q, i, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+i, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs), found, end, e, lt, le, t, d, a, w,
        (Nt.Wd.adr{a}, (O.adr.ptr(t, d, a, Hd.any(), Ft.below(a, end, c, la)), Inr{(O.lt.no(a, lo, K.le.trans(lo, hi, a, ord, x)), Inr{(O.lt.no(a, hi, x),
          ([Nt.Wd.adr{1n+i}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, O.plus(i, 1n, Ft.below(1n+i, end, c, le))), {==})))})})))

# a pointer to a cell that moves, or has moved, to b
def pass.move(+q: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +lim: Nat, +lo: Nat, +hi: Nat, +top: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +g: Hp.Eng, +fs: List<&2, Nt.Fun>,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+i, top), +le: Sp.Le(1n+i, end), +t: Nt.Cell, +d: Bool, +a: Nat, +w: {Nt.Mem.get(m, i) == Nt.Wd.ptr{t, d, a} : Nt.Wd}, +from: Sp.Le(lo, a), +to: Sp.Le(1n+a, hi), +la: Sp.Le(a, end), +b: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, a}], Hp.State.of(m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g), fs) ==
    Nt.Res.ret{Nt.Wd.ptr{t, d, b}, Hp.State.of(m2, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g)} : Nt.Res}) ->
  {Scan(1n+q, i, m, Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next}, g, fs) ==
    Scan(q, 1n+i, Nt.Wds.set(m2, i, Nt.Wd.ptr{t, d, b}), Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next}, g, fs) : Nt.Res}:
  +v = {Nt.Wd.ptr{t, d, b} : Nt.Wd}
  +r2 = {Sp.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, full, en, next} : Sp.Regs}
  pass.ptr(q, i, m, hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, full, en, next, g, fs, Scan(q, 1n+i, Nt.Wds.set(m2, i, v), r2, g, fs), found, end, e, lt, le, t, d, a, w,
    (Nt.Wd.adr{a}, (O.adr.ptr(t, d, a, Hd.any(), Ft.below(a, end, c, la)), Inr{(O.lt.no(a, lo, from), Inl{(O.lt.yes(a, hi, to),
      ([Nt.Wd.ptr{t, d, a}], (v, (Hp.State.of(m2, r2, g), ({==}, (call, (i, (v, (Hp.State.of(Nt.Wds.set(m2, i, v), r2, g), ({==}, ({==}, (O.store(m2, r2, g, end, i, v, e, le),
        ([Nt.Wd.adr{1n+i}], (one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{i}, Nt.Wd.num{1n}), Nt.Wd.adr{1n+i}, O.plus(i, 1n, Ft.below(1n+i, end, c, le))), {==}))))))))))))))})})))
