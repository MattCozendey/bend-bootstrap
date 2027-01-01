# collector: the code of Rt.scan in one round, and of Rt.follow
# =============================================================
#
# ./gc_pass.bend for a run under a rule (./round_kit.bend). A round of Rt.scan reads one word or two, and calls Rt.move and Rt.follow for the first pointer to a cell that moves

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/checked.bend as Ck
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./round_kit.bend as Rk
import ./round_does.bend as D0
import ../../Native/proofs/checked_hop.bend as Hoc
import ../../Native/proofs/hop.bend as Ho
import ./gc_pass.bend as Me0

def Scan.code() -> Nt.Ins:
  D.Fun.body(Rt.Fun.scan())

# what a round of it gives when it goes on at the word i, and when it ends
def Scan(+k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng) -> Nt.Res:
  Ho.tail(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{i}], Rk.State.of(m, r, g))

# the round, at its first word or at its second
def Run(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match u:
    case Me0.At.first{+a}:
      Hoc.run(rl, 1n+q, Scan.code(), [Nt.Wd.adr{a}], Rk.State.of(m, r, g), fs)
    case Me0.At.second{+a, +w}:
      Hoc.run(rl, 1n+q, Me0.Other(), [Nt.Wd.adr{a}, w], Rk.State.of(m, r, g), fs)

def skip.run(+rl: Ck.Rule, +q: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +e: Nt.Exp, +o2: Nt.Test, +x2: Nt.Exp, +y2: Nt.Exp, +h2: Nt.Ins, +c2: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e1: {Ck.State.test(rl, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, e2: {Ck.State.exp(rl, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}, e3: {Ck.State.test(rl, s, o2, x2, y2, Nt.Wds.snoc(ls, w)) == Some{False{}} : Maybe<&2, Bool>}) ->
  {Hoc.run(rl, 1n+q, Nt.Ins.if{o, x, y, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, m}, ls, s, fs) == Hoc.run(rl, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  +r = Hoc.run(rl, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs)
  D.if.to(Ck.State.test(rl, s, o, x, y, ls), True{}, u => Hoc.run(rl, 1n+q, Nt.Ins.let{e, Nt.Ins.if{o2, x2, y2, h2, c2}}, ls, s, fs), u => Hoc.run(rl, 1n+q, m, ls, s, fs), r, e1,
    D.word.to(Ck.State.exp(rl, s, e, ls), w, v => Hoc.run(rl, 1n+q, Nt.Ins.if{o2, x2, y2, h2, c2}, Nt.Wds.snoc(ls, v), s, fs), r, e2,
      D.if.to(Ck.State.test(rl, s, o2, x2, y2, Nt.Wds.snoc(ls, w)), False{}, u => Hoc.run(rl, 1n+q, h2, Nt.Wds.snoc(ls, w), s, fs), u => Hoc.run(rl, 1n+q, c2, Nt.Wds.snoc(ls, w), s, fs), r, e3, {==})))

def end.first(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, le: Sp.Le(top, a)) -> {Run(rl, Me0.At.first{a}, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) == Ho.done(Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)) : Nt.Res}:
  +s = Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)
  D0.does.hop(rl, Scan.code(), q, [Nt.Wd.adr{a}], s, fs, Ho.done(Nt.Wd.num{0n}, s),
    Inr{(O.lt.no(a, top, le), (Nt.Wd.num{0n}, ({==}, {==})))})

def end.second(+rl: Ck.Rule, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(1n+a, end), le: Sp.Le(top, 1n+a)) -> {Run(rl, Me0.At.second{a, w}, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) == Ho.done(Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)) : Nt.Res}:
  +s = Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)
  D0.does.hop(rl, Me0.Other(), q, [Nt.Wd.adr{a}, w], s, fs, Ho.done(Nt.Wd.num{0n}, s),
    Inr{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, False{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.no(1n+a, top, le)), (Nt.Wd.num{0n}, ({==}, {==})))})

def pass.end(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +il: Sp.Le(Me0.At.at(u), end), +le: Sp.Le(top, Me0.At.at(u))) ->
  {Run(rl, u, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) == Ho.done(Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      end.first(rl, q, a, m, hp, lim, from, to, top, us, g, fs, found, le)
    case Me0.At.second{+a, +w}:
      end.second(rl, q, a, w, m, hp, lim, from, to, top, us, g, fs, end, c, il, le)

def plain.first(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(1n+a, top), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(2n, a), +fl9: Rk.Free(rl, a, 1n)) -> {Run(rl, Me0.At.first{a}, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) == Run(rl, Me0.At.second{a, Nt.Mem.get(m, a)}, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) : Nt.Res}:
  +w = Nt.Mem.get(m, a)
  +s = Rk.State.of(m, Rk.Regs{hp, lim, from, to, top, us}, g)
  +ptr = Rt.Scan.move(0n, Me0.Next(0n), Me0.More(0n))
    skip.run(rl, q, Nt.Test.lt{}, Rt.L(0n), Rt.Reg(Nt.Reg.top()), Nt.Exp.load{Rt.L(0n), 0n}, Nt.Test.ptr{}, Rt.L(1n), Sl.Exp.any(), ptr, Me0.Other(), Rt.Ret(Nt.Wd.num{0n}), [Nt.Wd.adr{a}], s, fs, w,
      O.lt.yes(a, top, lt), Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9, fl9), no)

def plain.second(+rl: Ck.Rule, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end),
  +lt: Sp.Le(2n+a, top), +le: Sp.Le(2n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, 1n+a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(2n, 1n+a), +fl9: Rk.Free(rl, 1n+a, 1n)) -> {Run(rl, Me0.At.second{a, w}, q, m, Rk.Regs{hp, lim, from, to, top, us}, g, fs) == Scan(q, 2n+a, m, Rk.Regs{hp, lim, from, to, top, us}, g) : Nt.Res}:
  +r = {Rk.Regs{hp, lim, from, to, top, us} : Rk.Regs}
  +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
  D0.does.hop(rl, Me0.Other(), q, [Nt.Wd.adr{a}, w], Rk.State.of(m, r, g), fs, Scan(q, 2n+a, m, r, g),
    Inl{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Mem.get(m, 1n+a), (Rk.load(rl, m, Hp.Eng.pages(g), end, a, 1n, e, le, low9, fl9), Inr{(no, ([Nt.Wd.adr{2n+a}], (Me0.one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{2n}), Nt.Wd.adr{2n+a}, O.plus(a, 2n, Ft.below(2n+a, end, c, le))), D0.jump.to(q, Rt.Fun.scan(), [Nt.Wd.adr{2n+a}], Rk.State.of(m, r, g), fs, found, {==}))))})))})

def Longer(+hop: Bool, +rl: Ck.Rule, +nx: Nt.Ins, +more: Nt.Ins, +top: Nat, +top2: Nat, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  Sp.Alt(Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{True{}} : Maybe<&2, Bool>}, D0.Does(hop, rl, more, q, ls, s, fs, res)),
    Sp.And({Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{top}, Nt.Wd.adr{top2}) == Some{False{}} : Maybe<&2, Bool>}, D0.Does(hop, rl, nx, q, ls, s, fs, res)))

def out.first(+hop: Bool, +rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D0.Does(hop, rl, nx, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res)) -> D0.Does(hop, rl, Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

def move.first(+hop: Bool, +rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(hop, rl, nx, more, top, top2, q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Rk.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), fs, res), +fr9: Rk.Free(rl, a, 1n)) -> D0.Does(hop, rl, Rt.Scan.move(0n, nx, more), q, [Nt.Wd.adr{a}, Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, o} : Nt.Wd}
  +r2 = {Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us} : Rk.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, o}], (x, (Rk.State.of(m2, r2, g), ({==}, (call, (a, (x, (Rk.State.of(Nt.Wds.set(m2, a, x), r2, g), ({==}, ({==}, (Rk.store(rl, m2, r2, g, end, a, x, e, le, two, fr9), h))))))))))))))})}))

def out.second(+rl: Ck.Rule, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), h: D0.Does(True{}, rl, nx, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res)) -> D0.Does(True{}, rl, Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res):
  match still:
    case Inl{x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inl{(O.lt.yes(b, lo, x), h)}))
    case Inr{+x}:
      (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), lb), Inr{(O.lt.no(b, lo, K.le.trans(lo, hi, b, ord, x)), Inr{(O.lt.no(b, hi, x), h)})}))

def move.second(+rl: Ck.Rule, +q: Nat, +a: Nat, +w: Nt.Wd, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +le: Sp.Le(1n+1n+a, end), +two: Sp.Le(2n, 1n+a), +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}, +nx: Nt.Ins, +more: Nt.Ins, +res: Nt.Res,
  h: Longer(True{}, rl, nx, more, top, top2, q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Rk.State.of(Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), fs, res), +fr9: Rk.Free(rl, 1n+a, 1n)) -> D0.Does(True{}, rl, Rt.Scan.move(1n, nx, more), q, [Nt.Wd.adr{a}, w, Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res):
  +x = {Nt.Wd.ptr{t, d, z, o} : Nt.Wd}
  +r2 = {Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us} : Rk.Regs}
  (Nt.Wd.adr{b}, (O.adr.ptr(t, d, b, o, Hd.any(), Ft.below(b, end, c, lb)), Inr{(O.lt.no(b, lo, from), Inl{(O.lt.yes(b, hi, to), (Nt.Wd.adr{top}, ({==},
    ([Nt.Wd.ptr{t, d, b, o}], (x, (Rk.State.of(m2, r2, g), ({==}, (call, (1n+a, (x, (Rk.State.of(Nt.Wds.set(m2, 1n+a, x), r2, g), ({==}, ({==}, (Rk.store(rl, m2, r2, g, end, 1n+a, x, e, le, two, fr9), h))))))))))))))})}))

def next.does(+rl: Ck.Rule, +i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}) ->
  D0.Does(True{}, rl, Me0.Next(i), q, Con{Nt.Wd.adr{a}, ls}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, Scan(q, 1n+Nat.add(i, a), m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)):
  ([Nt.Wd.adr{1n+Nat.add(i, a)}], (Me0.one(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n+i}), Nt.Wd.adr{1n+Nat.add(i, a)}, O.plus(a, 1n+i, Ft.below(1n+Nat.add(i, a), end, c, le))), D0.jump.to(q, Rt.Fun.scan(), [Nt.Wd.adr{1n+Nat.add(i, a)}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, found, {==})))

def Follow(+rl: Ck.Rule, +k: Nat, +i: Nat, +m: List<&2, Nt.Wd>, +r: Rk.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  D0.Fn.run(rl, k, Nt.Fn.rt{Rt.Rt.follow()}, [Nt.Wd.adr{i}], Rk.State.of(m, r, g), fs)

def more.does(+rl: Ck.Rule, +i: Nat, +q: Nat, +a: Nat, +ls: List<&2, Nt.Wd>, +z: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+Nat.add(i, a), end), +lz: Sp.Le(z, end), +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +follow: {Follow(rl, q, z, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, us}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}) -> D0.Does(True{}, rl, Me0.More(i), q, Con{Nt.Wd.adr{a}, ls}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+z, us}, g), fs, Scan(q, 1n+Nat.add(i, a), m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)):
  ([Nt.Wd.adr{z}], (Nt.Wd.num{0n}, (Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), (Me0.one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+z}, Nt.Wd.num{1n}), Nt.Wd.adr{z}, Me0.last(z, Ft.below(z, end, c, lz))),
    (follow, next.does(rl, i, q, a, Nt.Wds.snoc(ls, Nt.Wd.num{0n}), m2, hp, lim, lo, hi, top2, us, g, fs, end, c, le, found))))))

def Point(+rl: Ck.Rule, u: Me0.At, +q: Nat, +x: Nt.Wd, +s: Nt.State, +fs: List<&2, Nt.Fun>, +r: Nt.Res) -> Data:
  match u:
    case Me0.At.first{+a}:
      D0.Does(True{}, rl, Rt.Scan.move(0n, Me0.Next(0n), Me0.More(0n)), q, [Nt.Wd.adr{a}, x], s, fs, r)
    case Me0.At.second{+a, +w}:
      D0.Does(True{}, rl, Rt.Scan.move(1n, Me0.Next(1n), Me0.More(1n)), q, [Nt.Wd.adr{a}, w, x], s, fs, r)

def ptr.any(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +res: Nt.Res,
  h: Point(rl, u, q, Nt.Wd.ptr{t, d, b, o}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res), +low9: Sp.Le(2n, Me0.At.at(u)), +fl9: Rk.Free(rl, Me0.At.at(u), 1n)) -> {Run(rl, u, q, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == res : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      D0.does.hop(rl, Scan.code(), q, [Nt.Wd.adr{a}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res,
        Inl{(O.lt.yes(a, top, lt), (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9, fl9),
          O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, h)})))})
    case Me0.At.second{+a, +w}:
      +il = K.le.trans(1n+a, 2n+a, end, K.le.succ(1n+a, 1n+a, K.le.refl(1n+a)), le)
      D0.does.hop(rl, Me0.Other(), q, [Nt.Wd.adr{a}, w], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, res,
        Inl{(Me0.here(Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{a}, Nt.Wd.num{1n}), 1n+a, top, True{}, O.plus(a, 1n, Ft.below(1n+a, end, c, il)), O.lt.yes(1n+a, top, lt)), (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 1n), Some{Nt.Mem.get(m, 1n+a)}, Some{Nt.Wd.ptr{t, d, b, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, a, 1n, e, le, low9, fl9),
          O.some(Nt.Wd, Nt.Mem.get(m, 1n+a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, h)})))})

def pass.out(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +low9: Sp.Le(2n, Me0.At.at(u)), +fl9: Rk.Free(rl, Me0.At.at(u), 1n)) ->
  {Run(rl, u, q, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Scan(q, 1n+Me0.At.at(u), m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(rl, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), out.first(True{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, c, t, d, o, b, ord, lb, Me0.Next(0n), Me0.More(0n), Scan(q, 1n+a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), still, next.does(rl, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, us, g, fs, end, c, le, found)), low9, fl9)
    case Me0.At.second{+a, +w}:
      ptr.any(rl, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+1n+a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), out.second(rl, q, a, w, m, hp, lim, lo, hi, top, us, g, fs, end, c, t, d, o, b, ord, lb, Me0.Next(1n), Me0.More(1n), Scan(q, 1n+1n+a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), still, next.does(rl, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}], m, hp, lim, lo, hi, top, us, g, fs, end, c, le, found)), low9, fl9)

def pass.old(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +two: Sp.Le(2n, Me0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}, +same: Sp.Le(top2, top), +fr9: Rk.Free(rl, Me0.At.at(u), 1n)) ->
  {Run(rl, u, q, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Scan(q, 1n+Me0.At.at(u), Nt.Wds.set(m2, Me0.At.at(u), Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(rl, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), move.first(True{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Me0.Next(0n), Me0.More(0n), Scan(q, 1n+a, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), Inr{(O.lt.no(top, top2, same), next.does(rl, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, top2, us, g, fs, end, c, le, found))}, fr9), two, fr9)
    case Me0.At.second{+a, +w}:
      ptr.any(rl, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), move.second(rl, q, a, w, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Me0.Next(1n), Me0.More(1n), Scan(q, 1n+1n+a, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g), Inr{(O.lt.no(top, top2, same), next.does(rl, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, top2, us, g, fs, end, c, le, found))}, fr9), two, fr9)

def pass.new(+rl: Ck.Rule, u: Me0.At, +q: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.scan()}) == Some{Rt.Fun.scan()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +lt: Sp.Le(1n+Me0.At.at(u), top), +le: Sp.Le(1n+Me0.At.at(u), end), +two: Sp.Le(2n, Me0.At.at(u)), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, Me0.At.at(u)) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end), +m4: List<&2, Nt.Wd>, +top4: Nat,
  +follow: {Follow(rl, q, y, Nt.Wds.set(m2, Me0.At.at(u), Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g)} : Nt.Res}, +fr9: Rk.Free(rl, Me0.At.at(u), 1n)) -> {Run(rl, u, q, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Scan(q, 1n+Me0.At.at(u), m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g) : Nt.Res}:
  match u:
    case Me0.At.first{+a}:
      ptr.any(rl, Me0.At.first{a}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+a, m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g), move.first(True{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Me0.Next(0n), Me0.More(0n), Scan(q, 1n+a, m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g), Inl{(O.lt.yes(top, 1n+y, more), more.does(rl, 0n, q, a, [Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, us, g, fs, end, c, le, ly, found, m4, top4, follow))}, fr9), two, fr9)
    case Me0.At.second{+a, +w}:
      ptr.any(rl, Me0.At.second{a, w}, q, m, hp, lim, lo, hi, top, us, g, fs, found, end, e, c, lt, le, t, d, o, b, v, Scan(q, 1n+1n+a, m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g), move.second(rl, q, a, w, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Me0.Next(1n), Me0.More(1n), Scan(q, 1n+1n+a, m4, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top4, us}, g), Inl{(O.lt.yes(top, 1n+y, more), more.does(rl, 1n, q, a, [w, Nt.Wd.ptr{t, d, b, o}, Nt.Wd.adr{b}, Nt.Wd.adr{top}, Nt.Wd.ptr{t, d, z, o}], y, Nt.Wds.set(m2, 1n+a, Nt.Wd.ptr{t, d, z, o}), hp, lim, lo, hi, us, g, fs, end, c, le, ly, found, m4, top4, follow))}, fr9), two, fr9)

def follow.plain(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), no: {Nt.Test.run(Nt.Test.ptr{}, Nt.Mem.get(m, a), Hd.any()) == Some{False{}} : Maybe<&2, Bool>}, +low9: Sp.Le(2n, a), +fl9: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, 1n+q, a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)} : Nt.Res}:
  D0.fun.run(rl, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)}, found, {==},
    (Nt.Mem.get(m, a), (Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9, fl9), Inr{(no, (Nt.Wd.num{0n}, ({==}, {==})))})), {==})

def follow.out(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +ord: Sp.Le(lo, hi), +lb: {Nt.Nat.fits(b) == True{} : Bool}, still: Sp.Alt(Sp.Le(1n+b, lo), Sp.Le(hi, b)), +low9: Sp.Le(2n, a), +fl9: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, 1n+q, a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)} : Nt.Res}:
  D0.fun.run(rl, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, low9, fl9), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, out.first(False{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, c, t, d, o, b, ord, lb, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g)}, still, (Nt.Wd.num{0n}, ({==}, {==}))))})), {==})

def follow.old(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}, +same: Sp.Le(top2, top), +fr9: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, 1n+q, a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)} : Nt.Res}:
  D0.fun.run(rl, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)}, found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, two, fr9), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, move.first(False{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, top2, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Nt.Res.ret{Nt.Wd.num{0n}, Rk.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top2, us}, g)}, Inr{(O.lt.no(top, top2, same), (Nt.Wd.num{0n}, ({==}, {==})))}, fr9))})), {==})

def follow.new(+rl: Ck.Rule, +q: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nt.Wd, +lim: Nt.Wd, +lo: Nat, +hi: Nat, +top: Nat, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.follow()}) == Some{Rt.Fun.follow()} : Maybe<&2, Nt.Fun>}, +end: Nat, +e: Sp.Le(end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())), +c: Ft.Cap(Sp.Pages.most(), end), +le: Sp.Le(1n+a, end), +two: Sp.Le(2n, a), +t: Nt.Cell, +d: Bool, +o: Bool, +b: Nat, +v: {Nt.Mem.get(m, a) == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, +from: Sp.Le(lo, b), +to: Sp.Le(1n+b, hi), +lb: Sp.Le(b, end), +z: Nat, +m2: List<&2, Nt.Wd>, +y: Nat,
  +call: {D0.Fn.run(rl, q, Nt.Fn.rt{Rt.Rt.move()}, [Nt.Wd.ptr{t, d, b, o}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs) == Nt.Res.ret{Nt.Wd.ptr{t, d, z, o}, Rk.State.of(m2, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g)} : Nt.Res}, +more: Sp.Le(top, y), +ly: Sp.Le(y, end), +fr9: Rk.Free(rl, a, 1n)) ->
  {Follow(rl, 1n+q, a, m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g, fs) == Follow(rl, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g, fs) : Nt.Res}:
  D0.fun.run(rl, Rt.Fun.follow(), q, [Nt.Wd.adr{a}], Rk.State.of(m, Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, top, us}, g), fs, Follow(rl, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g, fs), found, {==},
    (Nt.Wd.ptr{t, d, b, o}, (Equal.trans(Maybe<&2, Nt.Wd>, Ck.Mem.load(rl, m, Hp.Eng.pages(g), Nt.Wd.adr{a}, 0n), Some{Nt.Mem.get(m, a)}, Some{Nt.Wd.ptr{t, d, b, o}}, Rk.load(rl, m, Hp.Eng.pages(g), end, a, 0n, e, le, two, fr9), O.some(Nt.Wd, Nt.Mem.get(m, a), Nt.Wd.ptr{t, d, b, o}, v)), Inl{({==}, move.first(False{}, rl, q, a, m, hp, lim, lo, hi, top, us, g, fs, end, e, c, t, d, o, b, le, two, from, to, lb, z, m2, 1n+y, call, Rt.Ret(Nt.Wd.num{0n}), Rt.Go(Rt.Rt.follow(), Rt.Scan.last()), Follow(rl, q, y, Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g, fs), Inl{(O.lt.yes(top, 1n+y, more), ([Nt.Wd.adr{y}], (Me0.one(Nt.Op.run(Nt.Op.minus{}, Nt.Wd.adr{1n+y}, Nt.Wd.num{1n}), Nt.Wd.adr{y}, Me0.last(y, Ft.below(y, end, c, ly))), D0.jump.call(rl, q, Nt.Fn.rt{Rt.Rt.follow()}, [Nt.Wd.adr{y}], Rk.State.of(Nt.Wds.set(m2, a, Nt.Wd.ptr{t, d, z, o}), Rk.Regs{hp, lim, Nt.Wd.adr{lo}, Nt.Wd.adr{hi}, 1n+y, us}, g), fs, {==}))))}, fr9))})), {==})

