# lane_code.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Me0
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./plain_gc_ops.bend as O0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/proofs/gc_code.bend as Co
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_slide.bend as Sl

def watch.exp(+own9: Gv9.Wide, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words(), +i: Nat, +c: Nat, e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{c}} : Me0.May()}) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Rl.Watch.at(i), ls) == Some{Nt.Wd.adr{c}} : Me0.May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      e

def load.exp(+own9: Gv9.Wide, +m: Me0.Words(), +pages: Nat, +end: Nat, +us: Me0.Words(), +i: Nat, +w: Nat, +j: Nat, +pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{w}} : Me0.May()},
  +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, +low9: Sp.Le(Gv9.Lo(own9), w), +hi9: Sp.Le(1n+w, Gv9.Hi(own9))) -> {Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), 0n) == Some{Nt.Wd.num{j}} : Me0.May()}:
  %Equal.sym(Me0.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), Some{Nt.Wd.adr{w}}, e) : {Gv9.Exp.load.run(own9, m, pages, _, 0n) == Some{Nt.Wd.num{j}} : Me0.May()}
  %hj : {Gv9.Exp.load.run(own9, m, pages, Some{Nt.Wd.adr{w}}, 0n) == Some{_} : Me0.May()}
  O0.load(own9, m, pages, end, w, 0n, pg, le, low9, hi9)

def store(+own9: Gv9.Wide, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, a, 1n)) -> {Gv9.State.store(own9, Lm.St(m, r, g, us), a, w) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}:
  Gv9.store.of(own9, Lm.St(m, r, g, us), a, w, Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)}, two, fr9, Me0.store(m, r, g, us, end, a, w, e, h, Gv9.two(own9, a, two)))

def loads(+own9: Gv9.Wide, n: Nat, +j: Nat, +i: Nat, +ls: Me0.Words(), +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Me0.May()},
  +le: Sp.Le(Nat.add(n, Nat.add(i, a)), end), +low9: Sp.Le(Gv9.Lo(own9), a), +hi9: Sp.Le(Nat.add(n, Nat.add(i, a)), Gv9.Hi(own9))) -> {Gv9.State.exps(own9, Lm.St(m, r, g, us), Rt.Exp.loads(n, Rt.L(j), i), ls) == Some{Hp.Mem.words(n, m, Nat.add(i, a))} : Maybe<&2, Me0.Words()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.add(i, a)
      Lo.cons.to(Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i), Gv9.State.exps(own9, Lm.St(m, r, g, us), Rt.Exp.loads(p, Rt.L(j), 1n+i), ls), Nt.Mem.get(m, b), Hp.Mem.words(p, m, 1n+b),
        (%Equal.sym(Me0.May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), _, i) == Some{Nt.Mem.get(m, b)} : Me0.May()};
          O0.load(own9, m, Hp.Eng.pages(g), end, a, i, pg, L.le.skip(1n, p, b, end, le), K.le.trans(Gv9.Lo(own9), a, b, low9, L.le.up(i, a)), L.le.skip(1n, p, b, Gv9.Hi(own9), hi9))
          : {Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i) == Some{Nt.Mem.get(m, b)} : Me0.May()}),
        loads(own9, p, j, 1n+i, ls, m, r, g, us, a, end, pg, at, L.le.slide(1n, p, b, end, le), low9, L.le.slide(1n, p, b, Gv9.Hi(own9), hi9)))

def full.at(+own9: Gv9.Wide, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words()) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls) == Some{Nt.Wd.adr{Rs.Regs.full(r)}} : Me0.May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def tidy.exps(+own9: Gv9.Wide, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fit: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool}) ->
  {Gv9.State.exps(own9, Lm.St(m, r, g, us), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]))) == Some{Me0.Tidy.words(at, n, j, a, Rs.Regs.full(r))} : Maybe<&2, Me0.Words()>}:
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}])
  +ls = Me0.Ls(ws, a, f, xs)
  Co.four(Nt.Wds.get(ls, 4n+n), Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wds.get(ls, n), Gv9.State.exp(own9, Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls), Nt.Wd.adr{at}, Nt.Wd.num{Nat.add(j, n)}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)},
    Me0.At(ws, n, a, f, 2n, xs, len), Me0.all.exp(ls, 3n+n, n, j, fit, Me0.At(ws, n, a, f, 1n, xs, len)), Lo.local(ws, n, 0n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len), full.at(own9, m, r, g, us, ls))

def keep.exp(+own9: Gv9.Wide, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words(), +n: Nat, +w: Nat, +all: Nat, +x: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end),
  +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Me0.May()}, +marks: Me0.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +low9: Sp.Le(Gv9.Lo(own9), w), +hb9: Sp.Le(Nat.add(Rl.Watch.back(), w), Gv9.Hi(own9))) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Me0.Watch.most(n), ls) == Some{Nt.Wd.num{Me0.Keep(x, n, all)}} : Me0.May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      +hall = L.fst({Nt.Mem.get(m, w) == Nt.Wd.num{all} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(959n, w)) == Nt.Wd.num{x} : Nt.Wd}, marks)
      +hq = L.snd({Nt.Mem.get(m, w) == Nt.Wd.num{all} : Nt.Wd}, {Nt.Mem.get(m, Nat.add(959n, w)) == Nt.Wd.num{x} : Nt.Wd}, marks)
      +pages = Hp.Eng.pages(g)
      +base = Nat.add(Rl.Watch.back(), w)
      +small = {K.le.trans(64n, Rl.Watch.back(), end, {==}, K.le.trans(Rl.Watch.back(), base, end, K.le.add(Rl.Watch.back(), w), be)) : Sp.Le(64n, end)}
      +s1 = {Sl.sub.le(64n, x, hx) : Sp.Le(Nat.sub(64n, x), 64n)}
      +s2 = {Sl.sub.le(Nat.sub(64n, x), n, hn) : Sp.Le(Me0.Most(x, n), Nat.sub(64n, x))}
      Me0.keep.run(Nt.Exp.op.run(Nt.Op.sub{}, Nt.Exp.op.run(Nt.Op.sub{}, Some{Nt.Wd.num{64n}}, Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 959n)}}), 0n)), Some{Nt.Wd.num{n}}),
        Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), 0n), Me0.Most(x, n), all,
        Me0.most.run(Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 959n)}}), 0n), x, n, hx, hn, Ft.below(Nat.sub(64n, x), end, c, K.le.trans(Nat.sub(64n, x), 64n, end, s1, small)),
          Ft.below(Me0.Most(x, n), end, c, K.le.trans(Me0.Most(x, n), Nat.sub(64n, x), end, s2, K.le.trans(Nat.sub(64n, x), 64n, end, s1, small))),
          load.exp(own9, m, pages, end, us, 959n, Nat.add(959n, w), x, pg, be, Me0.watch.adr(us, base, 959n, Nat.add(959n, w), {==}, end, c, be, eb), hq, K.le.trans(Gv9.Lo(own9), w, Nat.add(959n, w), low9, L.le.up(959n, w)), hb9)),
        load.exp(own9, m, pages, end, us, 0n, w, all, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), Me0.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), hall, low9, K.le.trans(1n+w, Nat.add(Rl.Watch.back(), w), Gv9.Hi(own9), L.le.right(1n, Rl.Watch.back(), w, {==}), hb9)))
