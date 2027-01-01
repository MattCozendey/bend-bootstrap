# lane_code.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Me0
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ./plain_gc_spec.bend as Sp0
import ./plain_gc_steps.bend as St0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Runtime/proofs/gc_code.bend as Co
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sel
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ./plain_gc_ops.bend as O0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ./plain_gc_does.bend as D0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ./plain_gc_code.bend as Co0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_slide.bend as Sl
import ./plain_lane_reserve.bend as Rv0
import ../../../../../Compiler/Runtime/proofs/gc_pass.bend as Ps

def Ends(+own9: Gv9.Low, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  St.Later(p, k, Gv9.Ins.run(own9, 1n+p, c, ls, s, fs), res)

def ends.call(+own9: Gv9.Low, +p: Nat, +k: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ws: Me0.Words(), +a: Nat, +f: Nt.Fn, +xs: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +vs: Me0.Words(), +w: Nt.Wd, +t: Nt.State, +res: Nt.Res, +e: {Gv9.State.exps(own9, s, es, Me0.Ls(ws, a, f, xs)) == Some{vs} : Maybe<&2, Me0.Words()>},
  h: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{u}, vs, s, fs), Nt.Res.ret{w, t}), next: Ends(own9, p, k, d, Me0.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), t, fs, res)) -> Ends(own9, p, k, Nt.Ins.call{u, es, d}, Me0.Ls(ws, a, f, xs), s, fs, res):
  match h:
    case Inl{g}:
      Me0.ends.eq(p, k, Gv9.Ins.run(own9, 1n+p, Nt.Ins.call{u, es, d}, Me0.Ls(ws, a, f, xs), s, fs), Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(Me0.Ls(ws, a, f, xs), w), t, fs), res, St0.call.step(own9, p, u, es, d, Me0.Ls(ws, a, f, xs), s, fs, vs, w, t, e, g),
        (%Equal.sym(Me0.Words(), Nt.Wds.snoc(Me0.Ls(ws, a, f, xs), w), Me0.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Me0.snoc(ws, a, f, xs, w)) : Ends(own9, p, k, d, _, t, fs, res); next))
    case Inr{(g, lt)}:
      Inr{(St0.call.more(own9, p, u, es, d, Me0.Ls(ws, a, f, xs), s, fs, vs, e, g), lt)}

def let.step(+own9: Gv9.Low, +p: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Me0.May()}) -> {Gv9.Ins.run(own9, 1n+p, Nt.Ins.let{e, d}, ls, s, fs) == Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  D.word.to(Gv9.State.exp(own9, s, e, ls), w, v => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), s, fs), Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h, {==})

def ends.let(+own9: Gv9.Low, +p: Nat, +k: Nat, +x: Nt.Exp, +d: Nt.Ins, +ws: Me0.Words(), +a: Nat, +f: Nt.Fn, +xs: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +res: Nt.Res, +e: {Gv9.State.exp(own9, s, x, Me0.Ls(ws, a, f, xs)) == Some{w} : Me0.May()}, next: Ends(own9, p, k, d, Me0.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs, res)) ->
  Ends(own9, p, k, Nt.Ins.let{x, d}, Me0.Ls(ws, a, f, xs), s, fs, res):
  Me0.ends.eq(p, k, Gv9.Ins.run(own9, 1n+p, Nt.Ins.let{x, d}, Me0.Ls(ws, a, f, xs), s, fs), Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(Me0.Ls(ws, a, f, xs), w), s, fs), res, let.step(own9, p, x, d, Me0.Ls(ws, a, f, xs), s, fs, w, e),
    (%Equal.sym(Me0.Words(), Nt.Wds.snoc(Me0.Ls(ws, a, f, xs), w), Me0.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Me0.snoc(ws, a, f, xs, w)) : Ends(own9, p, k, d, _, s, fs, res); next))

def ends.adr(+own9: Gv9.Low, +p: Nat, +k: Nat, +i: Nat, +d: Nt.Ins, +ls: Me0.Words(), +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +b: Nat, +res: Nt.Res, +e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{b}} : Me0.May()}, next: Ends(own9, p, k, d, ls, Lm.St(m, r, g, us), fs, res)) ->
  Ends(own9, p, k, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} nn:
      +s = Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, end, nx}, g, us)
      Me0.ends.eq(p, k, Gv9.Ins.run(own9, 1n+p, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, s, fs), Gv9.Ins.run(own9, 1n+p, d, ls, s, fs), res,
        St0.if.no(own9, p, Nt.Test.none{}, Rt.L(i), Sel.Exp.any(), Rt.Ret(Nt.Status.memory()), d, ls, s, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, i), Nt.Wd.adr{b}, False{}, e, {==})), nn)

def watch.exp(+own9: Gv9.Low, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words(), +i: Nat, +c: Nat, e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{c}} : Me0.May()}) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Rl.Watch.at(i), ls) == Some{Nt.Wd.adr{c}} : Me0.May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      e

def load.exp(+own9: Gv9.Low, +m: Me0.Words(), +pages: Nat, +end: Nat, +us: Me0.Words(), +i: Nat, +w: Nat, +j: Nat, +pg: {end == Nat.mul(pages, Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}) == Some{Nt.Wd.adr{w}} : Me0.May()},
  +hj: {Nt.Mem.get(m, w) == Nt.Wd.num{j} : Nt.Wd}, +low9: Sp.Le(Gv9.Lo(own9), w), +fl9: Gv9.Free(own9, w, 1n)) -> {Gv9.Exp.load.run(own9, m, pages, Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), 0n) == Some{Nt.Wd.num{j}} : Me0.May()}:
  %Equal.sym(Me0.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), i)}}), Some{Nt.Wd.adr{w}}, e) : {Gv9.Exp.load.run(own9, m, pages, _, 0n) == Some{Nt.Wd.num{j}} : Me0.May()}
  %hj : {Gv9.Exp.load.run(own9, m, pages, Some{Nt.Wd.adr{w}}, 0n) == Some{_} : Me0.May()}
  O0.load(own9, m, pages, end, w, 0n, pg, le, low9, fl9)

def store(+own9: Gv9.Low, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +end: Nat, +a: Nat, +w: Nt.Wd, e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, h: Sp.Le(1n+a, end), +two: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, a, 1n)) -> {Gv9.State.store(own9, Lm.St(m, r, g, us), a, w) == Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)} : Maybe<&2, Nt.State>}:
  Gv9.store.of(own9, Lm.St(m, r, g, us), a, w, Some{Lm.St(Nt.Wds.set(m, a, w), r, g, us)}, two, fr9, Me0.store(m, r, g, us, end, a, w, e, h, Gv9.two(own9, a, two)))

def saves(+own9: Gv9.Low, vs: Me0.Words(), +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: Me0.Words(), +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Me0.May()}, h: Lo.Gets(ls, i, vs), +le: Sp.Le(Nat.add(Nv.Wds.length(vs), Nat.add(i, a)), end), +two: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, Nat.add(i, a), Nv.Wds.length(vs))) ->
  {Gv9.Ins.run(own9, 1n+q, Rt.Ins.save(Nv.Wds.length(vs), Rt.L(j), i, c), ls, Lm.St(m, r, g, us), fs) == Gv9.Ins.run(own9, 1n+q, c, ls, Lm.St(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g, us), fs) : Nt.Res}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{e, t}:
      +n = Nv.Wds.length(rest)
      +b = Nat.add(i, a)
      +d = Rt.Ins.save(n, Rt.L(j), 1n+i, c)
      +m2 = Nt.Wds.set(m, b, w)
      +res = Gv9.Ins.run(own9, 1n+q, c, ls, Lm.St(Nt.Mem.put(rest, m2, 1n+b), r, g, us), fs)
      D.adr.to(Nt.Wd.plus(Nt.Wds.get(ls, j), i), b, b0 => Nt.Res.word(Nt.Wds.get(ls, i), w0 => Nt.Res.state(Gv9.State.store(own9, Lm.St(m, r, g, us), b0, w0), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs))), res,
        (%Equal.sym(Me0.May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.Wds.get(ls, j), i) == Some{b} : Maybe<&2, Nat>}),
        D.word.to(Nt.Wds.get(ls, i), w, w0 => Nt.Res.state(Gv9.State.store(own9, Lm.St(m, r, g, us), b, w0), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs)), res, e,
          D.state.to(Gv9.State.store(own9, Lm.St(m, r, g, us), b, w), Lm.St(m2, r, g, us), s2 => Gv9.Ins.run(own9, 1n+q, d, ls, s2, fs), res, store(own9, m, r, g, us, end, b, w, pg, L.le.skip(1n, n, b, end, le), K.le.trans(Gv9.Lo(own9), a, b, two, L.le.up(i, a)), Gv9.cut(own9, Nat.add(i, a), 1n+n, 0n, 1n, K.le.of_zero(n), fr9)),
            saves(own9, rest, q, j, 1n+i, c, ls, m2, r, g, us, fs, a, end, pg, at, t, L.le.slide(1n, n, b, end, le), two, Gv9.cut(own9, Nat.add(i, a), 1n+n, 1n, n, K.le.refl(1n+n), fr9)))))

def loads(+own9: Gv9.Low, n: Nat, +j: Nat, +i: Nat, +ls: Me0.Words(), +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Me0.May()},
  +le: Sp.Le(Nat.add(n, Nat.add(i, a)), end), +low9: Sp.Le(Gv9.Lo(own9), a), +fl9: Gv9.Free(own9, Nat.add(i, a), n)) -> {Gv9.State.exps(own9, Lm.St(m, r, g, us), Rt.Exp.loads(n, Rt.L(j), i), ls) == Some{Hp.Mem.words(n, m, Nat.add(i, a))} : Maybe<&2, Me0.Words()>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +b = Nat.add(i, a)
      Lo.cons.to(Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i), Gv9.State.exps(own9, Lm.St(m, r, g, us), Rt.Exp.loads(p, Rt.L(j), 1n+i), ls), Nt.Mem.get(m, b), Hp.Mem.words(p, m, 1n+b),
        (%Equal.sym(Me0.May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), _, i) == Some{Nt.Mem.get(m, b)} : Me0.May()};
          O0.load(own9, m, Hp.Eng.pages(g), end, a, i, pg, L.le.skip(1n, p, b, end, le), K.le.trans(Gv9.Lo(own9), a, b, low9, L.le.up(i, a)), Gv9.cut(own9, Nat.add(i, a), 1n+p, 0n, 1n, K.le.of_zero(p), fl9))
          : {Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), Nt.Wds.get(ls, j), i) == Some{Nt.Mem.get(m, b)} : Me0.May()}),
        loads(own9, p, j, 1n+i, ls, m, r, g, us, a, end, pg, at, L.le.slide(1n, p, b, end, le), low9, Gv9.cut(own9, Nat.add(i, a), 1n+p, 1n, p, K.le.refl(1n+p), fl9)))

def full.at(+own9: Gv9.Low, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words()) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls) == Some{Nt.Wd.adr{Rs.Regs.full(r)}} : Me0.May()}:
  match r:
    case Sp.Regs{_, _, _, _, _, _, _, _}:
      {==}

def Goes(+own9: Gv9.Low, +p: Nat, +n: Nat, +f: Nt.Fn, +b: Nat, +s: Nt.State, +m: Me0.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Wd.run(own9, p, Nt.Wd.hdr{0n, f}, Hp.Mem.words(n, m, b), s, fs)

def ends.end(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end), +low9: Sp.Le(Gv9.Lo(own9), b), +fl9: Gv9.Free(own9, b, n)) ->
  Ends(own9, p, k, Me0.Code.end(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])), Lm.St(m, r, g, us), fs, Goes(own9, p, n, f, b, Lm.St(m, r, g, us), m, fs)):
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])
  +ls = Me0.Ls(ws, a, f, xs)
  +s = Lm.St(m, r, g, us)
  Inl{D0.does.ok(own9, Me0.Code.end(n), p, ls, s, fs, Goes(own9, p, n, f, b, s, m, fs), (Hp.Mem.words(n, m, b), (Nt.Wd.hdr{0n, f}, (loads(own9, n, 6n+n, 0n, ls, m, r, g, us, b, end, pg, Me0.At(ws, n, a, f, 4n, xs, len), le, low9, fl9),
    (Lo.local(ws, n, 1n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len), {==})))))}

def ends.back(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end),
  +fit: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}, +m4: Me0.Words(), +copy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m4, r, g, us)}), +low9: Sp.Le(Gv9.Lo(own9), b), +fl9: Gv9.Free(own9, b, n)) ->
  Ends(own9, p, k, Me0.Code.tidied(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])), Lm.St(m, r, g, us), fs, Goes(own9, p, n, f, b, Lm.St(m4, r, g, us), m4, fs)):
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])
  +ls = Me0.Ls(ws, a, f, xs)
  +res = Goes(own9, p, n, f, b, Lm.St(m4, r, g, us), m4, fs)
  ends.adr(own9, p, k, 6n+n, Me0.Code.back(n), ls, m, r, g, us, fs, b, res, Me0.At(ws, n, a, f, 4n, xs, len),
    ends.call(own9, p, k, Rt.Rt.copy(), [Rt.Plus(Rt.L(6n+n), Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Me0.Code.end(n), ws, a, f, xs, Lm.St(m, r, g, us), fs, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(m4, r, g, us), res,
      Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 6n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 2n+n), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}, Me0.past.exp(ls, 6n+n, n, b, fit, Me0.At(ws, n, a, f, 4n, xs, len)), Me0.At(ws, n, a, f, 0n, xs, len), Me0.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.end(own9, p, k, n, ws, len, a, f, w, j, at, b, m4, r, g, us, fs, end, pg, le, low9, fl9)))

def ends.none(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(own9, p, k, Me0.Code.tidied(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])), t, fs, Nt.Res.ret{Nt.Status.memory(), t}):
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])
  Inl{Co0.none.ends(own9, p, Me0.Ls(ws, a, f, xs), 6n+n, Nt.Status.memory(), Me0.Code.back(n), t, fs, Me0.At(ws, n, a, f, 4n, xs, len))}

def ends.short(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(own9, p, k, Me0.Code.saved(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.none{}])), t, fs, Nt.Res.ret{Nt.Status.memory(), t}):
  +xs = Me0.Locals(w, j, [Nt.Wd.none{}])
  Inl{Co0.none.ends(own9, p, Me0.Ls(ws, a, f, xs), 4n+n, Nt.Status.memory(), Me0.Code.save(n), t, fs, Me0.At(ws, n, a, f, 2n, xs, len))}

def tidy.exps(+own9: Gv9.Low, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fit: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool}) ->
  {Gv9.State.exps(own9, Lm.St(m, r, g, us), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]))) == Some{Me0.Tidy.words(at, n, j, a, Rs.Regs.full(r))} : Maybe<&2, Me0.Words()>}:
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}])
  +ls = Me0.Ls(ws, a, f, xs)
  Co.four(Nt.Wds.get(ls, 4n+n), Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wds.get(ls, n), Gv9.State.exp(own9, Lm.St(m, r, g, us), Rt.Reg(Nt.Reg.full()), ls), Nt.Wd.adr{at}, Nt.Wd.num{Nat.add(j, n)}, Nt.Wd.num{a}, Nt.Wd.adr{Rs.Regs.full(r)},
    Me0.At(ws, n, a, f, 2n, xs, len), Me0.all.exp(ls, 3n+n, n, j, fit, Me0.At(ws, n, a, f, 1n, xs, len)), Lo.local(ws, n, 0n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len), full.at(own9, m, r, g, us, ls))

def save.all(+own9: Gv9.Low, +p: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(Gv9.Lo(own9), at), +fr9: Gv9.Free(own9, at, n)) ->
  {Gv9.Ins.run(own9, 1n+p, Me0.Code.save(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs) == Gv9.Ins.run(own9, 1n+p, Me0.Code.watch(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}:
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Me0.Ls(ws, a, f, xs)
  %len : {Gv9.Ins.run(own9, 1n+p, Rt.Ins.save(_, Rt.L(4n+n), 0n, Me0.Code.watch(n)), ls, Lm.St(m, r, g, us), fs) == Gv9.Ins.run(own9, 1n+p, Me0.Code.watch(n), ls, Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}
  saves(own9, ws, p, 4n+n, 0n, Me0.Code.watch(n), ls, m, r, g, us, fs, at, end, pg, Me0.At(ws, n, a, f, 2n, xs, len), Lo.gets.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Sp.Le(Nat.add(_, at), end); le : Sp.Le(Nat.add(Nv.Wds.length(ws), at), end)), two, (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Gv9.Free(own9, at, _); fr9))

def ends.saved(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(Gv9.Lo(own9), at),
  +fit: {Nt.Nat.fits(Nat.add(n, at)) == True{} : Bool}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +copy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Me0.Rooted(ws, n, m, w, j, at), r, g, us)}), +v: Nt.Wd, +t: Nt.State, +res: Nt.Res,
  +tidy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.tidy()}, Me0.Tidy.words(at, n, j, a, Rs.Regs.full(r)), Lm.St(Me0.Rooted(ws, n, m, w, j, at), r, g, us), fs), Nt.Res.ret{v, t}), next: Ends(own9, p, k, Me0.Code.tidied(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, v])), t, fs, res), +fr9: Gv9.Free(own9, at, n)) ->
  Ends(own9, p, k, Me0.Code.saved(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs, res):
  +xs = Me0.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Me0.Ls(ws, a, f, xs)
  +m1 = Nt.Mem.put(ws, m, at)
  +rest = {ends.call(own9, p, k, Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Me0.Code.tidy(n), ws, a, f, xs, Lm.St(m1, r, g, us), fs, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(Me0.Rooted(ws, n, m, w, j, at), r, g, us), res,
      Cp.three(Nt.Wds.get(ls, 2n+n), Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 4n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}, Me0.At(ws, n, a, f, 0n, xs, len), Me0.past.exp(ls, 4n+n, n, at, fit, Me0.At(ws, n, a, f, 2n, xs, len)), Me0.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.call(own9, p, k, Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Me0.Code.tidied(n), ws, a, f, Me0.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]), Lm.St(Me0.Rooted(ws, n, m, w, j, at), r, g, us), fs, Me0.Tidy.words(at, n, j, a, Rs.Regs.full(r)), v, t, res,
        tidy.exps(own9, n, ws, len, a, f, w, j, at, Me0.Rooted(ws, n, m, w, j, at), r, g, us, fj), tidy, next)) : Ends(own9, p, k, Me0.Code.watch(n), ls, Lm.St(m1, r, g, us), fs, res)}
  ends.adr(own9, p, k, 4n+n, Me0.Code.save(n), ls, m, r, g, us, fs, at, res, Me0.At(ws, n, a, f, 2n, xs, len),
    Me0.ends.eq(p, k, Gv9.Ins.run(own9, 1n+p, Me0.Code.save(n), ls, Lm.St(m, r, g, us), fs), Gv9.Ins.run(own9, 1n+p, Me0.Code.watch(n), ls, Lm.St(m1, r, g, us), fs), res, save.all(own9, p, n, ws, len, a, f, w, j, at, m, r, g, us, fs, end, pg, le, two, fr9), rest))

def keep.exp(+own9: Gv9.Low, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +ls: Me0.Words(), +n: Nat, +w: Nat, +all: Nat, +x: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end),
  +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Me0.May()}, +marks: Me0.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +low9: Sp.Le(Gv9.Lo(own9), w), +wf9: Gv9.Free(own9, w, Rl.Watch.back())) -> {Gv9.State.exp(own9, Lm.St(m, r, g, us), Me0.Watch.most(n), ls) == Some{Nt.Wd.num{Me0.Keep(x, n, all)}} : Me0.May()}:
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
          load.exp(own9, m, pages, end, us, 959n, Nat.add(959n, w), x, pg, be, Me0.watch.adr(us, base, 959n, Nat.add(959n, w), {==}, end, c, be, eb), hq, K.le.trans(Gv9.Lo(own9), w, Nat.add(959n, w), low9, L.le.up(959n, w)), Gv9.cut(own9, w, Rl.Watch.back(), 959n, 1n, {==}, wf9))),
        load.exp(own9, m, pages, end, us, 0n, w, all, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), Me0.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), hall, low9, Gv9.cut(own9, w, Rl.Watch.back(), 0n, 1n, {==}, wf9)))

def ends.store(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ls: Me0.Words(), +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(Gv9.Lo(own9), w), +res: Nt.Res,
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : Me0.May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Me0.May()}, next: Ends(own9, p, k, Me0.Code.reserve(n), ls, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, res), +fr9: Gv9.Free(own9, w, 1n)) ->
  Ends(own9, p, k, Me0.Code.count(n), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx} nn:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      +s = Lm.St(m, rg, g, us)
      +t = Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us)
      +r2 = Gv9.Ins.run(own9, 1n+p, Me0.Code.reserve(n), ls, t, fs)
      Me0.ends.eq(p, k, Gv9.Ins.run(own9, 1n+p, Me0.Code.count(n), ls, s, fs), r2, res,
        D.adr.to(Nt.Wd.plus(Gv9.State.exp(own9, s, Rl.Watch.at(0n), ls), 0n), w, b => Nt.Res.word(Gv9.State.exp(own9, s, Rt.L(3n+n), ls), v => Nt.Res.state(Gv9.State.store(own9, s, b, v), s2 => Gv9.Ins.run(own9, 1n+p, Me0.Code.reserve(n), ls, s2, fs))), r2,
          (%Equal.sym(Me0.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}),
          D.word.to(Gv9.State.exp(own9, s, Rt.L(3n+n), ls), Nt.Wd.num{j}, v => Nt.Res.state(Gv9.State.store(own9, s, w, v), s2 => Gv9.Ins.run(own9, 1n+p, Me0.Code.reserve(n), ls, s2, fs)), r2, at,
            D.state.to(Gv9.State.store(own9, s, w, Nt.Wd.num{j}), t, s2 => Gv9.Ins.run(own9, 1n+p, Me0.Code.reserve(n), ls, s2, fs), r2, store(own9, m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two, fr9), {==}))), nn)

def ends.all(+own9: Gv9.Low, +p: Nat, +k: Nat, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(Gv9.Lo(own9), w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Me0.May()}, +marks: Me0.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +j: Nat, +ej: {Me0.Keep(x, n, all) == j : Nat}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +v: Nt.Wd, +t: Nt.State, +res: Nt.Res, +reserve: St.Later(p, k, Rv0.Reserve(own9, p, Nat.add(j, n), Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us, fs), Nt.Res.ret{v, t}), next: Ends(own9, p, k, Me0.Code.saved(n), Me0.Ls(ws, a, f, Me0.Locals(w, j, [v])), t, fs, res), +wf9: Gv9.Free(own9, w, Rl.Watch.back())) ->
  Ends(own9, p, k, Me0.Code.all(n), Me0.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs, res):
  +s = Lm.St(m, r, g, us)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Me0.Words()}
  +ls = Me0.Ls(ws, a, f, Me0.Locals(w, j, Nil{}))
  +at = {Me0.At(ws, n, a, f, 1n, Me0.Locals(w, j, Nil{}), len) : {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Me0.May()}}
  ends.let(own9, p, k, Rl.Watch.at(1n), Nt.Ins.let{Me0.Watch.most(n), Me0.Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, res, watch.exp(own9, m, r, g, us, Me0.Ls(ws, a, f, Nil{}), 1n, 1n+w, Me0.watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    ends.let(own9, p, k, Me0.Watch.most(n), Me0.Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, res, (%ej : {Gv9.State.exp(own9, s, Me0.Watch.most(n), Me0.Ls(ws, a, f, xs)) == Some{Nt.Wd.num{_}} : Me0.May()}; keep.exp(own9, m, r, g, us, Me0.Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn, two, wf9)),
      ends.store(own9, p, k, n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, res, Me0.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), at,
        ends.call(own9, p, k, Rt.Rt.reserve(), [Rt.Add(Rt.N(n), Rt.L(3n+n))], Me0.Code.saved(n), ws, a, f, Me0.Locals(w, j, Nil{}), Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, [Nt.Wd.num{Nat.add(j, n)}], v, t, res,
          Ps.one(Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wd.num{Nat.add(j, n)}, Me0.all.exp(ls, 3n+n, n, j, fj, at)), reserve, next), Gv9.cut(own9, w, Rl.Watch.back(), 0n, 1n, {==}, wf9))))
