# The code of a collector in a lane, up to its jump
# =================================================
#
# The lemmas of ../../../../Compiler/Runtime/proofs/lane_code.bend that speak of the run of the code, for the run up to the first jump (Leg.run of ../../../../Compiler/Native/proofs/leg.bend): Rt.collect goes back
# to the function that called it by its last instruction.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Select/impl.bend as Sel
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ../../../../Compiler/Runtime/proofs/gc_code.bend as Co
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../Compiler/Runtime/proofs/gc_pass.bend as Ps
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Select/proofs/leg_run.bend as Lr
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk

def none.ends(+p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, t: Nt.State, +fs: List<&2, Nt.Fun>, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) ->
  {Leg.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, t, fs) == Leg.done(v, t) : Nt.Res}:
  match t:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Lr.run.if(1n+p, True{}, Nt.Test.none{}, Rt.L(j), Sel.Exp.any(), Rt.Ret(v), d, ls, Nt.State{m, gs, pages, max, oks}, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.none{}, True{}, at, {==}))

def Ends(+p: Nat, +k: Nat, +c: Nt.Ins, +ls: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  St.Later(p, k, Leg.run(1n+p, c, ls, s, fs), res)

def ends.call(+p: Nat, +k: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +vs: Lc.Words(), +w: Nt.Wd, +t: Nt.State, +res: Nt.Res, +e: {Nt.State.exps(s, es, Lc.Ls(ws, a, f, xs)) == Some{vs} : Maybe<&2, Lc.Words()>},
  h: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{u}, vs, s, fs), Nt.Res.ret{w, t}), next: Ends(p, k, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), t, fs, res)) -> Ends(p, k, Nt.Ins.call{u, es, d}, Lc.Ls(ws, a, f, xs), s, fs, res):
  match h:
    case Inl{g}:
      Lc.ends.eq(p, k, Leg.run(1n+p, Nt.Ins.call{u, es, d}, Lc.Ls(ws, a, f, xs), s, fs), Leg.run(1n+p, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), t, fs), res, Lr.run.call(p, u, es, d, Lc.Ls(ws, a, f, xs), s, fs, vs, Nt.Res.ret{w, t}, e, g),
        (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : Ends(p, k, d, _, t, fs, res); next))
    case Inr{(g, lt)}:
      Inr{(Lr.run.call(p, u, es, d, Lc.Ls(ws, a, f, xs), s, fs, vs, Nt.Res.more{}, e, g), lt)}

def let.step(+p: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Lc.May()}) -> {Leg.run(1n+p, Nt.Ins.let{e, d}, ls, s, fs) == Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  D.word.to(Nt.State.exp(s, e, ls), w, v => Leg.run(1n+p, d, Nt.Wds.snoc(ls, v), s, fs), Leg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h, {==})

def ends.let(+p: Nat, +k: Nat, +x: Nt.Exp, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +res: Nt.Res, +e: {Nt.State.exp(s, x, Lc.Ls(ws, a, f, xs)) == Some{w} : Lc.May()}, next: Ends(p, k, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs, res)) ->
  Ends(p, k, Nt.Ins.let{x, d}, Lc.Ls(ws, a, f, xs), s, fs, res):
  Lc.ends.eq(p, k, Leg.run(1n+p, Nt.Ins.let{x, d}, Lc.Ls(ws, a, f, xs), s, fs), Leg.run(1n+p, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), s, fs), res, let.step(p, x, d, Lc.Ls(ws, a, f, xs), s, fs, w, e),
    (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : Ends(p, k, d, _, s, fs, res); next))

def ends.adr(+p: Nat, +k: Nat, +i: Nat, +d: Nt.Ins, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +b: Nat, +res: Nt.Res, +e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{b}} : Lc.May()}, next: Ends(p, k, d, ls, Lm.St(m, r, g, us), fs, res)) ->
  Ends(p, k, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} nn:
      +s = Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, end, nx}, g, us)
      Lc.ends.eq(p, k, Leg.run(1n+p, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, s, fs), Leg.run(1n+p, d, ls, s, fs), res,
        Lr.run.if(1n+p, False{}, Nt.Test.none{}, Rt.L(i), Sel.Exp.any(), Rt.Ret(Nt.Status.memory()), d, ls, s, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, i), Nt.Wd.adr{b}, False{}, e, {==})), nn)

def saves(vs: Lc.Words(), +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: Lc.Words(), +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Lc.May()}, h: Lo.Gets(ls, i, vs), +le: Sp.Le(Nat.add(Nv.Wds.length(vs), Nat.add(i, a)), end), +two: Sp.Le(2n, a)) ->
  {Leg.run(1n+q, Rt.Ins.save(Nv.Wds.length(vs), Rt.L(j), i, c), ls, Lm.St(m, r, g, us), fs) == Leg.run(1n+q, c, ls, Lm.St(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g, us), fs) : Nt.Res}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{e, t}:
      +n = Nv.Wds.length(rest)
      +b = Nat.add(i, a)
      +d = Rt.Ins.save(n, Rt.L(j), 1n+i, c)
      +m2 = Nt.Wds.set(m, b, w)
      +res = Leg.run(1n+q, c, ls, Lm.St(Nt.Mem.put(rest, m2, 1n+b), r, g, us), fs)
      D.adr.to(Nt.Wd.plus(Nt.Wds.get(ls, j), i), b, b0 => Nt.Res.word(Nt.Wds.get(ls, i), w0 => Nt.Res.state(Nt.State.store(Lm.St(m, r, g, us), b0, w0), s2 => Leg.run(1n+q, d, ls, s2, fs))), res,
        (%Equal.sym(Lc.May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.Wds.get(ls, j), i) == Some{b} : Maybe<&2, Nat>}),
        D.word.to(Nt.Wds.get(ls, i), w, w0 => Nt.Res.state(Nt.State.store(Lm.St(m, r, g, us), b, w0), s2 => Leg.run(1n+q, d, ls, s2, fs)), res, e,
          D.state.to(Nt.State.store(Lm.St(m, r, g, us), b, w), Lm.St(m2, r, g, us), s2 => Leg.run(1n+q, d, ls, s2, fs), res, Lc.store(m, r, g, us, end, b, w, pg, L.le.skip(1n, n, b, end, le), K.le.trans(2n, a, b, two, L.le.up(i, a))),
            saves(rest, q, j, 1n+i, c, ls, m2, r, g, us, fs, a, end, pg, at, t, L.le.slide(1n, n, b, end, le), two))))

def Goes(+p: Nat, +n: Nat, +f: Nt.Fn, +b: Nat, +s: Nt.State, +m: Lc.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Leg.goto(p, Nt.Wd.hdr{0n, f}, Hp.Mem.words(n, m, b), s)

def ends.end(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end)) ->
  Ends(p, k, Lc.Code.end(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])), Lm.St(m, r, g, us), fs, Goes(p, n, f, b, Lm.St(m, r, g, us), m, fs)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])
  +ls = Lc.Ls(ws, a, f, xs)
  +s = Lm.St(m, r, g, us)
  Inl{Lr.run.goto(p, Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(6n+n), 0n), ls, s, fs, Hp.Mem.words(n, m, b), Nt.Wd.hdr{0n, f}, Lc.loads(n, 6n+n, 0n, ls, m, r, g, us, b, end, pg, Lc.At(ws, n, a, f, 4n, xs, len), le), Lo.local(ws, n, 1n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len))}

def ends.back(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end),
  +fit: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}, +m4: Lc.Words(), +copy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m4, r, g, us)})) ->
  Ends(p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])), Lm.St(m, r, g, us), fs, Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])
  +ls = Lc.Ls(ws, a, f, xs)
  +res = Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)
  ends.adr(p, k, 6n+n, Lc.Code.back(n), ls, m, r, g, us, fs, b, res, Lc.At(ws, n, a, f, 4n, xs, len),
    ends.call(p, k, Rt.Rt.copy(), [Rt.Plus(Rt.L(6n+n), Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Lc.Code.end(n), ws, a, f, xs, Lm.St(m, r, g, us), fs, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(m4, r, g, us), res,
      Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 6n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 2n+n), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}, Lc.past.exp(ls, 6n+n, n, b, fit, Lc.At(ws, n, a, f, 4n, xs, len)), Lc.At(ws, n, a, f, 0n, xs, len), Lc.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.end(p, k, n, ws, len, a, f, w, j, at, b, m4, r, g, us, fs, end, pg, le)))

def ends.none(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])), t, fs, Leg.done(Nt.Status.memory(), t)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])
  Inl{none.ends(p, Lc.Ls(ws, a, f, xs), 6n+n, Nt.Status.memory(), Lc.Code.back(n), t, fs, Lc.At(ws, n, a, f, 4n, xs, len))}

def ends.short(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.none{}])), t, fs, Leg.done(Nt.Status.memory(), t)):
  +xs = Lc.Locals(w, j, [Nt.Wd.none{}])
  Inl{none.ends(p, Lc.Ls(ws, a, f, xs), 4n+n, Nt.Status.memory(), Lc.Code.save(n), t, fs, Lc.At(ws, n, a, f, 2n, xs, len))}

def save.all(+p: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at)) ->
  {Leg.run(1n+p, Lc.Code.save(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs) == Leg.run(1n+p, Lc.Code.watch(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}:
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Lc.Ls(ws, a, f, xs)
  %len : {Leg.run(1n+p, Rt.Ins.save(_, Rt.L(4n+n), 0n, Lc.Code.watch(n)), ls, Lm.St(m, r, g, us), fs) == Leg.run(1n+p, Lc.Code.watch(n), ls, Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}
  saves(ws, p, 4n+n, 0n, Lc.Code.watch(n), ls, m, r, g, us, fs, at, end, pg, Lc.At(ws, n, a, f, 2n, xs, len), Lo.gets.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Sp.Le(Nat.add(_, at), end); le : Sp.Le(Nat.add(Nv.Wds.length(ws), at), end)), two)

def ends.saved(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at),
  +fit: {Nt.Nat.fits(Nat.add(n, at)) == True{} : Bool}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +copy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us)}), +v: Nt.Wd, +t: Nt.State, +res: Nt.Res,
  +tidy: St.Later(p, k, Sp.Fn.run(p, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(at, n, j, a, Rs.Regs.full(r)), Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), fs), Nt.Res.ret{v, t}), next: Ends(p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, v])), t, fs, res)) ->
  Ends(p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs, res):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Lc.Ls(ws, a, f, xs)
  +m1 = Nt.Mem.put(ws, m, at)
  +rest = {ends.call(p, k, Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Lc.Code.tidy(n), ws, a, f, xs, Lm.St(m1, r, g, us), fs, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), res,
      Cp.three(Nt.Wds.get(ls, 2n+n), Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 4n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}, Lc.At(ws, n, a, f, 0n, xs, len), Lc.past.exp(ls, 4n+n, n, at, fit, Lc.At(ws, n, a, f, 2n, xs, len)), Lc.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.call(p, k, Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Lc.Code.tidied(n), ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]), Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), fs, Lc.Tidy.words(at, n, j, a, Rs.Regs.full(r)), v, t, res,
        Lc.tidy.exps(n, ws, len, a, f, w, j, at, Lc.Rooted(ws, n, m, w, j, at), r, g, us, fj), tidy, next)) : Ends(p, k, Lc.Code.watch(n), ls, Lm.St(m1, r, g, us), fs, res)}
  ends.adr(p, k, 4n+n, Lc.Code.save(n), ls, m, r, g, us, fs, at, res, Lc.At(ws, n, a, f, 2n, xs, len),
    Lc.ends.eq(p, k, Leg.run(1n+p, Lc.Code.save(n), ls, Lm.St(m, r, g, us), fs), Leg.run(1n+p, Lc.Code.watch(n), ls, Lm.St(m1, r, g, us), fs), res, save.all(p, n, ws, len, a, f, w, j, at, m, r, g, us, fs, end, pg, le, two), rest))

def ends.store(+p: Nat, +k: Nat, +n: Nat, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(2n, w), +res: Nt.Res,
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : Lc.May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}, next: Ends(p, k, Lc.Code.reserve(n), ls, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, res)) ->
  Ends(p, k, Lc.Code.count(n), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx} nn:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      +s = Lm.St(m, rg, g, us)
      +t = Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us)
      +r2 = Leg.run(1n+p, Lc.Code.reserve(n), ls, t, fs)
      Lc.ends.eq(p, k, Leg.run(1n+p, Lc.Code.count(n), ls, s, fs), r2, res,
        D.adr.to(Nt.Wd.plus(Nt.State.exp(s, Rl.Watch.at(0n), ls), 0n), w, b => Nt.Res.word(Nt.State.exp(s, Rt.L(3n+n), ls), v => Nt.Res.state(Nt.State.store(s, b, v), s2 => Leg.run(1n+p, Lc.Code.reserve(n), ls, s2, fs))), r2,
          (%Equal.sym(Lc.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}),
          D.word.to(Nt.State.exp(s, Rt.L(3n+n), ls), Nt.Wd.num{j}, v => Nt.Res.state(Nt.State.store(s, w, v), s2 => Leg.run(1n+p, Lc.Code.reserve(n), ls, s2, fs)), r2, at,
            D.state.to(Nt.State.store(s, w, Nt.Wd.num{j}), t, s2 => Leg.run(1n+p, Lc.Code.reserve(n), ls, s2, fs), r2, Lc.store(m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two), {==}))), nn)

def ends.all(+p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(2n, w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Lc.May()}, +marks: Lc.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +j: Nat, +ej: {Lc.Keep(x, n, all) == j : Nat}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +v: Nt.Wd, +t: Nt.State, +res: Nt.Res, +reserve: St.Later(p, k, Rv.Reserve(p, Nat.add(j, n), Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us, fs), Nt.Res.ret{v, t}), next: Ends(p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [v])), t, fs, res)) ->
  Ends(p, k, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs, res):
  +s = Lm.St(m, r, g, us)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Lc.Words()}
  +ls = Lc.Ls(ws, a, f, Lc.Locals(w, j, Nil{}))
  +at = {Lc.At(ws, n, a, f, 1n, Lc.Locals(w, j, Nil{}), len) : {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}}
  ends.let(p, k, Rl.Watch.at(1n), Nt.Ins.let{Lc.Watch.most(n), Lc.Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, res, Lc.watch.exp(m, r, g, us, Lc.Ls(ws, a, f, Nil{}), 1n, 1n+w, Lc.watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    ends.let(p, k, Lc.Watch.most(n), Lc.Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, res, (%ej : {Nt.State.exp(s, Lc.Watch.most(n), Lc.Ls(ws, a, f, xs)) == Some{Nt.Wd.num{_}} : Lc.May()}; Lc.keep.exp(m, r, g, us, Lc.Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn)),
      ends.store(p, k, n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, res, Lc.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), at,
        ends.call(p, k, Rt.Rt.reserve(), [Rt.Add(Rt.N(n), Rt.L(3n+n))], Lc.Code.saved(n), ws, a, f, Lc.Locals(w, j, Nil{}), Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, [Nt.Wd.num{Nat.add(j, n)}], v, t, res,
          Ps.one(Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wd.num{Nat.add(j, n)}, Lc.all.exp(ls, 3n+n, n, j, fj, at)), reserve, next))))

# With no steps left
# ------------------

def zero.store(+n: Nat, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(2n, w),
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : Lc.May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}) -> {Nt.Ins.run(0n, Lc.Code.count(n), ls, Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx}:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      Rk.run.store(0n, Rl.Watch.at(0n), 0n, Rt.L(3n+n), Lc.Code.reserve(n), ls, Lm.St(m, rg, g, us), fs, w, Nt.Wd.num{j}, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us),
        (%Equal.sym(Lc.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}), at, Lc.store(m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two))

def zero.let(+e: Nt.Exp, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +h: {Nt.State.exp(s, e, Lc.Ls(ws, a, f, xs)) == Some{w} : Lc.May()}, next: {Nt.Ins.run(0n, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Nt.Ins.run(0n, Nt.Ins.let{e, d}, Lc.Ls(ws, a, f, xs), s, fs) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(0n, Nt.Ins.let{e, d}, Lc.Ls(ws, a, f, xs), s, fs), Nt.Ins.run(0n, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), s, fs), Nt.Res.more{}, Sr.run.let(0n, e, d, Lc.Ls(ws, a, f, xs), s, fs, w, h),
    (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : {Nt.Ins.run(0n, d, _, s, fs) == Nt.Res.more{} : Nt.Res}; next))

def zero(+n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(2n, w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Lc.May()}, +marks: Lc.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x))) ->
  {Nt.Ins.run(0n, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  +s = Lm.St(m, r, g, us)
  +j = Lc.Keep(x, n, all)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Lc.Words()}
  +ls = Lc.Ls(ws, a, f, Lc.Locals(w, j, Nil{}))
  zero.let(Rl.Watch.at(1n), Nt.Ins.let{Lc.Watch.most(n), Lc.Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, Lc.watch.exp(m, r, g, us, Lc.Ls(ws, a, f, Nil{}), 1n, 1n+w, Lc.watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    zero.let(Lc.Watch.most(n), Lc.Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, Lc.keep.exp(m, r, g, us, Lc.Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn),
      zero.store(n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, Lc.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), Lc.At(ws, n, a, f, 1n, Lc.Locals(w, j, Nil{}), len))))
