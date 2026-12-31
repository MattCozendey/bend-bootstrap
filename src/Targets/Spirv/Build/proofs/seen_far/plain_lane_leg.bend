# lane_leg.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ./plain_leg_run.bend as Lr0
import ../../../../../Compiler/Runtime/proofs/gc_code.bend as Co
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sel
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ./plain_lane_code.bend as Lc0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../lane_leg.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ./plain_lane_reserve.bend as Rv0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_pass.bend as Ps
import ./plain_rt_kit.bend as Rk0
import ./plain_sim_run.bend as Sr0

def none.ends(+own9: Gv9.Wide, +p: Nat, +ls: List<&2, Nt.Wd>, +j: Nat, +v: Nt.Wd, +d: Nt.Ins, t: Nt.State, +fs: List<&2, Nt.Fun>, +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.none{}} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Leg.run(own9, 1n+p, Rt.If1(Nt.Test.none{}, Rt.L(j), Rt.Ret(v), d), ls, t, fs) == Leg.done(v, t) : Nt.Res}:
  match t:
    case Nt.State{+m, +gs, +pages, +max, +oks}:
      Lr0.run.if(own9, 1n+p, True{}, Nt.Test.none{}, Rt.L(j), Sel.Exp.any(), Rt.Ret(v), d, ls, Nt.State{m, gs, pages, max, oks}, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, j), Nt.Wd.none{}, True{}, at, {==}))

def Ends(+own9: Gv9.Wide, +p: Nat, +k: Nat, +c: Nt.Ins, +ls: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +res: Nt.Res) -> Data:
  St.Later(p, k, Gv9.Leg.run(own9, 1n+p, c, ls, s, fs), res)

def ends.call(+own9: Gv9.Wide, +p: Nat, +k: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +vs: Lc.Words(), +w: Nt.Wd, +t: Nt.State, +res: Nt.Res, +e: {Gv9.State.exps(own9, s, es, Lc.Ls(ws, a, f, xs)) == Some{vs} : Maybe<&2, Lc.Words()>},
  h: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{u}, vs, s, fs), Nt.Res.ret{w, t}), next: Ends(own9, p, k, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), t, fs, res)) -> Ends(own9, p, k, Nt.Ins.call{u, es, d}, Lc.Ls(ws, a, f, xs), s, fs, res):
  match h:
    case Inl{g}:
      Lc.ends.eq(p, k, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, Lc.Ls(ws, a, f, xs), s, fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), t, fs), res, Lr0.run.call(own9, p, u, es, d, Lc.Ls(ws, a, f, xs), s, fs, vs, Nt.Res.ret{w, t}, e, g),
        (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : Ends(own9, p, k, d, _, t, fs, res); next))
    case Inr{(g, lt)}:
      Inr{(Lr0.run.call(own9, p, u, es, d, Lc.Ls(ws, a, f, xs), s, fs, vs, Nt.Res.more{}, e, g), lt)}

def let.step(+own9: Gv9.Wide, +p: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Lc.May()}) -> {Gv9.Leg.run(own9, 1n+p, Nt.Ins.let{e, d}, ls, s, fs) == Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  D.word.to(Gv9.State.exp(own9, s, e, ls), w, v => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), s, fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h, {==})

def ends.let(+own9: Gv9.Wide, +p: Nat, +k: Nat, +x: Nt.Exp, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +res: Nt.Res, +e: {Gv9.State.exp(own9, s, x, Lc.Ls(ws, a, f, xs)) == Some{w} : Lc.May()}, next: Ends(own9, p, k, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs, res)) ->
  Ends(own9, p, k, Nt.Ins.let{x, d}, Lc.Ls(ws, a, f, xs), s, fs, res):
  Lc.ends.eq(p, k, Gv9.Leg.run(own9, 1n+p, Nt.Ins.let{x, d}, Lc.Ls(ws, a, f, xs), s, fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), s, fs), res, let.step(own9, p, x, d, Lc.Ls(ws, a, f, xs), s, fs, w, e),
    (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : Ends(own9, p, k, d, _, s, fs, res); next))

def ends.adr(+own9: Gv9.Wide, +p: Nat, +k: Nat, +i: Nat, +d: Nt.Ins, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +b: Nat, +res: Nt.Res, +e: {Nt.Wds.get(ls, i) == Some{Nt.Wd.adr{b}} : Lc.May()}, next: Ends(own9, p, k, d, ls, Lm.St(m, r, g, us), fs, res)) ->
  Ends(own9, p, k, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +nx} nn:
      +s = Lm.St(m, Sp.Regs{hp, lim, from, to, top, full, end, nx}, g, us)
      Lc.ends.eq(p, k, Gv9.Leg.run(own9, 1n+p, Rt.If1(Nt.Test.none{}, Rt.L(i), Rt.Ret(Nt.Status.memory()), d), ls, s, fs), Gv9.Leg.run(own9, 1n+p, d, ls, s, fs), res,
        Lr0.run.if(own9, 1n+p, False{}, Nt.Test.none{}, Rt.L(i), Sel.Exp.any(), Rt.Ret(Nt.Status.memory()), d, ls, s, fs, Co.test.get(Nt.Test.none{}, Nt.Wds.get(ls, i), Nt.Wd.adr{b}, False{}, e, {==})), nn)

def saves(+own9: Gv9.Wide, vs: Lc.Words(), +q: Nat, +j: Nat, +i: Nat, +c: Nt.Ins, +ls: Lc.Words(), +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +a: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat},
  +at: {Nt.Wds.get(ls, j) == Some{Nt.Wd.adr{a}} : Lc.May()}, h: Lo.Gets(ls, i, vs), +le: Sp.Le(Nat.add(Nv.Wds.length(vs), Nat.add(i, a)), end), +two: Sp.Le(Gv9.Lo(own9), a), +fr9: Gv9.Free(own9, Nat.add(i, a), Nv.Wds.length(vs))) ->
  {Gv9.Leg.run(own9, 1n+q, Rt.Ins.save(Nv.Wds.length(vs), Rt.L(j), i, c), ls, Lm.St(m, r, g, us), fs) == Gv9.Leg.run(own9, 1n+q, c, ls, Lm.St(Nt.Mem.put(vs, m, Nat.add(i, a)), r, g, us), fs) : Nt.Res}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{+w, +rest} Tuple{e, t}:
      +n = Nv.Wds.length(rest)
      +b = Nat.add(i, a)
      +d = Rt.Ins.save(n, Rt.L(j), 1n+i, c)
      +m2 = Nt.Wds.set(m, b, w)
      +res = Gv9.Leg.run(own9, 1n+q, c, ls, Lm.St(Nt.Mem.put(rest, m2, 1n+b), r, g, us), fs)
      D.adr.to(Nt.Wd.plus(Nt.Wds.get(ls, j), i), b, b0 => Nt.Res.word(Nt.Wds.get(ls, i), w0 => Nt.Res.state(Gv9.State.store(own9, Lm.St(m, r, g, us), b0, w0), s2 => Gv9.Leg.run(own9, 1n+q, d, ls, s2, fs))), res,
        (%Equal.sym(Lc.May(), Nt.Wds.get(ls, j), Some{Nt.Wd.adr{a}}, at) : {Nt.Wd.plus(_, i) == Some{b} : Maybe<&2, Nat>}; {==} : {Nt.Wd.plus(Nt.Wds.get(ls, j), i) == Some{b} : Maybe<&2, Nat>}),
        D.word.to(Nt.Wds.get(ls, i), w, w0 => Nt.Res.state(Gv9.State.store(own9, Lm.St(m, r, g, us), b, w0), s2 => Gv9.Leg.run(own9, 1n+q, d, ls, s2, fs)), res, e,
          D.state.to(Gv9.State.store(own9, Lm.St(m, r, g, us), b, w), Lm.St(m2, r, g, us), s2 => Gv9.Leg.run(own9, 1n+q, d, ls, s2, fs), res, Lc0.store(own9, m, r, g, us, end, b, w, pg, L.le.skip(1n, n, b, end, le), K.le.trans(Gv9.Lo(own9), a, b, two, L.le.up(i, a)), Gv9.cut(own9, Nat.add(i, a), 1n+n, 0n, 1n, K.le.of_zero(n), fr9)),
            saves(own9, rest, q, j, 1n+i, c, ls, m2, r, g, us, fs, a, end, pg, at, t, L.le.slide(1n, n, b, end, le), two, Gv9.cut(own9, Nat.add(i, a), 1n+n, 1n, n, K.le.refl(1n+n), fr9)))))

def ends.end(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end), +low9: Sp.Le(Gv9.Lo(own9), b), +hi9: Sp.Le(Nat.add(n, b), Gv9.Hi(own9))) ->
  Ends(own9, p, k, Lc.Code.end(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])), Lm.St(m, r, g, us), fs, Me0.Goes(p, n, f, b, Lm.St(m, r, g, us), m, fs)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}, Nt.Wd.num{0n}])
  +ls = Lc.Ls(ws, a, f, xs)
  +s = Lm.St(m, r, g, us)
  Inl{Lr0.run.goto(own9, p, Rt.L(1n+n), Rt.Exp.loads(n, Rt.L(6n+n), 0n), ls, s, fs, Hp.Mem.words(n, m, b), Nt.Wd.hdr{0n, f}, Lc0.loads(own9, n, 6n+n, 0n, ls, m, r, g, us, b, end, pg, Lc.At(ws, n, a, f, 4n, xs, len), le, low9, hi9), Lo.local(ws, n, 1n, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}, len))}

def ends.back(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +b: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, b), end),
  +fit: {Nt.Nat.fits(Nat.add(n, b)) == True{} : Bool}, +m4: Lc.Words(), +copy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m4, r, g, us)}), +low9: Sp.Le(Gv9.Lo(own9), b), +hi9: Sp.Le(Nat.add(n, b), Gv9.Hi(own9))) ->
  Ends(own9, p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])), Lm.St(m, r, g, us), fs, Me0.Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.adr{b}])
  +ls = Lc.Ls(ws, a, f, xs)
  +res = Me0.Goes(p, n, f, b, Lm.St(m4, r, g, us), m4, fs)
  ends.adr(own9, p, k, 6n+n, Lc.Code.back(n), ls, m, r, g, us, fs, b, res, Lc.At(ws, n, a, f, 4n, xs, len),
    ends.call(own9, p, k, Rt.Rt.copy(), [Rt.Plus(Rt.L(6n+n), Rt.N(n)), Rt.L(2n+n), Rt.L(3n+n)], Lc.Code.end(n), ws, a, f, xs, Lm.St(m, r, g, us), fs, [Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(m4, r, g, us), res,
      Cp.three(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 6n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 2n+n), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{Nat.add(n, b)}, Nt.Wd.adr{1n+w}, Nt.Wd.num{j}, Lc.past.exp(ls, 6n+n, n, b, fit, Lc.At(ws, n, a, f, 4n, xs, len)), Lc.At(ws, n, a, f, 0n, xs, len), Lc.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.end(own9, p, k, n, ws, len, a, f, w, j, at, b, m4, r, g, us, fs, end, pg, le, low9, hi9)))

def ends.none(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(own9, p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])), t, fs, Leg.done(Nt.Status.memory(), t)):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, Nt.Wd.none{}])
  Inl{none.ends(own9, p, Lc.Ls(ws, a, f, xs), 6n+n, Nt.Status.memory(), Lc.Code.back(n), t, fs, Lc.At(ws, n, a, f, 4n, xs, len))}

def ends.short(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +t: Nt.State, +fs: List<&2, Nt.Fun>) ->
  Ends(own9, p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.none{}])), t, fs, Leg.done(Nt.Status.memory(), t)):
  +xs = Lc.Locals(w, j, [Nt.Wd.none{}])
  Inl{none.ends(own9, p, Lc.Ls(ws, a, f, xs), 4n+n, Nt.Status.memory(), Lc.Code.save(n), t, fs, Lc.At(ws, n, a, f, 2n, xs, len))}

def save.all(+own9: Gv9.Wide, +p: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(Gv9.Lo(own9), at), +fr9: Gv9.Free(own9, at, n)) ->
  {Gv9.Leg.run(own9, 1n+p, Lc.Code.save(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs) == Gv9.Leg.run(own9, 1n+p, Lc.Code.watch(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}:
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Lc.Ls(ws, a, f, xs)
  %len : {Gv9.Leg.run(own9, 1n+p, Rt.Ins.save(_, Rt.L(4n+n), 0n, Lc.Code.watch(n)), ls, Lm.St(m, r, g, us), fs) == Gv9.Leg.run(own9, 1n+p, Lc.Code.watch(n), ls, Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs) : Nt.Res}
  saves(own9, ws, p, 4n+n, 0n, Lc.Code.watch(n), ls, m, r, g, us, fs, at, end, pg, Lc.At(ws, n, a, f, 2n, xs, len), Lo.gets.app(ws, Con{Nt.Wd.num{a}, Con{Nt.Wd.hdr{0n, f}, xs}}), (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Sp.Le(Nat.add(_, at), end); le : Sp.Le(Nat.add(Nv.Wds.length(ws), at), end)), two, (%Equal.sym(Nat, Nv.Wds.length(ws), n, len) : Gv9.Free(own9, at, _); fr9))

def ends.saved(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +j: Nat, +at: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(Gv9.Lo(own9), at),
  +fit: {Nt.Nat.fits(Nat.add(n, at)) == True{} : Bool}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +copy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Lm.St(Nt.Mem.put(ws, m, at), r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us)}), +v: Nt.Wd, +t: Nt.State, +res: Nt.Res,
  +tidy: St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(at, n, j, a, Rs.Regs.full(r)), Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), fs), Nt.Res.ret{v, t}), next: Ends(own9, p, k, Lc.Code.tidied(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}, v])), t, fs, res), +fr9: Gv9.Free(own9, at, n)) ->
  Ends(own9, p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}])), Lm.St(m, r, g, us), fs, res):
  +xs = Lc.Locals(w, j, [Nt.Wd.adr{at}])
  +ls = Lc.Ls(ws, a, f, xs)
  +m1 = Nt.Mem.put(ws, m, at)
  +rest = {ends.call(own9, p, k, Rt.Rt.copy(), [Rt.L(2n+n), Rt.Plus(Rt.L(4n+n), Rt.N(n)), Rt.L(3n+n)], Lc.Code.tidy(n), ws, a, f, xs, Lm.St(m1, r, g, us), fs, [Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}], Nt.Wd.num{0n}, Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), res,
      Cp.three(Nt.Wds.get(ls, 2n+n), Nt.Exp.op.run(Nt.Op.plus{}, Nt.Wds.get(ls, 4n+n), Some{Nt.Wd.num{n}}), Nt.Wds.get(ls, 3n+n), Nt.Wd.adr{1n+w}, Nt.Wd.adr{Nat.add(n, at)}, Nt.Wd.num{j}, Lc.At(ws, n, a, f, 0n, xs, len), Lc.past.exp(ls, 4n+n, n, at, fit, Lc.At(ws, n, a, f, 2n, xs, len)), Lc.At(ws, n, a, f, 1n, xs, len)),
      copy, ends.call(own9, p, k, Rt.Rt.tidy(), [Rt.L(4n+n), Rt.Add(Rt.N(n), Rt.L(3n+n)), Rt.L(n), Rt.Reg(Nt.Reg.full())], Lc.Code.tidied(n), ws, a, f, Lc.Locals(w, j, [Nt.Wd.adr{at}, Nt.Wd.num{0n}]), Lm.St(Lc.Rooted(ws, n, m, w, j, at), r, g, us), fs, Lc.Tidy.words(at, n, j, a, Rs.Regs.full(r)), v, t, res,
        Lc0.tidy.exps(own9, n, ws, len, a, f, w, j, at, Lc.Rooted(ws, n, m, w, j, at), r, g, us, fj), tidy, next)) : Ends(own9, p, k, Lc.Code.watch(n), ls, Lm.St(m1, r, g, us), fs, res)}
  ends.adr(own9, p, k, 4n+n, Lc.Code.save(n), ls, m, r, g, us, fs, at, res, Lc.At(ws, n, a, f, 2n, xs, len),
    Lc.ends.eq(p, k, Gv9.Leg.run(own9, 1n+p, Lc.Code.save(n), ls, Lm.St(m, r, g, us), fs), Gv9.Leg.run(own9, 1n+p, Lc.Code.watch(n), ls, Lm.St(m1, r, g, us), fs), res, save.all(own9, p, n, ws, len, a, f, w, j, at, m, r, g, us, fs, end, pg, le, two, fr9), rest))

def ends.store(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(Gv9.Lo(own9), w), +res: Nt.Res,
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : Lc.May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}, next: Ends(own9, p, k, Lc.Code.reserve(n), ls, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, res), +fr9: Gv9.Free(own9, w, 1n)) ->
  Ends(own9, p, k, Lc.Code.count(n), ls, Lm.St(m, r, g, us), fs, res):
  match r next:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx} nn:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      +s = Lm.St(m, rg, g, us)
      +t = Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us)
      +r2 = Gv9.Leg.run(own9, 1n+p, Lc.Code.reserve(n), ls, t, fs)
      Lc.ends.eq(p, k, Gv9.Leg.run(own9, 1n+p, Lc.Code.count(n), ls, s, fs), r2, res,
        D.adr.to(Nt.Wd.plus(Gv9.State.exp(own9, s, Rl.Watch.at(0n), ls), 0n), w, b => Nt.Res.word(Gv9.State.exp(own9, s, Rt.L(3n+n), ls), v => Nt.Res.state(Gv9.State.store(own9, s, b, v), s2 => Gv9.Leg.run(own9, 1n+p, Lc.Code.reserve(n), ls, s2, fs))), r2,
          (%Equal.sym(Lc.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}),
          D.word.to(Gv9.State.exp(own9, s, Rt.L(3n+n), ls), Nt.Wd.num{j}, v => Nt.Res.state(Gv9.State.store(own9, s, w, v), s2 => Gv9.Leg.run(own9, 1n+p, Lc.Code.reserve(n), ls, s2, fs)), r2, at,
            D.state.to(Gv9.State.store(own9, s, w, Nt.Wd.num{j}), t, s2 => Gv9.Leg.run(own9, 1n+p, Lc.Code.reserve(n), ls, s2, fs), r2, Lc0.store(own9, m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two, fr9), {==}))), nn)

def ends.all(+own9: Gv9.Wide, +p: Nat, +k: Nat, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(Gv9.Lo(own9), w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Lc.May()}, +marks: Lc.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +j: Nat, +ej: {Lc.Keep(x, n, all) == j : Nat}, +fj: {Nt.Nat.fits(Nat.add(j, n)) == True{} : Bool},
  +v: Nt.Wd, +t: Nt.State, +res: Nt.Res, +reserve: St.Later(p, k, Rv0.Reserve(own9, p, Nat.add(j, n), Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us, fs), Nt.Res.ret{v, t}), next: Ends(own9, p, k, Lc.Code.saved(n), Lc.Ls(ws, a, f, Lc.Locals(w, j, [v])), t, fs, res), +fr9: Gv9.Free(own9, w, 1n), +hb9: Sp.Le(Nat.add(Rl.Watch.back(), w), Gv9.Hi(own9))) ->
  Ends(own9, p, k, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs, res):
  +s = Lm.St(m, r, g, us)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Lc.Words()}
  +ls = Lc.Ls(ws, a, f, Lc.Locals(w, j, Nil{}))
  +at = {Lc.At(ws, n, a, f, 1n, Lc.Locals(w, j, Nil{}), len) : {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}}
  ends.let(own9, p, k, Rl.Watch.at(1n), Nt.Ins.let{Lc.Watch.most(n), Lc.Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, res, Lc0.watch.exp(own9, m, r, g, us, Lc.Ls(ws, a, f, Nil{}), 1n, 1n+w, Lc.watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    ends.let(own9, p, k, Lc.Watch.most(n), Lc.Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, res, (%ej : {Gv9.State.exp(own9, s, Lc.Watch.most(n), Lc.Ls(ws, a, f, xs)) == Some{Nt.Wd.num{_}} : Lc.May()}; Lc0.keep.exp(own9, m, r, g, us, Lc.Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn, two, hb9)),
      ends.store(own9, p, k, n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, res, Lc.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), at,
        ends.call(own9, p, k, Rt.Rt.reserve(), [Rt.Add(Rt.N(n), Rt.L(3n+n))], Lc.Code.saved(n), ws, a, f, Lc.Locals(w, j, Nil{}), Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), r, g, us), fs, [Nt.Wd.num{Nat.add(j, n)}], v, t, res,
          Ps.one(Nt.Exp.op.run(Nt.Op.add{}, Some{Nt.Wd.num{n}}, Nt.Wds.get(ls, 3n+n)), Nt.Wd.num{Nat.add(j, n)}, Lc.all.exp(ls, 3n+n, n, j, fj, at)), reserve, next), fr9)))

def zero.store(+own9: Gv9.Wide, +n: Nat, +ls: Lc.Words(), +m: Lc.Words(), r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +j: Nat, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +le: Sp.Le(1n+w, end), +two: Sp.Le(Gv9.Lo(own9), w),
  +e: {Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}) == Some{Nt.Wd.adr{w}} : Lc.May()}, +at: {Nt.Wds.get(ls, 3n+n) == Some{Nt.Wd.num{j}} : Lc.May()}, +fr9: Gv9.Free(own9, w, 1n)) -> {Gv9.Ins.run(own9, 0n, Lc.Code.count(n), ls, Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  match r:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +en, +nx}:
      +rg = {Sp.Regs{hp, lim, from, to, top, full, en, nx} : Sp.Regs}
      Rk0.run.store(own9, 0n, Rl.Watch.at(0n), 0n, Rt.L(3n+n), Lc.Code.reserve(n), ls, Lm.St(m, rg, g, us), fs, w, Nt.Wd.num{j}, Lm.St(Nt.Wds.set(m, w, Nt.Wd.num{j}), rg, g, us),
        (%Equal.sym(Lc.May(), Nt.Exp.op.run(Nt.Op.minus{}, Nt.Wds.get(us, 11n), Some{Nt.Wd.num{Nat.sub(Rl.Watch.back(), 0n)}}), Some{Nt.Wd.adr{w}}, e) : {Nt.Wd.plus(_, 0n) == Some{w} : Maybe<&2, Nat>}; {==}), at, Lc0.store(own9, m, rg, g, us, end, w, Nt.Wd.num{j}, pg, le, two, fr9))

def zero.let(+own9: Gv9.Wide, +e: Nt.Exp, +d: Nt.Ins, +ws: Lc.Words(), +a: Nat, +f: Nt.Fn, +xs: Lc.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +h: {Gv9.State.exp(own9, s, e, Lc.Ls(ws, a, f, xs)) == Some{w} : Lc.May()}, next: {Gv9.Ins.run(own9, 0n, d, Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), s, fs) == Nt.Res.more{} : Nt.Res}) ->
  {Gv9.Ins.run(own9, 0n, Nt.Ins.let{e, d}, Lc.Ls(ws, a, f, xs), s, fs) == Nt.Res.more{} : Nt.Res}:
  Equal.trans(Nt.Res, Gv9.Ins.run(own9, 0n, Nt.Ins.let{e, d}, Lc.Ls(ws, a, f, xs), s, fs), Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), s, fs), Nt.Res.more{}, Sr0.run.let(own9, 0n, e, d, Lc.Ls(ws, a, f, xs), s, fs, w, h),
    (%Equal.sym(Lc.Words(), Nt.Wds.snoc(Lc.Ls(ws, a, f, xs), w), Lc.Ls(ws, a, f, Nt.Wds.snoc(xs, w)), Lc.snoc(ws, a, f, xs, w)) : {Gv9.Ins.run(own9, 0n, d, _, s, fs) == Nt.Res.more{} : Nt.Res}; next))

def zero(+own9: Gv9.Wide, +n: Nat, +ws: Lc.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +w: Nat, +all: Nat, +x: Nat, +m: Lc.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Lc.Words(), +fs: List<&2, Nt.Fun>, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end),
  +be: Sp.Le(Nat.add(Rl.Watch.back(), w), end), +two: Sp.Le(Gv9.Lo(own9), w), +eb: {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Lc.May()}, +marks: Lc.Marks(m, w, all, x), +hx: Sp.Le(x, 64n), +hn: Sp.Le(n, Nat.sub(64n, x)), +fr9: Gv9.Free(own9, w, 1n), +hb9: Sp.Le(Nat.add(Rl.Watch.back(), w), Gv9.Hi(own9))) ->
  {Gv9.Ins.run(own9, 0n, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs) == Nt.Res.more{} : Nt.Res}:
  +s = Lm.St(m, r, g, us)
  +j = Lc.Keep(x, n, all)
  +base = Nat.add(Rl.Watch.back(), w)
  +xs = {[Nt.Wd.adr{1n+w}] : Lc.Words()}
  +ls = Lc.Ls(ws, a, f, Lc.Locals(w, j, Nil{}))
  zero.let(own9, Rl.Watch.at(1n), Nt.Ins.let{Lc.Watch.most(n), Lc.Code.count(n)}, ws, a, f, Nil{}, s, fs, Nt.Wd.adr{1n+w}, Lc0.watch.exp(own9, m, r, g, us, Lc.Ls(ws, a, f, Nil{}), 1n, 1n+w, Lc.watch.adr(us, base, 1n, 1n+w, K.add.succ(959n, w), end, c, be, eb)),
    zero.let(own9, Lc.Watch.most(n), Lc.Code.count(n), ws, a, f, xs, s, fs, Nt.Wd.num{j}, Lc0.keep.exp(own9, m, r, g, us, Lc.Ls(ws, a, f, xs), n, w, all, x, end, pg, c, be, eb, marks, hx, hn, two, hb9),
      zero.store(own9, n, ls, m, r, g, us, fs, w, j, end, pg, K.le.trans(1n+w, base, end, L.le.right(1n, Rl.Watch.back(), w, {==}), be), two, Lc.watch.adr(us, base, 0n, w, {==}, end, c, be, eb), Lc.At(ws, n, a, f, 1n, Lc.Locals(w, j, Nil{}), len), fr9)))
