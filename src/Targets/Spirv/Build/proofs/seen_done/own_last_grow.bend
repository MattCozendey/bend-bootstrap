# last_grow.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Select/proofs/own/last_grow.bend as Me0
import ./own_last.bend as Ls0
import ../../../../../Compiler/Select/proofs/done_grow.bend as Dg
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../seen/plain_gc_heap.bend as Hp0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../seen/plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ./plain_gc_ensure.bend as En0
import ./plain_done_grow.bend as Dg0
import ../../../../../Compiler/Runtime/proofs/gc_grow.bend as Gr
import ./plain_gc_reach.bend as Rh0
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj

def Grows(+l: Ls.Lane(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +e: Nat, +fs: List<&2, Nt.Fun>) -> Type:
  Sigma<Hp.Eng, h => Sigma<Bool, ok => Sigma<Nat, end => Gc.And(Ls.Live(l, y, q, max, Hp.Regs.ended(r, end), h, new, old), Me0.Reached(q, ok, e, end)) &
    (@+n: Nat -> Dg.Grown(max, n, Ls0.Ensure(Ls.own(l), Ls.own(l), n, e, m, r, g, fs), Nt.Res.ret{Me0.Said(ok), Ow.state(Ls.own(l), m, Hp.Regs.ended(r, end), h)}))>>>

def later(+own9: Ow.Own, -c: Nt.Ins, -ls: List<&2, Nt.Wd>, -s: Nt.State, -fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +j: Nat, +k: Nat, +e: {Nat.add(j, n) == k : Nat}, +w: Nt.Wd, +t: Nt.State, +rk: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, +lt: Gc.Lt(n, 1n+Gc.Steps(max)),
  m: Gc.Alt({Gv9.Ins.run(own9, n, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, n), c, ls, s, fs) == Gv9.Ins.run(own9, n, c, ls, s, fs) : Nt.Res})) -> Dg.Grown(max, n, Gv9.Ins.run(own9, n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{a}:
      Inr{(a, lt)}
    case Inr{+b}:
      Inl{Equal.trans(Nt.Res, Gv9.Ins.run(own9, n, c, ls, s, fs), Gv9.Ins.run(own9, Nat.add(j, n), c, ls, s, fs), Nt.Res.ret{w, t}, Equal.sym(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, n), c, ls, s, fs), Gv9.Ins.run(own9, n, c, ls, s, fs), b),
        (%Equal.sym(Nat, Nat.add(j, n), k, e) : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; rk))}

def sooner(+own9: Ow.Own, -c: Nt.Ins, -ls: List<&2, Nt.Wd>, -s: Nt.State, -fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +j: Nat, +k: Nat, +e: {Nat.add(j, k) == n : Nat}, +w: Nt.Wd, +t: Nt.State, +rk: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res},
  m: Gc.Alt({Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.more{} : Nt.Res}, {Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs) == Gv9.Ins.run(own9, k, c, ls, s, fs) : Nt.Res})) -> Dg.Grown(max, n, Gv9.Ins.run(own9, n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match m:
    case Inl{a}:
      Me0.ret.more(Dg.Grown(max, n, Gv9.Ins.run(own9, n, c, ls, s, fs), Nt.Res.ret{w, t}), w, t, (%rk : {_ == Nt.Res.more{} : Nt.Res}; a))
    case Inr{+b}:
      Inl{(%e : {Gv9.Ins.run(own9, _, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}; Equal.trans(Nt.Res, Gv9.Ins.run(own9, Nat.add(j, k), c, ls, s, fs), Gv9.Ins.run(own9, k, c, ls, s, fs), Nt.Res.ret{w, t}, b, rk))}

def any.of(+own9: Ow.Own, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +max: Nat, +n: Nat, +k: Nat, +ek: Gc.Le(k, Gc.Steps(max)), +w: Nt.Wd, +t: Nt.State, +rk: {Gv9.Ins.run(own9, k, c, ls, s, fs) == Nt.Res.ret{w, t} : Nt.Res}, o: Gc.Alt(Gc.Le(k, n), Gc.Le(1n+n, k))) -> Dg.Grown(max, n, Gv9.Ins.run(own9, n, c, ls, s, fs), Nt.Res.ret{w, t}):
  match o:
    case Inl{+le}:
      sooner(own9, c, ls, s, fs, max, n, Nat.sub(n, k), k, Me0.sub.back(k, n, le), w, t, rk, Hp0.more(own9, k, Nat.sub(n, k), c, ls, s, fs))
    case Inr{+lt}:
      +le = K.le.trans(n, 1n+n, k, K.le.succ(n, n, K.le.refl(n)), lt)
      later(own9, c, ls, s, fs, max, n, Nat.sub(k, n), k, Me0.sub.back(n, k, le), w, t, rk, M.lt.of(n, 1n+Gc.Steps(max), K.le.trans(1n+n, k, 1n+Gc.Steps(max), lt, K.le.succ(k, Gc.Steps(max), ek))), Hp0.more(own9, n, Nat.sub(k, n), c, ls, s, fs))

def code(+l: Ls.Lane(), +n: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng) ->
  {Ls0.Ensure(Ls.own(l), Ls.own(l), n, e, m, r, g, fs) == Gv9.Ins.run(Ls.own(l), n, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs) : Nt.Res}:
  Rk0.free.run(Ls.own(l), n, Nt.Fn.rt{Rt.Rt.ensure()}, 1n, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs, Fu.ensure(y, fs, linked), {==}, {==})

def run.lane(+l: Ls.Lane(), +k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +w: Nt.Wd, +r2: Gc.Regs, +h: Hp.Eng, +rk: {En0.Ensure(Ls.own(l), k, e, m, r, g, fs) == Nt.Res.ret{w, Hp.State.of(m, r2, h)} : Nt.Res}) ->
  {Gv9.Ins.run(Ls.own(l), k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Ow.state(Ls.own(l), m, r, g), fs) == Nt.Res.ret{w, Ow.state(Ls.own(l), m, r2, h)} : Nt.Res}:
  %Ls.state.eq(l, m, r, g) : {Gv9.Ins.run(Ls.own(l), k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], _, fs) == Nt.Res.ret{w, Ow.state(Ls.own(l), m, r2, h)} : Nt.Res}
  %Ls.state.eq(l, m, r2, h) : {Gv9.Ins.run(Ls.own(l), k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs) == Nt.Res.ret{w, _} : Nt.Res}
  Equal.trans(Nt.Res, Gv9.Ins.run(Ls.own(l), k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), En0.Ensure(Ls.own(l), k, e, m, r, g, fs), Nt.Res.ret{w, Hp.State.of(m, r2, h)},
    Equal.sym(Nt.Res, En0.Ensure(Ls.own(l), k, e, m, r, g, fs), Gv9.Ins.run(Ls.own(l), k, Dg.Fun.code(Rt.Fun.ensure(y)), [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs), Dg0.ensure.code(Ls.own(l), k, y, fs, linked, e, m, r, g)), rk)

def grows.of(+l: Ls.Lane(), +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +e: Nat, +k: Nat, +ek: Gc.Le(k, Gc.Steps(max)), +room: Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words()))),
  s: En0.Ensured(Ls.own(l), y, k, e, m, r, g, fs)) -> Grows(l, y, q, max, m, r, g, new, old, e, fs):
  match s:
    case Tuple{+h, Tuple{+end, Tuple{+ok, Tuple{+rk, Tuple{+pg, Tuple{+gr, Tuple{+up, alt}}}}}}}:
      +c = Dg.Fun.code(Rt.Fun.ensure(y))
      +st = Ow.state(Ls.own(l), m, r, g)
      +r2 = Hp.Regs.ended(r, end)
      (h, (ok, (end, ((Ls.ended.live(l, y, q, max, r, g, new, old, live, end, h, pg, gr, up), Gr.reached(y, q, g, h, e, end, ok, pg, gr, Gr.roomy.of(y, q, g, max, e, Ls.granted(l, y, q, max, r, g, new, old, live), Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)), room), alt)),
        +n => (%Equal.sym(Nt.Res, Ls0.Ensure(Ls.own(l), Ls.own(l), n, e, m, r, g, fs), Gv9.Ins.run(Ls.own(l), n, c, [Nt.Wd.adr{e}], st, fs), code(l, n, y, fs, linked, e, m, r, g)) : Dg.Grown(max, n, _, Nt.Res.ret{Me0.Said(ok), Ow.state(Ls.own(l), m, r2, h)});
          any.of(Ls.own(l), c, [Nt.Wd.adr{e}], st, fs, max, n, k, ek, Me0.Said(ok), Ow.state(Ls.own(l), m, r2, h), run.lane(l, k, y, fs, linked, e, m, r, g, Me0.Said(ok), r2, h, rk), M.le.or(k, n)))))))

def grows(+l: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Gc.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ls.Live(l, y, q, max, r, g, new, old), +e: Nat, +room: Gc.Alt({Hp.Lim.is_none(q) == True{} : Bool}, Gc.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))) ->
  Grows(l, y, q, max, m, r, g, new, old, e, fs):
  +mx = {Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, q, max, r, g, new, old, Ls.block(l, y, q, max, r, g, new, old, live)) : {Hp.Eng.max(g) == max : Nat}}
  grows.of(l, y, fs, linked, q, max, m, r, g, new, old, live, e, 2n+max, Me0.few(max), room,
    Rh0.ensured.eng(Ls.own(l), 2n+max, y, fs, Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), e, m, r, g, Ls.end.eq(l, y, q, max, r, g, new, old, live), Ls.engine(l, y, q, max, r, g, new, old, live), (%Equal.sym(Nat, Hp.Eng.max(g), max, mx) : Gc.Le(2n+_, 2n+max); K.le.refl(2n+max))))
