# selection: a turn from a call to its end
# ========================================
#
# Law round (sim_round.bend) goes from one call to the next, and law ends (done_spec.bend)
# is the last call. Here they are put together, in two ways: for as many steps as the low
# language has (says), and for as many as Flow needs (goes).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_spec.bend as Ss
import ./sim_round.bend as Rd
import ./sim_rounds.bend as Rp
import ./done_spec.bend as Ds
import ./done_ends.bend as De
import ./run_says.bend as Rs
import ./run_goes.bend as Rg
import ./run_flow.bend as Run
import ../../../Shared/proofs/lin.bend as Lin

# By the steps of the low language
# --------------------------------

def says.any(c: Ss.Call, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +good: K.Yes(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: K.Yes(Ss.Go.suits(o, c)), +asks: Ss.Call.asks(x, c), +n: Nat, ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> K.Yes(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> K.Yes(Ss.Go.suits(o2, d)) -> Rs.Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.run.state(p, o2, ws2, h2, x))) -> Rs.Says(x, Ss.Call.step(Ss.Fix.bs(x), c), Ss.run.state(n, o, ws, h, x)):
  match c:
    case Ss.Call.done{+v}:
      Rs.says.last(x, n, v, Ss.run.state(n, o, ws, h, x), Ds.ends(x, fine, v, good, h, live, ws, holds, asks, o, names, n))
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Rs.says.round(x, n, c, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.eval{+v, +fs}:
      Rs.says.round(x, n, c, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      Rs.says.round(x, n, c, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.call{+t, +q, +f, +z, +fs}:
      Rs.says.round(x, n, c, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)

def less(+p: Nat, +n: Nat, +k: Nat, lt: Gc.Lt(p, n), le: Gc.Le(n, 1n+k)) -> Gc.Le(p, k):
  K.lt.le(p, 1n+k, K.lt.le.lt(p, n, 1n+k, lt, le))

# LAW: what a run of the low language says from the call c on, Flow says too, whatever is
# known of the memory
def says(k: Nat, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix.none(y, max, st, ps)), +c: Ss.Call, +good: K.Yes(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(Ss.Fix.none(y, max, st, ps), h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: K.Yes(Ss.Go.suits(o, c)), +n: Nat, +le: Gc.Le(n, k)) -> Rs.Says(Ss.Fix.none(y, max, st, ps), Ss.Call.step(Ss.bs.Fix(y, max, st, ps), c), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(Ss.Fix.none(y, max, st, ps)))):
  match k:
    case 0n:
      +t1 = Ss.Fix.none(y, max, st, ps)
      says.any(c, t1, fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, d => +p => o2 => ws2 => h2 => lt => _ => _ => _ => _ => _ => K.lt.zero(Rs.Says(t1, Ss.Call.step(Ss.bs.Fix(y, max, st, ps), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(t1))), p, K.lt.le.lt(p, n, 0n, lt, le)))
    case 1n+(+j):
      says.any(c, Ss.Fix.none(y, max, st, ps), fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, d => +p => o2 => ws2 => h2 => lt => good2 => live2 => all2 => names2 => +suits2 =>
        says(j, y, max, st, ps, fine, d, good2, h2, live2, ws2, all2, o2, names2, suits2, p, less(p, n, j, lt, le)))

# By the steps of Flow
# --------------------

def goes.any(c: Ss.Call, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +w: Nat, +lim: Rg.Lim.room(x, w), +m: Nat, +good: K.Yes(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: K.Yes(Ss.Go.suits(o, c)), +n: Nat, +over: K.Yes(Rs.Over.is(Ss.run.bs(m, x, c))), +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(36n, w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> K.Yes(Rs.Over.is(Ss.run.bs(j, x, d))) -> Gc.Le(Fs.Run.words(j, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(36n, w)) -> K.Yes(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> K.Yes(Ss.Go.suits(o2, d)) -> Rg.Goes(x, Ss.run.bs(j, x, d), p, Rg.Need(d, j), Ss.run.state(p, o2, ws2, h2, x))) -> Rg.Goes(x, Ss.run.bs(m, x, c), n, Rg.Need(c, m), Ss.run.state(n, o, ws, h, x)):
  match c:
    case Ss.Call.done{+v}:
      -t1 = Ss.run.state(n, o, ws, h, x)
      %Equal.sym(Fl.Step, Fl.State.run(m, Ss.Fix.bs(x), Fl.Step.done{v}), Fl.Step.done{v}, Run.run.end(m, Ss.Fix.bs(x), Fl.Step.done{v}, {==})) : Rg.Goes(x, _, n, Rg.Need(Ss.Call.done{v}, m), t1)
      {\{Inl: \{Tuple: more => lt => Inl{(more, K.lt.le.lt(n, Ds.Done.steps(Ss.Fix.max(x), v), Rg.Bound(x, Rg.Need(Ss.Call.done{v}, m), Fl.Step.done{v}), lt, Lin.le([Rg.Need(Ss.Call.done{v}, m), Ss.add.max2(x), Ds.Done.steps(Ss.Fix.max(x), v)], Nil{}, Lin.V{2n}, Lin.P{Lin.P{Lin.V{0n}, Lin.P{Lin.V{0n}, Lin.V{0n}}}, Lin.P{Lin.V{1n}, Lin.V{2n}}}, {==})))}; \{}}; \{Inr: w1832 => Inr{w1832}; \{}}} : @h2: Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, t1), Gc.Alt(Ds.Ends.full(x, t1), Ds.Ended(x, Fs.Val.turn(v), t1))) -> Rg.Goes(x, Fl.Step.done{v}, n, Rg.Need(Ss.Call.done{v}, m), t1)}(Ds.ends(x, fine, v, good, h, live, ws, holds, Rg.asks(x, w, lim, c, few), o, names, n))
    case Ss.Call.block{+f, +w0, +vs, +fs}:
      Rg.goes.round(x, w, lim, c, m, n, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, Rg.asks(x, w, lim, c, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.eval{+v, +fs}:
      Rg.goes.round(x, w, lim, c, m, n, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, Rg.asks(x, w, lim, c, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      Rg.goes.round(x, w, lim, c, m, n, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, Rg.asks(x, w, lim, c, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.call{+t, +q, +f, +z, +fs}:
      Rg.goes.round(x, w, lim, c, m, n, Ss.run.state(n, o, ws, h, x), Rd.round(x, fine, c, {==}, good, h, live, ws, holds, Rg.asks(x, w, lim, c, few), o, names, suits, n), over, ww, few, ih)

# LAW: when Flow's run from the call c on ends within m steps, the low language ends as Flow
# does, once it has Bound steps; or for want of memory, when nothing is known of it
def goes(k: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +w: Nat, +lim: Rg.Lim.room(x, w), +c: Ss.Call, +m: Nat, +good: K.Yes(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: K.Yes(Ss.Go.suits(o, c)), +n: Nat, +over: K.Yes(Rs.Over.is(Ss.run.bs(m, x, c))), +ww: Gc.Le(Fs.Run.words(m, Ss.Fix.bs(x), Ss.Call.step(Ss.Fix.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(36n, w)), +le: Gc.Le(Rg.Need(c, m), k)) -> Rg.Goes(x, Ss.run.bs(m, x, c), n, Rg.Need(c, m), Ss.run.state(n, o, ws, h, x)):
  match k:
    case 0n:
      goes.any(c, x, fine, w, lim, m, good, h, live, ws, holds, o, names, suits, n, over, ww, few, +d => +j => +p => o2 => ws2 => h2 => lt => _ => _ => _ => _ => _ => _ => _ => _ =>
        K.lt.zero(Rg.Goes(x, Ss.run.bs(j, x, d), p, Rg.Need(d, j), Ss.run.state(p, o2, ws2, h2, x)), Rg.Need(d, j), K.lt.le.lt(Rg.Need(d, j), Rg.Need(c, m), 0n, lt, le)))
    case 1n+(+i):
      goes.any(c, x, fine, w, lim, m, good, h, live, ws, holds, o, names, suits, n, over, ww, few, +d => +j => p => o2 => ws2 => h2 => lt => over2 => ww2 => few2 => good2 => live2 => all2 => names2 => +suits2 =>
        goes(i, x, fine, w, lim, d, j, good2, h2, live2, ws2, all2, o2, names2, suits2, p, over2, ww2, few2, less(Rg.Need(d, j), Rg.Need(c, m), i, lt, le)))
