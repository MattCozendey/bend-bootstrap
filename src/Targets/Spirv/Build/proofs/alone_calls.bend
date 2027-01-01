# A lane alone: a turn from a call to its end
# ===========================================
#
# As run_calls.bend of ../../../../Compiler/Select/proofs

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/run_says.bend as Rs
import ../../../../Compiler/Select/proofs/run_goes.bend as Rg
import ../../../../Shared/proofs/nums.bend as Nu
import ./alone_says.bend as Rq
import ./alone_goes.bend as Rh
import ./alone_spec.bend as As
import ./alone_ends.bend as Ae
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L

# By the steps of the low language
# --------------------------------

def says.any(c: Ss.Call, +x: As.Lone, +fine: Ae.Fine(x), +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: As.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: As.all(x, h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +asks: As.asks(x, c), +n: Nat, ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Rq.Says(x, Ss.Call.step(As.bs(x), d), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Rq.Says(x, Ss.Call.step(As.bs(x), c), Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x))):
  match c:
    case Ss.Call.done{+v}:
      Rq.says.last(x, n, v, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), Ae.ends(x, fine, v, good, h, live, ws, holds, asks, o, names, n))
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Rq.says.round(x, n, Ss.Call.block{f, w, vs, fs}, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.block{f, w, vs, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.eval{+v, +fs}:
      Rq.says.round(x, n, Ss.Call.eval{v, fs}, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.eval{v, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      Rq.says.round(x, n, Ss.Call.apply{t, f, p, fs}, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.apply{t, f, p, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.call{+t, +q, +f, +z, +fs}:
      Rq.says.round(x, n, Ss.Call.call{t, q, f, z, fs}, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.call{t, q, f, z, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)

def less(+p: Nat, +n: Nat, +k: Nat, lt: Gc.Lt(p, n), le: Gc.Le(n, 1n+k)) -> Gc.Le(p, k):
  K.lt.le(p, 1n+k, K.lt.le.lt(p, n, 1n+k, lt, le))

# LAW: what a run of the low language says from the call c on, Flow says too, whatever is
# known of the memory
def says(k: Nat, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +pq: R.Places, +pu: List<&2, Nt.Wd>, +pw: Nat, +fine: Ae.Fine(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: As.tight(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h), +ws: List<&2, Nt.Wd>, +holds: As.all(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat, +le: Gc.Le(n, k)) -> Rq.Says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), c), Ss.Go.run(n, o, ws, As.state(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h), As.fs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}))):
  match k:
    case 0n:
      says.any(c, As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, +d => +p => +o2 => +ws2 => +h2 => lt => _ => _ => _ => _ => _ => K.lt.zero(Rq.Says(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, Ss.Call.step(As.bs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}), d), Ss.Go.run(p, o2, ws2, As.state(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, h2), As.fs(As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}))), p, K.lt.le.lt(p, n, 0n, lt, le)))
    case 1n+(+j):
      says.any(c, As.Lone{Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, pq, pu, pw}, fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, +d => +p => +o2 => +ws2 => +h2 => lt => +good2 => +live2 => +all2 => +names2 => +suits2 =>
        says(j, y, max, st, ps, pq, pu, pw, fine, d, good2, h2, live2, ws2, all2, o2, names2, suits2, p, less(p, n, j, lt, le)))

# By the steps of Flow
# --------------------

def goes.any(c: Ss.Call, +x: As.Lone, +fine: Ae.Fine(x), +w: Nat, +lim: Rg.Lim.room(As.fixed(x), w), +m: Nat, +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: As.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: As.all(x, h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat, +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), ih: @+d: Ss.Call -> @+j: Nat -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(Rg.Need(d, j), Rg.Need(c, m)) -> {Rs.Over.is(Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d))) == True{} : Bool} -> Gc.Le(Fs.Run.words(j, As.bs(x), Ss.Call.step(As.bs(x), d)), w) -> Gc.Le(Rg.Load(d), Nat.add(Nu.n36(), w)) -> Ss.T(Ss.Call.is_good(d)) -> As.tight(x, h2) -> As.all(x, h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Rh.Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x)))) -> Rh.Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x))):
  match c:
    case Ss.Call.done{+v}:
      Rh.goes.last(x, m, n, v, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), Ae.ends(x, fine, v, good, h, live, ws, holds, Rh.asks(x, w, lim, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.done{v}, few), o, names, n))
    case Ss.Call.block{+f, +w0, +vs, +fs}:
      Rh.goes.round(x, w, lim, Ss.Call.block{f, w0, vs, fs}, m, n, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.block{f, w0, vs, fs}, {==}, good, h, live, ws, holds, Rh.asks(x, w, lim, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.block{f, w0, vs, fs}, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.eval{+v, +fs}:
      Rh.goes.round(x, w, lim, Ss.Call.eval{v, fs}, m, n, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.eval{v, fs}, {==}, good, h, live, ws, holds, Rh.asks(x, w, lim, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.eval{v, fs}, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      Rh.goes.round(x, w, lim, Ss.Call.apply{t, f, p, fs}, m, n, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.apply{t, f, p, fs}, {==}, good, h, live, ws, holds, Rh.asks(x, w, lim, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.apply{t, f, p, fs}, few), o, names, suits, n), over, ww, few, ih)
    case Ss.Call.call{+t, +q, +f, +z, +fs}:
      Rh.goes.round(x, w, lim, Ss.Call.call{t, q, f, z, fs}, m, n, Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x)), As.round(x, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.call{t, q, f, z, fs}, {==}, good, h, live, ws, holds, Rh.asks(x, w, lim, L.fst(As.fine(x), Gc.Le(Nu.n24(), Ae.Lone.w(x)), fine), Ss.Call.call{t, q, f, z, fs}, few), o, names, suits, n), over, ww, few, ih)

# LAW: when Flow's run from the call c on ends within m steps, the low language ends as Flow
# does, once it has Bound steps; or for want of memory, when nothing is known of it
def goes(k: Nat, +x: As.Lone, +fine: Ae.Fine(x), +w: Nat, +lim: Rg.Lim.room(As.fixed(x), w), +c: Ss.Call, +m: Nat, +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: As.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: As.all(x, h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat, +over: {Rs.Over.is(Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c))) == True{} : Bool}, +ww: Gc.Le(Fs.Run.words(m, As.bs(x), Ss.Call.step(As.bs(x), c)), w), +few: Gc.Le(Rg.Load(c), Nat.add(Nu.n36(), w)), +le: Gc.Le(Rg.Need(c, m), k)) -> Rh.Goes(x, Fl.State.run(m, As.bs(x), Ss.Call.step(As.bs(x), c)), n, Rg.Need(c, m), Ss.Go.run(n, o, ws, As.state(x, h), As.fs(x))):
  match k:
    case 0n:
      goes.any(c, x, fine, w, lim, m, good, h, live, ws, holds, o, names, suits, n, over, ww, few, +d => +j => +p => +o2 => +ws2 => +h2 => lt => _ => _ => _ => _ => _ => _ => _ => _ =>
        K.lt.zero(Rh.Goes(x, Fl.State.run(j, As.bs(x), Ss.Call.step(As.bs(x), d)), p, Rg.Need(d, j), Ss.Go.run(p, o2, ws2, As.state(x, h2), As.fs(x))), Rg.Need(d, j), K.lt.le.lt(Rg.Need(d, j), Rg.Need(c, m), 0n, lt, le)))
    case 1n+(+i):
      goes.any(c, x, fine, w, lim, m, good, h, live, ws, holds, o, names, suits, n, over, ww, few, +d => +j => +p => +o2 => +ws2 => +h2 => lt => +over2 => +ww2 => +few2 => +good2 => +live2 => +all2 => +names2 => +suits2 =>
        goes(i, x, fine, w, lim, d, j, good2, h2, live2, ws2, all2, o2, names2, suits2, p, over2, ww2, few2, less(Rg.Need(d, j), Rg.Need(c, m), i, lt, le)))
