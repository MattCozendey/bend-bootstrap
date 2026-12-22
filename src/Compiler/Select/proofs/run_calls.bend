# selection: a turn from a call to its end
# ========================================
#
# Law round (sim_round.bend) goes from one call to the next, and law ends (done_spec.bend)
# is the last call. Here they are put together, in two ways: for as many steps as the low
# language has (says), and for as many as Flow needs (goes).

import Base
import ../../shared/wasm/kit.bend as K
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

# By the steps of the low language
# --------------------------------

def says.any(c: Ss.Call, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(x, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +asks: Ss.Call.asks(x, c), +n: Nat, ih: @+d: Ss.Call -> @+p: Nat -> @+o2: Ss.Go -> @+ws2: List<&2, Nt.Wd> -> @+h2: Ss.Here -> Gc.Lt(p, n) -> Ss.T(Ss.Call.is_good(d)) -> Ss.Here.tight(x, h2) -> Ss.Here.all(h2, Ss.Call.trees(d), ws2) -> {Ss.Go.fn(o2) == Some{Ss.Call.fn(d)} : Maybe<&2, Nt.Fn>} -> Ss.T(Ss.Go.suits(o2, d)) -> Rs.Says(x, Ss.Call.step(Ss.Fix.bs(x), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(x)))) -> Rs.Says(x, Ss.Call.step(Ss.Fix.bs(x), c), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x))):
  match c:
    case Ss.Call.done{+v}:
      Rs.says.last(x, n, v, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)), Ds.ends(x, fine, v, good, h, live, ws, holds, asks, o, names, n))
    case Ss.Call.block{+f, +w, +vs, +fs}:
      Rs.says.round(x, n, Ss.Call.block{f, w, vs, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)), Rd.round(x, fine, Ss.Call.block{f, w, vs, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.eval{+v, +fs}:
      Rs.says.round(x, n, Ss.Call.eval{v, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)), Rd.round(x, fine, Ss.Call.eval{v, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.apply{+t, +f, +p, +fs}:
      Rs.says.round(x, n, Ss.Call.apply{t, f, p, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)), Rd.round(x, fine, Ss.Call.apply{t, f, p, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)
    case Ss.Call.call{+t, +q, +f, +z, +fs}:
      Rs.says.round(x, n, Ss.Call.call{t, q, f, z, fs}, Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(x)), Rd.round(x, fine, Ss.Call.call{t, q, f, z, fs}, {==}, good, h, live, ws, holds, asks, o, names, suits, n), ih)

def less(+p: Nat, +n: Nat, +k: Nat, lt: Gc.Lt(p, n), le: Gc.Le(n, 1n+k)) -> Gc.Le(p, k):
  K.lt.le(p, 1n+k, K.lt.le.lt(p, n, 1n+k, lt, le))

# LAW: what a run of the low language says from the call c on, Flow says too, whatever is
# known of the memory
def says(k: Nat, +y: Rt.Layout, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Ss.Fix.fine(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), +c: Ss.Call, +good: Ss.T(Ss.Call.is_good(c)), +h: Ss.Here, +live: Ss.Here.tight(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, h), +ws: List<&2, Nt.Wd>, +holds: Ss.Here.all(h, Ss.Call.trees(c), ws), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Ss.Call.fn(c)} : Maybe<&2, Nt.Fn>}, +suits: Ss.T(Ss.Go.suits(o, c)), +n: Nat, +le: Gc.Le(n, k)) -> Rs.Says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), c), Ss.Go.run(n, o, ws, Ss.Here.state(h), Ss.Fix.fs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}))):
  match k:
    case 0n:
      says.any(c, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, +d => +p => +o2 => +ws2 => +h2 => lt => _ => _ => _ => _ => _ => K.lt.zero(Rs.Says(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, Ss.Call.step(Ss.Fix.bs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}), d), Ss.Go.run(p, o2, ws2, Ss.Here.state(h2), Ss.Fix.fs(Ss.Fix{y, Gc.Lim.none{}, max, st, ps}))), p, K.lt.le.lt(p, n, 0n, lt, le)))
    case 1n+(+j):
      says.any(c, Ss.Fix{y, Gc.Lim.none{}, max, st, ps}, fine, good, h, live, ws, holds, o, names, suits, Unit{}, n, +d => +p => +o2 => +ws2 => +h2 => lt => +good2 => +live2 => +all2 => +names2 => +suits2 =>
        says(j, y, max, st, ps, fine, d, good2, h2, live2, ws2, all2, o2, names2, suits2, p, less(p, n, j, lt, le)))
