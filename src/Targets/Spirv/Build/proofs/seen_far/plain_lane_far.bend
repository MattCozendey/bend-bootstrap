# lane_far.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Os
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Lw
import ../../../../../Compiler/Runtime/proofs/checked_high.bend as Ch
import ../../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../lane_far.bend as Me0
import ./plain_gc_spec.bend as Gc0
import ./plain_closed.bend as Cl0
import ./plain_lane_paged.bend as Pd0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_paged.bend as Pd
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../seen_col/plain_gc_spec.bend as Sp1
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En

def call.some(+own9: Gv9.Wide, +n: Nat, +y: Rt.Layout, +fs: Cl.Funs(), has: Me0.Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Me0.Cs(), u)), +ws: Me0.Words(), +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), o: Me0.Ok(Some{n}, g), +w: Nt.Wd, +m2: Me0.Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Me0.Words(),
  +run: {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}) -> {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Me0.Eng(Some{n}, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Me0.Eng(Some{n}, h), vs2)} : Nt.Res}:
  (+ag, +some) = has
  (+e, (+l, _)) = o
  +f0 = Rl.Runtime.funs(y)
  +s = Lm.St(m, r, g, us)
  +t = Lm.St(m, r, Me0.Eng(Some{n}, g), us)
  +run0 = {Equal.trans(Nt.Res, Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, s, f0), Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, s, fs), Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)}, Cl0.helper(own9, k, u, Me0.Cs(), f0, fs, ag, ws, s, in), run) : {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, s, f0) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}}
  Equal.trans(Nt.Res, Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, t, fs), Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, t, f0), Nt.Res.ret{w, Lm.St(m2, r2, Me0.Eng(Some{n}, h), vs2)}, Equal.sym(Nt.Res, Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, t, f0), Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, t, fs), Cl0.helper(own9, k, u, Me0.Cs(), f0, fs, ag, ws, t, in)),
    Me0.far.of(Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, t, f0), Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, s, f0), w, Lm.St(m2, r2, h, vs2), n, run0, Pd0.call(own9, k, Nt.Fn.rt{u}, ws, s, f0, Hp.Eng.pages(g), n, l, Pd.funs(y, some), ({==}, Equal.sym(Nat, Hp.Eng.pages(g), Hp.Eng.max(g), e)))))

def call(+own9: Gv9.Wide, far: Maybe<&2, Nat>, +y: Rt.Layout, +fs: Cl.Funs(), +has: Me0.Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Me0.Cs(), u)), +ws: Me0.Words(), +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), +o: Me0.Ok(far, g), +w: Nt.Wd, +m2: Me0.Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Me0.Words(),
  +run: {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}) -> {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Me0.Eng(far, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Me0.Eng(far, h), vs2)} : Nt.Res}:
  match far:
    case None{}:
      run
    case Some{+n}:
      call.some(own9, n, y, fs, has, k, u, in, ws, m, r, g, us, o, w, m2, r2, h, vs2, run)

# a call that ends under the rule for the words from a place on ends so in the piece, also at a mark
def lift.go(+own9: Gv9.Wide, +n: Nat, +f: Nt.Fn, d: Maybe<&2, Nt.Ins>, +ws: Me0.Words(), +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +t: Nt.State, +fit: Ch.Fit(Gv9.Wide.pg(own9), s), +e: {Nt.Res.code(d, +c => Lw.Go(Gv9.low(own9), n, f, c, ws, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}) -> {Nt.Res.code(d, +c => Gv9.Go(own9, n, f, c, ws, s, fs)) == Nt.Res.ret{w, t} : Nt.Res}:
  match d:
    case None{}:
      e
    case Some{+c}:
      +a = Lw.Go(Gv9.low(own9), n, f, c, ws, s, fs)
      +b = Ck.Call.run(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), n, c, ws2, s0, fs))
      +h = L.fst({a == b : Nt.Res}, Ch.Fitted(Gv9.Wide.pg(own9), a), Ch.call(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), fit, +ws2 => +s0 => Ck.Ins.run(Ck.Rule{Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}}, n, c, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), n, c, ws2, s0, fs), +ws2 => +s0 => +f0 => Ch.ins(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9), n, c, ws2, s0, fs, f0)))
      Gv9.ret.sub(b, Gv9.Go(own9, n, f, c, ws, s, fs), w, t, Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, h), e), Cm.call(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), Gv9.rule(own9), Gv9.more(own9), f, ws, s, Nt.Ins.run(n, c, ws, s, fs), +ws2 => +s0 => Ck.Ins.run(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), n, c, ws2, s0, fs), +ws2 => +s0 => Ck.Ins.run(Gv9.rule(own9), n, c, ws2, s0, fs), +ws2 => +s0 => Cm.ins(Ch.High(Gv9.Lo(own9), Lw.Low.seen(Gv9.low(own9)), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), Os.Spans.of(Lw.Low.shut(Gv9.low(own9))), None{}, True{}, Gv9.Wide.pg(own9), Gv9.Wide.n9(own9)), Gv9.rule(own9), Gv9.more(own9), n, c, ws2, s0, fs)))

# the same for a run that keeps the rule in the piece
def call.up(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +fs: Cl.Funs(), +has: Me0.Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Me0.Cs(), u)), +ws: Me0.Words(), +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), +o: Me0.Ok(far, g), +w: Nt.Wd, +m2: Me0.Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Me0.Words(), +run: {Sp1.Fn.run(Gv9.low(own9), k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}, +ks: List<&2, Gc.Spot>, +ok: En.Engine(g), +c9: Nat, +s9: Nat, +e9: Nat, +o9: Nat, +sk9: Gv9.Side(own9, ks, g, c9, s9, e9, o9)) ->
  {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Me0.Eng(far, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Me0.Eng(far, h), vs2)} : Nt.Res}:
  call(own9, far, y, fs, has, k, u, in, ws, m, r, g, us, o, w, m2, r2, h, vs2, lift.go(own9, k, Nt.Fn.rt{u}, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), ws, Lm.St(m, r, g, us), fs, w, Lm.St(m2, r2, h, vs2), Gv9.fit(own9, ks, m, r, g, us, ok, c9, s9, e9, o9, sk9), run))
