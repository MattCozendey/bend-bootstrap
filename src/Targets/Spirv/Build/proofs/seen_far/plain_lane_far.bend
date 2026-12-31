# lane_far.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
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

# the same for a run that keeps the rule in the piece
def call.up(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +fs: Cl.Funs(), +has: Me0.Has(y, fs), +k: Nat, +u: Nat, +in: Cl.T(Cl.has(Me0.Cs(), u)), +ws: Me0.Words(), +m: Me0.Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Me0.Words(), +o: Me0.Ok(far, g), +w: Nt.Wd, +m2: Me0.Words(), +r2: Gc.Regs, +h: Hp.Eng, +vs2: Me0.Words(), +run: {Sp1.Fn.run(Gv9.low(own9), k, Nt.Fn.rt{u}, ws, Lm.St(m, r, g, us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, h, vs2)} : Nt.Res}, +ks: List<&2, Gc.Spot>, +ok: En.Engine(g), +sk9: Gv9.Side(own9, ks, g)) ->
  {Gc0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, r, Me0.Eng(far, g), us), fs) == Nt.Res.ret{w, Lm.St(m2, r2, Me0.Eng(far, h), vs2)} : Nt.Res}:
  call(own9, far, y, fs, has, k, u, in, ws, m, r, g, us, o, w, m2, r2, h, vs2, Gv9.lift(own9, k, Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), ws, Lm.St(m, r, g, us), fs, w, Lm.St(m2, r2, h, vs2), Gv9.fit(own9, ks, m, r, g, us, ok, sk9), run))
