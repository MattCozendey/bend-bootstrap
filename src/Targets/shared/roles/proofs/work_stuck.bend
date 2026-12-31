# Stuck.law: where Flow goes no further, a helper ends its step
# =============================================================
#
# LAW stuck.law: the text of steps.bend. The chain of work_block.bend with its number of steps. A call that comes after another one with no step of Flow is
# stuck too, and it is nearer to a block. It is never the hook: Flow goes on there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../../../Spirv/tuning.bend as Tuns
import ../../../Wasm/tuning.bend as Tune
import ./collect_laid.bend as La
import ./frames_over.bend as Fo
import ./main_end_spec.bend as Me
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_block.bend as Wk
import ./work_block_room.bend as Br
import ./work_round.bend as Wd
import ./work_step.bend as Ws
import ./work_turn.bend as Wt
import ./layout_fits.bend as Lf
import ./valid_big.bend as Bg

def No(+r: Sa.Role, +c: Ss.Call) -> Data:
  {Ws.is.next(r, c) == False{} : Bool}

def ready(+y: Rt.Layout, +r: Sa.Role, kn: Wk.Helper(y, r)) -> Fo.Ready(Wd.Role.bs(r)):
  match kn:
    case Tuple{_, Tuple{_, Tuple{+F, _}}}:
      F

# from a stuck call of a rank below j
def Goes(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +j: Nat) -> Type:
  @+d: Ss.Call -> Fo.Own.call(d) -> No(r, d) -> Gc.Lt(Rd.Call.rank(d), j) -> @+g: Ss.Go -> @+ws: Wk.Wds() -> @+h: Ss.Here -> Sa.Work.runs(r, t, us, k, o, i, d, ds, vs, qs, g, ws, h) -> @+n: Nat ->
  Br.Short(r, t, us, St.Runs.near(qs, i), Wk.Steps(r, j), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)))

def stopped(+y: Rt.Layout, +r: Sa.Role, +kn: Wk.Helper(y, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +j: Nat, rec: Goes(r, t, us, k, o, i, ds, vs, qs, j), +lt: Gc.Lt(Rd.Call.rank(c), 1n+j), +n: Nat, +e: Nt.Res,
  z: Ws.Stopped(r, t, us, k, o, i, c, ds, vs, qs, Wk.One(r), n, e)) -> Br.Short(r, t, us, St.Runs.near(qs, i), Wk.Steps(r, 1n+j), n, e):
  match z:
    case Inl{w}:
      Ws.short.lifted(r, t, us, St.Runs.near(qs, i), Wk.One(r), Wk.Steps(r, j), n, e, w)
    case Inr{Tuple{+d, Tuple{+p, Tuple{+l2, Tuple{+ov, Tuple{+no, Tuple{+fu, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+eq, +wr}}}}}}}}}}}:
      Br.short.later(r, t, us, St.Runs.near(qs, i), Wk.One(r), Wk.Steps(r, j), n, p, e, fu, (%Equal.sym(Nt.Res, e, Ss.Go.run(p, g, ws, Ss.Here.state(h), Me.Role.funs(r)), eq) : Br.Short(r, t, us, St.Runs.near(qs, i), Wk.Steps(r, j), p, _);
        rec(d)(Ws.own(r, d, ready(y, r, kn), no, Wd.which(d, ov)))(no)(K.lt.le.lt(Rd.Call.rank(d), Rd.Call.rank(c), j, l2, K.lt.le(Rd.Call.rank(c), 1n+j, lt)))(g)(ws)(h)(wr)(p)))

def goes(~memory: Rt.Layout, ~limits: Cfg.Limits, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +isr: St.Work.is_of(~memory, ~limits, src, max, names, r, run), +kn: Wk.Helper(memory, r), +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), j: Nat) ->
  Goes(r, t, us, k, o, i, ds, vs, qs, j):
  match j:
    case 0n:
      +d => ow => no => lt => +g => +ws => +h => wr => +n => K.lt.zero(Br.Short(r, t, us, St.Runs.near(qs, i), Wk.Steps(r, 0n), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))), Rd.Call.rank(d), lt)
    case 1n+(+m):
      +d => +ow => +no => +lt => +g => +ws => +h => +wr => +n =>
        stopped(memory, r, kn, t, us, k, o, i, d, ds, vs, qs, m, goes(~memory, ~limits, src, max, names, r, run, isr, kn, t, us, k, o, i, ds, vs, qs, m), lt, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)),
          Wk.stop.of(memory, r, kn, t, us, k, o, i, d, no, ds, vs, qs, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), Wk.begins(memory, r, kn, t, us, k, o, i, d, ow, Wk.entry(~memory, ~limits, src, max, names, r, run, isr, d, ow), ds, vs, qs, g, ws, h, wr, n)))

# the words of the law for a call where Flow goes no further
def no.of(r: Sa.Role, +c: Ss.Call, h: {St.Step.is_next(Ss.Call.step(Ss.Fix.bs(Sa.Role.fix(r)), c)) == False{} : Bool}) -> No(r, c):
  match r:
    case Sa.Role{Ss.Fix{_, _, _, _, _}, _, _, _, _, _}:
      h

# LAW: Stuck.law of steps.bend, for a target whose layout has place for the slots
def stuck.law(~memory: Rt.Layout, ~limits: Cfg.Limits, +tg: Wk.Target(memory)) -> St.Stuck.law(~memory, ~limits, ~(r => Wk.Steps(r, 3n))):
  +src => +max => +names => +r => +run => +isr => +t => +us => +k => +o => +i => +c => +ds => +vs => +qs => +g => +ws => +h => +w => +no => +n => +e => +eq =>
    %Equal.sym(Nt.Res, e, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), eq) : Br.Short(r, t, us, St.Runs.near(qs, i), Wk.Steps(r, 3n), n, _)
    goes(~memory, ~limits, src, max, names, r, run, isr, Wk.helper(~memory, ~limits, tg, src, max, names, r, run, isr), t, us, k, o, i, ds, vs, qs, 3n)(c)(
      Ws.own(r, c, ready(memory, r, Wk.helper(~memory, ~limits, tg, src, max, names, r, run, isr)), no.of(r, c, no), Wd.which(c, Wt.over.of(r, t, us, k, o, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w)))))(no.of(r, c, no))(Wk.rank(c))(g)(ws)(h)(w)(n)

# with the numbers of the targets, so that the solver sees them
def wasm() -> St.Stuck.law(~Tune.layout(), ~Tune.limits(), ~(r => Wk.Steps(r, 3n))):
  stuck.law(~Tune.layout(), ~Tune.limits(), (La.wasm(), Bg.fits.at(~Tune.layout(), Tune.layout(), {==}, Lf.wasm())))

def spirv() -> St.Stuck.law(~Tuns.layout(), ~Tuns.limits(), ~(r => Wk.Steps(r, 3n))):
  stuck.law(~Tuns.layout(), ~Tuns.limits(), (La.spirv(), Bg.fits.at(~Tuns.layout(), Tuns.layout(), {==}, Lf.spirv())))
