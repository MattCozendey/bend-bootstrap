# The next call of a call that a helper runs
# ==========================================
#
# Work.block.law and Stuck.law of steps.bend, the side of Flow. The helper is at the call c of the ticket k, after n steps (Jobs.at of state.bend).
# FACT goes: from there Flow takes i steps and one more to the call d: so the helper is at d after n + i + 1 steps.
# FACT over: c does the same as d: so it is at d after n steps.
# FACT wrong: from there Flow is wrong: so one of the calls is wrong (Works.wrong).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Program/impl.bend as Pg
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ./call_spec.bend as C
import ./more_run.bend as M
import ./state.bend as Sa

def Cuts() -> Data:
  List<&2, Cu.Cut>

def Us() -> Data:
  Ro.Table(Pa.Offer)

def Start(+bs: M.Bs(), +g: Nt.Fn, +vs: Fl.Val) -> Fl.Step:
  Fl.Step.app(bs, False{}, Fl.Val.fun{g, vs}, Fl.Val.nullary(Pg.Program.name.nil()), [Sa.Hook.frame()])

# Steps
# -----

def on(+n: Nat, +m: Nat, +bs: M.Bs(), +s: Fl.Step, +t: Fl.Step, +u: Fl.Step, e: {Fl.State.run(n, bs, s) == t : Fl.Step}, h: {Fl.State.run(m, bs, t) == u : Fl.Step}) -> {Fl.State.run(Nat.add(n, m), bs, s) == u : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(Nat.add(n, m), bs, s), Fl.State.run(m, bs, Fl.State.run(n, bs, s)), u, Rf.run.add(n, m, bs, s), (%Equal.sym(Fl.Step, Fl.State.run(n, bs, s), t, e) : {Fl.State.run(m, bs, _) == u : Fl.Step}; h))

# a call that comes to the step t comes to u, m steps later
def job.on(+cs: Cuts(), +bs: M.Bs(), o: Pa.Offer, +n: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, h: Sa.Job.at(cs, bs, o, n, c), +e: {Fl.State.run(m, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}) -> Sa.Job.at(cs, bs, o, Nat.add(n, m), d):
  match o:
    case Pa.Offer{+f, +vs, +hs}:
      (+g, (a, r)) = h
      (g, (a, on(n, m, bs, Start(bs, g, vs), Ss.Call.step(bs, c), Ss.Call.step(bs, d), r, e)))

def jobs.on(+cs: Cuts(), +bs: M.Bs(), +us: Us(), +t: U32, +n: Nat, +c: Ss.Call, +m: Nat, +d: Ss.Call, h: Sa.Jobs.at(cs, bs, us, t, n, c), +e: {Fl.State.run(m, bs, Ss.Call.step(bs, c)) == Ss.Call.step(bs, d) : Fl.Step}, +good: Ss.T(Ss.Call.is_good(d)), +over: Ss.T(Sa.Call.over(d))) ->
  Sa.Jobs.at(cs, bs, us, t, Nat.add(n, m), d):
  (+o, (a, (j, _))) = h
  (o, (a, (job.on(cs, bs, o, n, c, m, d, j, e), (good, over))))

def run.none(+bs: M.Bs(), t: Fl.Step) -> {Fl.State.run(0n, bs, t) == t : Fl.Step}:
  match t:
    case Fl.Step.next{_}:
      {==}
    case Fl.Step.done{_}:
      {==}
    case Fl.Step.stuck{}:
      {==}
    case Fl.Step.wrong{}:
      {==}

def one(+bs: M.Bs(), +s: Fl.State, +u: Fl.Step, h: {Fl.State.step(bs, s) == u : Fl.Step}) -> {Fl.State.run(1n, bs, Fl.Step.next{s}) == u : Fl.Step}:
  Equal.trans(Fl.Step, Fl.State.run(1n, bs, Fl.Step.next{s}), Fl.State.step(bs, s), u, run.none(bs, Fl.State.step(bs, s)), h)

# one step from a state
def last(+i: Nat, +bs: M.Bs(), +t: Fl.Step, +s: Fl.State, +u: Fl.Step, e: {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}, h: {Fl.State.step(bs, s) == u : Fl.Step}) -> {Fl.State.run(Nat.add(i, 1n), bs, t) == u : Fl.Step}:
  on(i, 1n, bs, t, Fl.Step.next{s}, u, e, one(bs, s, u, h))

# FACT: Flow goes from c to a state s after i steps, and s calls d
def goes(+cs: Cuts(), +bs: M.Bs(), +us: Us(), +t: U32, +n: Nat, +c: Ss.Call, +i: Nat, +s: Fl.State, +d: Ss.Call, h: Sa.Jobs.at(cs, bs, us, t, n, c), p: Ss.Path(i, bs, Ss.Call.step(bs, c), s), +e: {Fl.State.step(bs, s) == Ss.Call.step(bs, d) : Fl.Step},
  +good: Ss.T(Ss.Call.is_good(d)), +over: Ss.T(Sa.Call.over(d))) -> Sa.Jobs.at(cs, bs, us, t, Nat.add(n, Nat.add(i, 1n)), d):
  (r, _) = p
  jobs.on(cs, bs, us, t, n, c, Nat.add(i, 1n), d, h, last(i, bs, Ss.Call.step(bs, c), s, Ss.Call.step(bs, d), r, e), good, over)

def job.same(+cs: Cuts(), +bs: M.Bs(), o: Pa.Offer, +n: Nat, +c: Ss.Call, +d: Ss.Call, h: Sa.Job.at(cs, bs, o, n, c), +e: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}) -> Sa.Job.at(cs, bs, o, n, d):
  match o:
    case Pa.Offer{+f, +vs, +hs}:
      (+g, (a, r)) = h
      (g, (a, Equal.trans(Fl.Step, Fl.State.run(n, bs, Start(bs, g, vs)), Ss.Call.step(bs, c), Ss.Call.step(bs, d), r, e)))

# FACT: c does the same as d
def same(+cs: Cuts(), +bs: M.Bs(), +us: Us(), +t: U32, +n: Nat, +c: Ss.Call, +d: Ss.Call, h: Sa.Jobs.at(cs, bs, us, t, n, c), +e: {Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, +good: Ss.T(Ss.Call.is_good(d)), +over: Ss.T(Sa.Call.over(d))) -> Sa.Jobs.at(cs, bs, us, t, n, d):
  (+o, (a, (j, _))) = h
  (o, (a, (job.same(cs, bs, o, n, c, d, j, e), (good, over))))

# Wrong calls
# -----------

def job.wrong(+cs: Cuts(), +bs: M.Bs(), o: Pa.Offer, +n: Nat, +c: Ss.Call, +i: Nat, h: Sa.Job.at(cs, bs, o, n, c), +e: {Fl.State.run(i, bs, Ss.Call.step(bs, c)) == Fl.Step.wrong{} : Fl.Step}) -> Sa.Job.wrong(cs, bs, o):
  match o:
    case Pa.Offer{+f, +vs, _}:
      (+g, (a, r)) = h
      (g, (Nat.add(n, i), (a, on(n, i, bs, Start(bs, g, vs), Ss.Call.step(bs, c), Fl.Step.wrong{}, r, e))))

def wrong.of(+cs: Cuts(), +bs: M.Bs(), +us: Us(), +t: U32, +n: Nat, +c: Ss.Call, +i: Nat, h: Sa.Jobs.at(cs, bs, us, t, n, c), +e: {Fl.State.run(i, bs, Ss.Call.step(bs, c)) == Fl.Step.wrong{} : Fl.Step}) ->
  Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, k) == Some{o} : Maybe<&2, Pa.Offer>}, Sa.Job.wrong(cs, bs, o)))):
  (+o, (a, (j, _))) = h
  (t, (o, (a, job.wrong(cs, bs, o, n, c, i, j, e))))

def role.wrong(+x: Ss.Fix, +gs: List<&2, Nt.Fun>, +b: Nat, +s: Sl2.Slots, +cs: Cuts(), +us: Us(),
  h: Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, k) == Some{o} : Maybe<&2, Pa.Offer>}, Sa.Job.wrong(cs, Ss.Fix.bs(x), o))))) -> Hp.Ex(U32, k => Hp.Ex(Pa.Offer, o => Gc.And({Ro.Table.get(~Pa.Offer, us, k) == Some{o} : Maybe<&2, Pa.Offer>},
    Gc.Alt(Sa.Job.wrong(cs, Ss.Fix.bs(x), o), Gc.Alt(Sa.Job.loose(cs, Ss.Fix.bs(x), o), Sa.Offer.mixed(o)))))):
  (+k, (+o, (a, w))) = h
  (k, (o, (a, Inl{w})))

def Role.jobs(r: Sa.Role, +us: Us(), +t: U32, +n: Nat, +c: Ss.Call) -> Data:
  match r:
    case Sa.Role{x, _, _, _, cs, _}:
      Sa.Jobs.at(cs, Ss.Fix.bs(x), us, t, n, c)

def Role.wrongs(r: Sa.Role, +c: Ss.Call) -> Data:
  match r:
    case Sa.Role{+x, _, _, _, _, _}:
      Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c))

# FACT: Flow is wrong from c on (Ss.Ends.wrong)
def wrong(r: Sa.Role, +us: Us(), +t: U32, +n: Nat, +c: Ss.Call, h: Role.jobs(r, us, t, n, c), w: Role.wrongs(r, c)) -> Sa.Works.wrong(r, us):
  match r:
    case Sa.Role{+x, +gs, +b, +s, +cs, +q}:
      (+i, e) = w
      role.wrong(x, gs, b, s, cs, us, wrong.of(cs, Ss.Fix.bs(x), us, t, n, c, i, h, e))

# The frames of the next call
# ---------------------------

def nil.has(vs: Fl.Val, +v: Fl.Val, h: Ss.T(Sa.Val.is_nil(vs))) -> Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, vs}, Nil{})):
  match vs:
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.lab{+a0}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.lab{a0}}, Nil{})), h)
    case Fl.Val.rfl{}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.rfl{}}, Nil{})), h)
    case Fl.Val.opq{}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.opq{}}, Nil{})), h)
    case Fl.Val.tup{+a0, +a1, +a2}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.tup{a0, a1, a2}}, Nil{})), h)
    case Fl.Val.ctor{+a0, +a1}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.ctor{a0, a1}}, Nil{})), h)
    case Fl.Val.nat{+a0}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.nat{a0}}, Nil{})), h)
    case Fl.Val.u32{+a0}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.u32{a0}}, Nil{})), h)
    case Fl.Val.word{+a0, +a1}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.word{a0, a1}}, Nil{})), h)
    case Fl.Val.odd{+a0}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.odd{a0}}, Nil{})), h)
    case Fl.Val.fun{+a0, +a1}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.fun{a0, a1}}, Nil{})), h)
    case Fl.Val.exp{+a0, +a1}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.exp{a0, a1}}, Nil{})), h)
    case Fl.Val.con{+a0, +a1}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, Fl.Val.con{a0, a1}}, Nil{})), h)

def give.over.one(z: Bool, +v: Fl.Val, +f: Nt.Fn, +vs: Fl.Val, rest: List<&2, Fl.Frame>, +e: {Sa.Fn.is_hook(f) == z : Bool}, h: Ss.T(Sa.Frames.over(Con{Fl.Frame{f, vs}, rest}))) -> Ss.T(Bool.pick(Bool, z, Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, vs}, rest), Sa.Frames.over(rest))):
  match z rest:
    case True{} Nil{}:
      nil.has(vs, v, K.and.r(Sa.Fn.is_hook(f), Sa.Val.is_nil(vs), h))
    case False{} Nil{}:
      K.ft(Ss.T(False{}), Equal.trans(Bool, True{}, Sa.Fn.is_hook(f), False{}, Equal.sym(Bool, Sa.Fn.is_hook(f), True{}, K.and.l(Sa.Fn.is_hook(f), Sa.Val.is_nil(vs), h)), e))
    case True{} Con{+g, +more}:
      K.ff(Ss.T(Sa.Hook.has(Fl.Way.frame{}, Fl.Val.con{v, vs}, Con{g, more})), (%e : Ss.T(Bool.not(_)); K.and.l(Bool.not(Sa.Fn.is_hook(f)), Sa.Frames.over(Con{g, more}), h)))
    case False{} Con{+g, +more}:
      K.and.r(Bool.not(Sa.Fn.is_hook(f)), Sa.Frames.over(Con{g, more}), h)

# a value that comes to the frames fs over the hook
def give.over(+v: Fl.Val, fs: List<&2, Fl.Frame>, h: Ss.T(Sa.Frames.over(fs))) -> Ss.T(Sa.Call.over(Ss.Give.call(v, fs))):
  match fs:
    case Nil{}:
      h
    case Con{Fl.Frame{+f, +vs}, +rest}:
      give.over.one(Sa.Fn.is_hook(f), v, f, vs, rest, {==}, h)
