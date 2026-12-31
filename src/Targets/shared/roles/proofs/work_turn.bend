# One round of a call of a helper
# ===============================
#
# Turn is what the low language does with a call c of the program that has its room: Round of any/sim_round.bend, and what stays in the heap (After of
# run_keeps.bend). FACT turn: then this is an end of a stretch (Work.next of steps.bend), or c does the same as a call d, which is nearer to a block.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_round.bend as Rd
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Then
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ./frames_over.bend as Fo
import ./job_next.bend as Jn
import ./run_keeps.bend as Rk
import ./state.bend as Sa
import ./steps.bend as St
import ./talk_held.bend as Th
import ./work_round.bend as Wd

def Step(+r: Sa.Role, +c: Ss.Call) -> Fl.Step:
  Ss.Call.step(Wd.Role.bs(r), c)

# steps of Flow, and the next call d
def Moves(+r: Sa.Role, +k0: Nat, +h0: Ss.Here, +b: Nat, +n: Nat, +c: Ss.Call, +e: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Wd.Role.bs(r), Step(r, c), s), Gc.And({Fl.State.step(Wd.Role.bs(r), s) == Step(r, d) : Fl.Step},
    Gc.And(Then.Ends.in(s, d), Gc.And(St.Fuel(b, n, p), Wd.Comes(r, k0, h0, d, p, e)))))))))

# no step of Flow
def Passes(+r: Sa.Role, +k0: Nat, +h0: Ss.Here, +b: Nat, +n: Nat, +c: Ss.Call, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Step(r, c) == Step(r, d) : Fl.Step}, Gc.And(Then.Goes.over(c, d), Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), Gc.And(St.Fuel(b, n, p), Wd.Comes(r, k0, h0, d, p, e)))))))

def Turn(+r: Sa.Role, +k0: Nat, +h0: Ss.Here, +b: Nat, +n: Nat, +c: Ss.Call, +e: Nt.Res) -> Data:
  Gc.Alt(Jn.Role.wrongs(r, c), Gc.Alt(St.Gives.up(e), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(Moves(r, k0, h0, b, n, c, e), Passes(r, k0, h0, b, n, c, e)))))

# The end of a round
# ------------------

# the helper is at a call that does the same as c
def Passed(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), Gc.And(Ss.T(Sa.Call.over(d)), Gc.And(St.Fuel(b, n, p), Wd.At(r, t, us, k, o, i, d, ds, vs, qs, p, e))))))

def Turned(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Either<&2, &2, St.Work.next(r, t, us, St.Runs.near(qs, i), b, n, e), Passed(r, t, us, k, o, i, c, ds, vs, qs, b, n, e)>

def wrongs.of(r: Sa.Role, +c: Ss.Call, +m: Nat, e: {Fl.State.run(m, Wd.Role.bs(r), Ss.Call.step(Wd.Role.bs(r), c)) == Fl.Step.wrong{} : Fl.Step}) -> Jn.Role.wrongs(r, c):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (m, e)

def over.of(r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, h: Jn.Role.jobs(r, us, k, i, c)) -> Ss.T(Sa.Call.over(c)):
  match r:
    case Sa.Role{_, _, _, _, _, _}:
      (_, (_, (_, (_, v)))) = h
      v

def own.of(c: Ss.Call, h: St.Call.is_own(c)) -> Fo.Own.call(c):
  match c:
    case Ss.Call.done{_}:
      h
    case Ss.Call.block{_, _, _, _}:
      h
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}

def path.run(+i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State, h: Ss.Path(i, bs, t, s)) -> {Fl.State.run(i, bs, t) == Fl.Step.next{s} : Fl.Step}:
  (e, _) = h
  e

def moved(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +k0: Nat, +cv: Rk.Covers(k0, Rk.Role.slots(r)), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +i2: Nat, +s: Fl.State, +d: Ss.Call, +b: Nat, +n: Nat, +p: Nat, +e: Nt.Res, +ph: Ss.Path(i2, Wd.Role.bs(r), Step(r, c), s), +st: {Fl.State.step(Wd.Role.bs(r), s) == Step(r, d) : Fl.Step}, +fu: St.Fuel(b, n, p), +z: Wd.Comes(r, k0, h, d, p, e), v: Fo.Next(Wd.Role.bs(r), d)) ->
  Turned(r, t, us, k, o, i, c, ds, vs, qs, b, n, e):
  match v:
    case Inl{+over}:
      Inl{Inr{Inr{Inr{Inl{Wd.further(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, k0, cv, i2, s, d, b, n, p, e, w, ph, st, over, fu, z)}}}}}
    case Inr{+x}:
      Inl{Inl{Jn.wrong(r, us, k, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w), wrongs.of(r, c, Nat.add(i2, 1n), Jn.last(i2, Wd.Role.bs(r), Step(r, c), s, Fl.Step.wrong{}, path.run(i2, Wd.Role.bs(r), Step(r, c), s, ph), Equal.trans(Fl.Step, Fl.State.step(Wd.Role.bs(r), s), Step(r, d), Fl.Step.wrong{}, st, x))))}}

def same(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +k0: Nat, +cv: Rk.Covers(k0, Rk.Role.slots(r)), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +d: Ss.Call, +b: Nat, +n: Nat, +p: Nat, +e: Nt.Res, +st: {Step(r, c) == Step(r, d) : Fl.Step}, +lt: Gc.Lt(Rd.Call.rank(d), Rd.Call.rank(c)), +fu: St.Fuel(b, n, p), +z: Wd.Comes(r, k0, h, d, p, e), v: Fo.Next(Wd.Role.bs(r), d)) ->
  Turned(r, t, us, k, o, i, c, ds, vs, qs, b, n, e):
  match v:
    case Inl{+over}:
      Inr{(d, (p, (lt, (over, (fu, Wd.passed(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, k0, cv, d, p, e, w, st, over, z))))))}
    case Inr{+x}:
      Inl{Inl{Jn.wrong(r, us, k, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w), wrongs.of(r, c, 0n, Equal.trans(Fl.Step, Fl.State.run(0n, Wd.Role.bs(r), Step(r, c)), Step(r, c), Fl.Step.wrong{}, Jn.run.none(Wd.Role.bs(r), Step(r, c)), Equal.trans(Fl.Step, Step(r, c), Step(r, d), Fl.Step.wrong{}, st, x))))}}

# FACT
def turn(+r: Sa.Role, +t: Ro.Talk, +us: Wd.Us(), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: Wd.Calls(), +vs: Wd.Vals(), +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +k0: Nat, +cv: Rk.Covers(k0, Rk.Role.slots(r)), +w: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h),
  +F: Fo.Ready(Wd.Role.bs(r)), +own: Fo.Own.call(c), +b: Nat, +n: Nat, +e: Nt.Res, z: Turn(r, k0, h, b, n, c, e)) -> Turned(r, t, us, k, o, i, c, ds, vs, qs, b, n, e):
  match z:
    case Inl{x}:
      Inl{Inl{Jn.wrong(r, us, k, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w), x)}}
    case Inr{Inl{x}}:
      Inl{Inr{Inr{Inl{x}}}}
    case Inr{Inr{Inl{x}}}:
      Inl{Inr{Inl{x}}}
    case Inr{Inr{Inr{Inl{Tuple{+i2, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{+ph, Tuple{+st, Tuple{+en, Tuple{+fu, +cm}}}}}}}}}}}}:
      moved(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, k0, cv, w, i2, s, d, b, n, p, e, ph, st, fu, cm,
        Fo.next(c, Wd.Role.bs(r), F, over.of(r, t, us, k, o, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w)), own, i2, s, d, ph, en))
    case Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+p, Tuple{+st, Tuple{+go, Tuple{+lt, Tuple{+fu, +cm}}}}}}}}}}:
      same(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, k0, cv, w, d, b, n, p, e, st, lt, fu, cm, Fo.same(c, Wd.Role.bs(r), F, over.of(r, t, us, k, o, i, c, Wd.jobs.of(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, w)), d, go))
