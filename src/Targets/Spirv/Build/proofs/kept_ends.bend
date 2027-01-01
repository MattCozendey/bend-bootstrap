# The ways in which the code of a call ends, for a run that keeps a rule
# ======================================================================
#
# Ends of lane/sim_spec.bend and Round of lane/sim_round.bend, where the end with no memory is said of a run that keeps the rule nr. FACTS ends.up, round.up: what is known of a run up to its first jump with one rule holds with each rule
# that allows more.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/roles/proofs/closed.bend as Cl
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_more.bend as Cm
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ../../../../Compiler/Native/proofs/checked_leg.bend as Clg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_below.bend as Be
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./lane/sim_spec.bend as Ss9Q
import ./lane/sim_round.bend as Rd9Q

# The function that comes after a jump
# ------------------------------------

def last.fn(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), +p: Nat, +f: Nt.Fn, +us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cm.Sub(Pc.Fn.run(o, p, f, us, s, fs), Pc.Fn.run(o2, p, f, us, s, fs)):
  Cm.r.code(Nt.Fun.code(Ck.Plain.find(o, fs, f), List.length(&2, Nt.Wd, us)), Nt.Fun.code(Ck.Plain.find(o2, fs, f), List.length(&2, Nt.Wd, us)), Cm.s.code(o, o2, mo, fs, f, List.length(&2, Nt.Wd, us)), c => Ck.Ins.run(o, p, c, us, s, fs), c => Ck.Ins.run(o2, p, c, us, s, fs), +c => Cm.ins(o, o2, mo, p, c, us, s, fs))

def last.goto(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), +p: Nat, us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cm.Sub(Clg.Last.goto(o, p, us, s, fs), Clg.Last.goto(o2, p, us, s, fs)):
  match us:
    case Con{+x, +ws}:
      Cm.r.goto.at(Ck.Plain.named(o, fs, Nt.Wd.fn(x)), Ck.Plain.named(o2, fs, Nt.Wd.fn(x)), Cm.s.named(o, o2, mo, fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Ck.Ins.run(o, p, b, ws, s, fs), b => Ck.Ins.run(o2, p, b, ws, s, fs), +b => Cm.ins(o, o2, mo, p, b, ws, s, fs))
    case Nil{}:
      Inl{{==}}

def last.head(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), w: Nt.Wd, +p: Nat, +us: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cm.Sub(Clg.Last.head(o, w, p, us, s, fs), Clg.Last.head(o2, w, p, us, s, fs)):
  match w:
    case Nt.Wd.fun{+f}:
      last.fn(o, o2, mo, p, f, us, s, fs)
    case Nt.Wd.none{}:
      last.goto(o, o2, mo, p, us, s, fs)
    case Nt.Wd.ptr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.ctor{_}:
      Inr{{==}}
    case Nt.Wd.odd{_}:
      Inr{{==}}
    case Nt.Wd.lab{_}:
      Inr{{==}}
    case Nt.Wd.rfl{}:
      Inr{{==}}
    case Nt.Wd.opq{}:
      Inr{{==}}
    case Nt.Wd.nil{}:
      Inr{{==}}
    case Nt.Wd.nat{_}:
      Inr{{==}}
    case Nt.Wd.word{_, _}:
      Inr{{==}}
    case Nt.Wd.u32{_}:
      Inr{{==}}
    case Nt.Wd.exp{_}:
      Inr{{==}}
    case Nt.Wd.hdr{_, _}:
      Inr{{==}}
    case Nt.Wd.fwd{_}:
      Inr{{==}}
    case Nt.Wd.adr{_}:
      Inr{{==}}
    case Nt.Wd.num{_}:
      Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.flat{_, _}:
      Inr{{==}}
    case Nt.Wd.slot{_, _}:
      Inr{{==}}
    case Nt.Wd.raw{_}:
      Inr{{==}}

def last.at(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Cm.Sub(Clg.Last.at(o, n, ws, s, fs), Clg.Last.at(o2, n, ws, s, fs)):
  match n ws:
    case 0n _:
      Inr{{==}}
    case 1n+(+p) Con{+w, +us}:
      last.head(o, o2, mo, w, p, us, s, fs)
    case 1n+(+p) Nil{}:
      Inr{{==}}

def last.wd(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), w: Nt.Wd, +s: Nt.State, +fs: P.Fs()) -> Cm.Sub(Clg.Last.wd(o, w, s, fs), Clg.Last.wd(o2, w, s, fs)):
  match w:
    case Nt.Wd.flat{+ws, +n}:
      last.at(o, o2, mo, n, ws, s, fs)
    case Nt.Wd.ptr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.ctor{_}:
      Inr{{==}}
    case Nt.Wd.odd{_}:
      Inr{{==}}
    case Nt.Wd.lab{_}:
      Inr{{==}}
    case Nt.Wd.rfl{}:
      Inr{{==}}
    case Nt.Wd.opq{}:
      Inr{{==}}
    case Nt.Wd.nil{}:
      Inr{{==}}
    case Nt.Wd.nat{_}:
      Inr{{==}}
    case Nt.Wd.word{_, _}:
      Inr{{==}}
    case Nt.Wd.u32{_}:
      Inr{{==}}
    case Nt.Wd.fun{_}:
      Inr{{==}}
    case Nt.Wd.exp{_}:
      Inr{{==}}
    case Nt.Wd.none{}:
      Inr{{==}}
    case Nt.Wd.hdr{_, _}:
      Inr{{==}}
    case Nt.Wd.fwd{_}:
      Inr{{==}}
    case Nt.Wd.adr{_}:
      Inr{{==}}
    case Nt.Wd.num{_}:
      Inr{{==}}
    case Nt.Wd.arr{_, _, _, _}:
      Inr{{==}}
    case Nt.Wd.slot{_, _}:
      Inr{{==}}
    case Nt.Wd.raw{_}:
      Inr{{==}}

# FACT
def last(+o: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o, o2), r: Nt.Res, +fs: P.Fs()) -> Cm.Sub(Clg.Last(o, r, fs), Clg.Last(o2, r, fs)):
  match r:
    case Nt.Res.ret{+w, +s}:
      last.wd(o, o2, mo, w, s, fs)
    case Nt.Res.trap{}:
      Inr{{==}}
    case Nt.Res.more{}:
      Inr{{==}}
    case Nt.Res.wrong{}:
      Inr{{==}}

# Results
# -------

def is_wrong(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.wrong{}:
      True{}
    case _:
      False{}

def no(-G: Data, +r: Nt.Res, +f: {is_wrong(r) == False{} : Bool}, e: {Nt.Res.wrong{} == r : Nt.Res}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, is_wrong(r), False{}, Equal.cong(Nt.Res, Bool, z => is_wrong(z), Nt.Res.wrong{}, r, e), f))

def ret.sub(+a: Nt.Res, +b: Nt.Res, +w: Nt.Wd, +t: Nt.State, +e: {a == Nt.Res.ret{w, t} : Nt.Res}, h: Cm.Sub(a, b)) -> {b == Nt.Res.ret{w, t} : Nt.Res}:
  match h:
    case Inl{+z}:
      no({b == Nt.Res.ret{w, t} : Nt.Res}, Nt.Res.ret{w, t}, {==}, Equal.trans(Nt.Res, Nt.Res.wrong{}, a, Nt.Res.ret{w, t}, Cm.bad.wrong(a, z), e))
    case Inr{+z}:
      Equal.trans(Nt.Res, b, a, Nt.Res.ret{w, t}, Equal.sym(Nt.Res, a, b, z), e)

def leg.not(+p: Nat, o: Ss.Go, +ws: List<&2, Nt.Wd>, +s: Nt.State) -> {is_wrong(Ss9Q.Go.leg(p, o, ws, s)) == False{} : Bool}:
  match o:
    case Ss.Go.jump{_}:
      {==}
    case Ss.Go.goto{_}:
      {==}

def call.no(+o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, -G: Data, h: Ss9Q.Is.call(o, gs, h0, x, c, p, Nt.Res.wrong{})) -> G:
  match h:
    case Tuple{+go, Tuple{+ws, Tuple{+i, Tuple{+e, _}}}}:
      no(G, Ss9Q.Go.leg(p, go, ws, SsQ.Here.state(o, i)), leg.not(p, go, ws, SsQ.Here.state(o, i)), e)

# The ends
# --------

def Ends.memory(+nr: Ck.Rule, +gs: Cl.Funs(), x: Ss.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Clg.Last(nr, r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.Alt({Hp.Lim.is_none(Ss.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Ss.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Ss.Is.large(u))))))

def memory.more(+o1: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o1, o2), +gs: Cl.Funs(), +x: Ss.Fix, +t: Fl.Step, +r: Nt.Res, h: Ends.memory(o1, gs, x, t, r)) -> Ends.memory(o2, gs, x, t, r):
  match h:
    case Tuple{Tuple{+s, +e}, w}:
      ((s, ret.sub(Clg.Last(o1, r, gs), Clg.Last(o2, r, gs), Nt.Status.memory(), s, e, last(o1, o2, mo, r, gs))), w)

def Ends(+nr: Ck.Rule, +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, t), Gc.Alt(Ss9Q.Ends.stuck(gs, x, t, r), Gc.Alt(Ss.Ends.more(b, n, r), Gc.Alt(Ends.memory(nr, gs, x, t, r), Ss9Q.Ends.call(o, gs, h0, x, k, n, t, r)))))

# with a rule that allows more
def ends.more(+o1: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o1, o2), +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res, h: Ends(o1, o, gs, h0, x, b, k, n, t, r)) -> Ends(o2, o, gs, h0, x, b, k, n, t, r):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{memory.more(o1, o2, mo, gs, x, t, r, g)}}}}
    case Inr{Inr{Inr{Inr{g}}}}:
      Inr{Inr{Inr{Inr{g}}}}

# a run that is wrong ends in no other way
def ends.wrong(+nr: Ck.Rule, +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, h: Ends(nr, o, gs, h0, x, b, k, n, t, Nt.Res.wrong{})) -> Ss.Ends.wrong(x, t):
  match h:
    case Inl{g}:
      g
    case Inr{Inl{Tuple{_, Inl{Tuple{+s, e}}}}}:
      no(Ss.Ends.wrong(x, t), Leg.done(Nt.Status.none(), s), {==}, e)
    case Inr{Inl{Tuple{_, Inr{e}}}}:
      no(Ss.Ends.wrong(x, t), Nt.Res.trap{}, {==}, e)
    case Inr{Inr{Inl{Tuple{e, _}}}}:
      no(Ss.Ends.wrong(x, t), Nt.Res.more{}, {==}, e)
    case Inr{Inr{Inr{Inl{Tuple{Tuple{+s, e}, _}}}}}:
      no(Ss.Ends.wrong(x, t), Nt.Res.ret{Nt.Status.memory(), s}, {==}, e)
    case Inr{Inr{Inr{Inr{Tuple{+i, Tuple{+s, Tuple{+c, Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{_, g}}}}}}}}}}}}:
      call.no(o, gs, h0, x, c, p, Ss.Ends.wrong(x, t), g)

# FACT: from the run up to its first jump with the rule o1 to that with o2
def ends.up(+o1: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o1, o2), +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r1: Nt.Res, +r2: Nt.Res, s: Cm.Sub(r1, r2), +h: Ends(o1, o, gs, h0, x, b, k, n, t, r1)) -> Ends(o2, o, gs, h0, x, b, k, n, t, r2):
  match s:
    case Inl{+e}:
      Inl{ends.wrong(o1, o, gs, h0, x, b, k, n, t, (%Equal.sym(Nt.Res, Nt.Res.wrong{}, r1, Cm.bad.wrong(r1, e)) : Ends(o1, o, gs, h0, x, b, k, n, t, _); h))}
    case Inr{+e}:
      %e : Ends(o2, o, gs, h0, x, b, k, n, t, _)
      ends.more(o1, o2, mo, o, gs, h0, x, b, k, n, t, r1, h)

def Round(+nr: Ck.Rule, +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Ss9Q.Ends.stuck(gs, x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ends.memory(nr, gs, x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Gc.And(Be.Keeps(Ss.Fix.bs(x), c), Rd9Q.Round.next(o, gs, h0, x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r)), Rd9Q.Round.pass(o, gs, h0, x, k, n, c, r))))))

# with a rule that allows more
def round.more(+o1: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o1, o2), +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res, h: Round(o1, o, gs, h0, x, b, k, n, c, r)) -> Round(o2, o, gs, h0, x, b, k, n, c, r):
  match h:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{memory.more(o1, o2, mo, gs, x, Ss.Call.step(Ss.Fix.bs(x), c), r, g)}}}}
    case Inr{Inr{Inr{Inr{g}}}}:
      Inr{Inr{Inr{Inr{g}}}}

# a run that is wrong ends in no other way
def round.wrong(+nr: Ck.Rule, +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, h: Round(nr, o, gs, h0, x, b, k, n, c, Nt.Res.wrong{})) -> Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)):
  match h:
    case Inl{g}:
      g
    case Inr{Inl{Tuple{_, Inl{Tuple{+s, e}}}}}:
      no(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Leg.done(Nt.Status.none(), s), {==}, e)
    case Inr{Inl{Tuple{_, Inr{e}}}}:
      no(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Nt.Res.trap{}, {==}, e)
    case Inr{Inr{Inl{Tuple{e, _}}}}:
      no(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Nt.Res.more{}, {==}, e)
    case Inr{Inr{Inr{Inl{Tuple{Tuple{+s, e}, _}}}}}:
      no(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Nt.Res.ret{Nt.Status.memory(), s}, {==}, e)
    case Inr{Inr{Inr{Inr{Inl{Tuple{_, Tuple{+i, Tuple{+s, Tuple{+d, Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, g}}}}}}}}}}}}}}}:
      call.no(o, gs, h0, x, d, p, Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), g)
    case Inr{Inr{Inr{Inr{Inr{Tuple{+d, Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, g}}}}}}}}}}}}:
      call.no(o, gs, h0, x, d, p, Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), g)

# FACT: from the run up to its first jump with the rule o1 to that with o2
def round.up(+o1: Ck.Rule, +o2: Ck.Rule, +mo: Cm.More(o1, o2), +o: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r1: Nt.Res, +r2: Nt.Res, s: Cm.Sub(r1, r2), +h: Round(o1, o, gs, h0, x, b, k, n, c, r1)) -> Round(o2, o, gs, h0, x, b, k, n, c, r2):
  match s:
    case Inl{+e}:
      Inl{round.wrong(o1, o, gs, h0, x, b, k, n, c, (%Equal.sym(Nt.Res, Nt.Res.wrong{}, r1, Cm.bad.wrong(r1, e)) : Round(o1, o, gs, h0, x, b, k, n, c, _); h))}
    case Inr{+e}:
      %e : Round(o2, o, gs, h0, x, b, k, n, c, _)
      round.more(o1, o2, mo, o, gs, h0, x, b, k, n, c, r1, h)

