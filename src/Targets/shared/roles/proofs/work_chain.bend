# roles: the stretches of a step of a helper, one after the other
# ===============================================================
#
# After its row a helper runs calls until its step ends. Each stretch of steps.bend ends the step or comes to the next one. The chain is
# for one list us of calls. z: with this many steps of Flow each call of us has ended, when this is known; then the chain has a bound.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../worker.bend as Wo
import ./talk_held.bend as Th
import ./state.bend as Sa
import ../../../Wasm/tuning.bend as Tune
import ./steps.bend as Sp
import ./main_end_spec.bend as Me
import ./work_near.bend as Ne
import ../../../../Compiler/Native/proofs/same.bend as Sm
import ../cut.bend as Cu

# A premise
# ---------

# the step ends, or one of us is wrong
def Stops(+r: Sa.Role, +us: Ro.Table(Pa.Offer), +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Sp.Gives.up(e)))

def Role.bs(r: Sa.Role) -> List<&2, Fl.Block>:
  Ss.Fix.bs(Sa.Role.fix(r))

def Goes(+r: Sa.Role, +c: Ss.Call) -> Bool:
  Sp.Step.is_next(Ss.Call.step(Role.bs(r), c))

# THE LAWS OF THE STRETCHES, once. A template can not take them: its general copy would have the types of another instance
def Laws(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat) -> Type:
  Sp.Next.law(~memory, ~limits, ~steps) & Sp.Reply.law(~memory, ~limits, ~steps) & Sp.Refuse.law(~memory, ~limits, ~steps) & Sp.Work.block.law(~memory, ~limits, ~steps) & Sp.Finish.law(~memory, ~limits, ~steps) & Sp.Stuck.law(~memory, ~limits, ~steps)

# and n times, since a function can be used only once
def Many(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+m: Laws(~memory, ~limits, ~steps) & Many(~memory, ~limits, ~steps, m)

# The two kinds of calls
# ----------------------

# the call of the hook has the value of the call that runs, and no other frame
def Split(+c: Ss.Call) -> Data:
  Gc.Alt(Sp.Call.is_own(c), Hp.Ex(Fl.Val, v => {c == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}))

def hook.is(w: Fl.Way, vs: Fl.Val, fs: List<&2, Fl.Frame>, h: Ss.T(Sa.Hook.has(w, vs, fs))) -> Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), w, vs, fs} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}):
  match w vs fs h:
    case Fl.Way.run{} +vs1 +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.run{}, vs1, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.fun{+d} +vs1 +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.fun{d}, vs1, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.exp{} +vs1 +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.exp{}, vs1, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.lab{+x0} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.lab{x0}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.rfl{} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.rfl{}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.opq{} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.opq{}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.tup{+x0, +x1, +x2} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.tup{x0, x1, x2}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.ctor{+x0, +x1} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.ctor{x0, x1}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.nat{+x0} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.nat{x0}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.u32{+x0} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.u32{x0}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.word{+x0, +x1} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.word{x0, x1}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.odd{+x0} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.odd{x0}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.fun{+x0, +x1} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.fun{x0, x1}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.exp{+x0, +x1} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.exp{x0, x1}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.nil{} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.nil{}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.lab{+x0}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.lab{x0}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.rfl{}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.rfl{}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.opq{}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.opq{}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.tup{+x0, +x1, +x2}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.tup{x0, x1, x2}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.ctor{+x0, +x1}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.ctor{x0, x1}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.nat{+x0}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.nat{x0}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.u32{+x0}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.u32{x0}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.word{+x0, +x1}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.word{x0, x1}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.odd{+x0}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.odd{x0}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.fun{+x0, +x1}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.fun{x0, x1}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.exp{+x0, +x1}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.exp{x0, x1}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.con{+x0, +x1}} +fs1 h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.con{x0, x1}}, fs1} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.nil{}} Nil{} _: (z, {==})
    case Fl.Way.frame{} Fl.Val.con{+z, Fl.Val.nil{}} Con{+g, +more} h1: K.ff(Hp.Ex(Fl.Val, v => {Ss.Call.block{Cu.Hook.fn(), Fl.Way.frame{}, Fl.Val.con{z, Fl.Val.nil{}}, Con{g, more}} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}), h1)

def split.if(b: Bool, +f: Nt.Fn, +w: Fl.Way, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {Sa.Fn.is_hook(f) == b : Bool}, h: Ss.T(Bool.pick(Bool, b, Sa.Hook.has(w, vs, fs), Sa.Frames.over(fs)))) -> Split(Ss.Call.block{f, w, vs, fs}):
  match b e h:
    case True{} +e1 h1: Inr{(%Equal.sym(Nt.Fn, f, Cu.Hook.fn(), Sm.fn.eq(f, Cu.Hook.fn(), e1)) : Hp.Ex(Fl.Val, v => {Ss.Call.block{_, w, vs, fs} == Ss.Give.call(v, [Sa.Hook.frame()]) : Ss.Call}); hook.is(w, vs, fs, h1))}
    case False{} e1 _: Inl{e1}

def split(c: Ss.Call, h: Ss.T(Sa.Call.over(c))) -> Split(c):
  match c h:
    case Ss.Call.done{+v} h1: K.ff(Split(Ss.Call.done{v}), h1)
    case Ss.Call.block{+f, +w, +vs, +fs} h1: split.if(Sa.Fn.is_hook(f), f, w, vs, fs, {==}, h1)
    case Ss.Call.eval{_, _} _: Inl{Unit{}}
    case Ss.Call.apply{_, _, _, _} _: Inl{Unit{}}
    case Ss.Call.call{_, _, _, _, _} _: Inl{Unit{}}

# The end of a chain
# ------------------

# y: more than the steps of each call of us, when it is known
def Known(y: Maybe<&2, Nat>, +r: Sa.Role, +us: Ro.Table(Pa.Offer)) -> Data:
  match y:
    case None{}: Unit
    case Some{0n}: Empty
    case Some{1n+z}: Ne.Works.end(us, Sa.Role.cuts(r), Role.bs(r), z)

def Within(y: Maybe<&2, Nat>, +a: Sp.Near) -> Data:
  match y:
    case None{}: Unit
    case Some{y}: Ne.Within(y, a)

def Short(y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +n: Nat) -> Data:
  match y:
    case None{}: Unit
    case Some{y}: Gc.Lt(n, Ne.Most(y, b, a))

# the step came to Fun.finish and says what is done
def Told(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +e: Nt.Res) -> Data:
  Hp.Ex(List<&2, Th.Call>, js => Hp.Ex(Sa.Stop, c => Hp.Ex(List<&2, Th.Call>, ds => Hp.Ex(List<&2, Maybe<&2, Fl.Val>>, vs => Hp.Ex(Th.Nexts(), qs => Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, h =>
    Gc.And(Sp.Work.last(r, t, us, js, c, ds, vs, qs, w, h), Sp.Work.tells(names, prog, r, t, us, ds, vs, h, e)))))))))

# HOW A STEP OF A HELPER ENDS, for the calls us: one of them is wrong, or it has too few steps, or it gives up, or it says its message. a: how far the helper
# was with n steps left
def Ends(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Gc.And({e == Nt.Res.more{} : Nt.Res}, Short(y, b, a, n)), Gc.Alt(Sp.Gives.up(e), Told(names, prog, r, t, us, e))))

def short.first(y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +n: Nat, +h: Gc.Lt(n, b)) -> Short(y, b, a, n):
  match y:
    case None{}: Unit{}
    case Some{+y}: Ne.most.first(y, b, a, n, h)

def short.back(y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +c: Sp.Near, +n: Nat, +m: Nat, +w: Within(y, a), +p: Ne.Plain(c), +l: Sp.Near.less(a, c), f: Sp.Fuel(b, n, m), h: Short(y, b, c, m)) -> Short(y, b, a, n):
  match y w f h:
    case None{} _ _ _: Unit{}
    case Some{+y} +w1 Tuple{_, +fuel} +h1: Ne.most.back(y, b, a, c, n, m, Ne.left.less(y, a, c, w1, p, l), fuel, h1)

def back.at(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +c: Sp.Near, +n: Nat, +m: Nat, +e: Nt.Res, +w: Within(y, a), +p: Ne.Plain(c), +l: Sp.Near.less(a, c), +f: Sp.Fuel(b, n, m),
  h: Ends(names, prog, r, t, us, y, b, c, m, e)) -> Ends(names, prog, r, t, us, y, b, a, n, e):
  match h:
    case Inl{h1}: Inl{h1}
    case Inr{Inl{Tuple{em, s}}}: Inr{Inl{(em, short.back(y, b, a, c, n, m, w, p, l, f, s))}}
    case Inr{Inr{h1}}: Inr{Inr{h1}}

# FACT: the end of the chain after a stretch is the end of the chain before it
def back(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +c: Sp.Near, +n: Nat, +m: Nat, +e: Nt.Res, +e2: Nt.Res, +eq: {e == e2 : Nt.Res}, +w: Within(y, a), +p: Ne.Plain(c), +l: Sp.Near.less(a, c), +f: Sp.Fuel(b, n, m),
  h: Ends(names, prog, r, t, us, y, b, c, m, e2)) -> Ends(names, prog, r, t, us, y, b, a, n, e):
  %Equal.sym(Nt.Res, e, e2, eq) : Ends(names, prog, r, t, us, y, b, a, n, _)
  back.at(names, prog, r, t, us, y, b, a, c, n, m, e2, w, p, l, f, h)

def stops.ends(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +b: Nat, +a: Sp.Near, +n: Nat, +e: Nt.Res, h: Stops(r, us, b, n, e)) -> Ends(names, prog, r, t, us, y, b, a, n, e):
  match h:
    case Inl{h1}: Inl{h1}
    case Inr{Inl{Tuple{em, +lt}}}: Inr{Inl{(em, short.first(y, b, a, n, lt))}}
    case Inr{Inr{h1}}: Inr{Inr{Inl{h1}}}

# One stretch
# -----------

def Prog(~memory: Rt.Layout, +src: Rup.Source) -> Nt.Program:
  Rup.Source.program(~memory, src)

def runs.jobs(r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here, x: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h)) -> Sa.Jobs.at(Sa.Role.cuts(r), Role.bs(r), us, k, i, c):
  match r x:
    case Sa.Role{+x0, +gs, +b, +s, +cs, +q} Tuple{_, Tuple{Tuple{j, _}, _}}: j

def jobs.over(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +i: Nat, +c: Ss.Call, h: Sa.Jobs.at(cs, bs, us, k, i, c)) -> Ss.T(Sa.Call.over(c)):
  (_, (_, (_, (_, x)))) = h
  x

def within.runs(y: Maybe<&2, Nat>, +r: Sa.Role, +us: Ro.Table(Pa.Offer), +kn: Known(y, r, us), +k: U32, +i: Nat, +c: Ss.Call, +qs: Th.Nexts(), +j: Sa.Jobs.at(Sa.Role.cuts(r), Role.bs(r), us, k, i, c), +go: {Goes(r, c) == True{} : Bool}) -> Within(y, Sp.Runs.near(qs, i)):
  match y kn:
    case None{} _: Unit{}
    case Some{0n} x: Empty.absurd(Within(Some{0n}, Sp.Runs.near(qs, i)), x)
    case Some{1n+(+z)} +x: K.lt.succ(i, z, Ne.jobs.early(us, Sa.Role.cuts(r), Role.bs(r), z, k, i, c, x, j, go))

def within.first(y: Maybe<&2, Nat>, +r: Sa.Role, +us: Ro.Table(Pa.Offer), kn: Known(y, r, us), +qs: Th.Nexts()) -> Within(y, Sp.Runs.near(qs, 0n)):
  match y kn:
    case None{} _: Unit{}
    case Some{0n} x: Empty.absurd(Within(Some{0n}, Sp.Runs.near(qs, 0n)), x)
    case Some{1n+(+z)} _: {==}

def within.idle(y: Maybe<&2, Nat>, +qs: Th.Nexts()) -> Within(y, Sp.Idle.near(qs)):
  match y:
    case None{}: Unit{}
    case Some{_}: Unit{}

# what a stretch comes to from the call c, which is a place where Flow goes on
def Moves(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +c: Ss.Call, +a: Sp.Near, +b: Nat, +n: Nat, +e: Nt.Res) -> Data:
  Gc.Alt(Gc.Alt(Stops(r, us, b, n, e), Sp.Work.closes(r, t, us, a, b, n, e)), Gc.And({Goes(r, c) == True{} : Bool}, Sp.Work.next(r, t, us, a, b, n, e)))

def stuck.of(+r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +a: Sp.Near, +b: Nat, +n: Nat, +e: Nt.Res, h: Gc.Alt(Sa.Works.wrong(r, us), Gc.Alt(Ss.Ends.more(b, n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.closes(r, t, us, a, b, n, e))))) -> Gc.Alt(Stops(r, us, b, n, e), Sp.Work.closes(r, t, us, a, b, n, e)):
  match h:
    case Inl{x}: Inl{Inl{x}}
    case Inr{Inl{x}}: Inl{Inr{Inl{x}}}
    case Inr{Inr{Inl{x}}}: Inl{Inr{Inr{x}}}
    case Inr{Inr{Inr{x}}}: Inr{x}

def runs.kind(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, rp: Sp.Reply.law(~memory, ~limits, ~steps), bk: Sp.Work.block.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  +x: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat, s: Split(c)) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, i), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match s:
    case Inl{own}: bk(src, max, names, r, run, of, t, us, k, o, i, c, own, ds, vs, qs, g, ws, h, x, n)
    case Inr{Tuple{+v, +e}}: rp(src, max, names, r, run, of, t, us, k, o, i, v, ds, vs, qs, g, ws, h, (%e : Sa.Work.runs(r, t, us, k, o, i, _, ds, vs, qs, g, ws, h); x), n)

def runs.moves(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, rp: Sp.Reply.law(~memory, ~limits, ~steps), bk: Sp.Work.block.law(~memory, ~limits, ~steps), st: Sp.Stuck.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +c: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +g: Ss.Go, +ws: List<&2, Nt.Wd>, +h: Ss.Here,
  +x: Sa.Work.runs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h), +n: Nat, b: Bool, +e: {Goes(r, c) == b : Bool}) -> Moves(r, t, us, c, Sp.Runs.near(qs, i), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r))):
  match b e:
    case True{} +e1: Inr{(e1, runs.kind(~memory, ~limits, ~steps, rp, bk, src, max, names, r, run, of, t, us, k, o, i, c, ds, vs, qs, g, ws, h, x, n, split(c, jobs.over(Sa.Role.cuts(r), Role.bs(r), us, k, i, c, runs.jobs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, x)))))}
    case False{} e1: Inl{stuck.of(r, t, us, Sp.Runs.near(qs, i), steps(r), n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), st(src, max, names, r, run, of, t, us, k, o, i, c, ds, vs, qs, g, ws, h, x, e1, n, Ss.Go.run(n, g, ws, Ss.Here.state(h), Me.Role.funs(r)), {==}))}

def finish(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +js: List<&2, Th.Call>, +c: Sa.Stop, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +w: Nt.Wd, +h: Ss.Here, +x: Sp.Work.last(r, t, us, js, c, ds, vs, qs, w, h), +n: Nat, +e: Nt.Res,
  z: Gc.Alt(Ss.Ends.more(steps(r), n, e), Gc.Alt(Sp.Gives.up(e), Sp.Work.tells(names, Prog(~memory, src), r, t, us, ds, vs, h, e)))) -> Ends(names, Prog(~memory, src), r, t, us, y, steps(r), Sp.Last.near(qs), n, e):
  match z:
    case Inl{Tuple{em, +lt}}: Inr{Inl{(em, short.first(y, steps(r), Sp.Last.near(qs), n, lt))}}
    case Inr{Inl{h1}}: Inr{Inr{Inl{h1}}}
    case Inr{Inr{h1}}: Inr{Inr{Inr{(js, (c, (ds, (vs, (qs, (w, (h, (x, h1))))))))}}}

# The chain
# ---------

def fuel.lt(+b: Nat, +n: Nat, +m: Nat, f: Sp.Fuel(b, n, m)) -> Gc.Lt(m, n):
  (lt, _) = f
  lt

def left(+p: Nat, +n: Nat, +m: Nat, +le: Gc.Le(n, 1n+p), +lt: Gc.Lt(m, n)) -> Gc.Le(m, p):
  K.le.trans(1n+m, n, 1n+p, K.lt.le(m, n, lt), le)

def short.last(y: Maybe<&2, Nat>, +b: Nat, +qs: Th.Nexts(), +i: Nat, +us: Th.Nexts(), +n: Nat, +m: Nat, +l: Sp.Near.less(Sp.Runs.near(qs, i), Sp.Last.near(us)), f: Sp.Fuel(b, n, m), h: Short(y, b, Sp.Last.near(us), m)) -> Short(y, b, Sp.Runs.near(qs, i), n):
  match y f h:
    case None{} _ _: Unit{}
    case Some{+y} Tuple{_, +fuel} +h1: Ne.most.back(y, b, Sp.Runs.near(qs, i), Sp.Last.near(us), n, m, Ne.last.less(y, List.length(&2, Th.Next, qs), i, List.length(&2, Th.Next, us), l), fuel, h1)

def back.last(+names: B.Names, +prog: Nt.Program, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +b: Nat, +qs: Th.Nexts(), +i: Nat, +q2: Th.Nexts(), +n: Nat, +m: Nat, +e: Nt.Res, +l: Sp.Near.less(Sp.Runs.near(qs, i), Sp.Last.near(q2)), +f: Sp.Fuel(b, n, m),
  h: Ends(names, prog, r, t, us, y, b, Sp.Last.near(q2), m, e)) -> Ends(names, prog, r, t, us, y, b, Sp.Runs.near(qs, i), n, e):
  match h:
    case Inl{h1}: Inl{h1}
    case Inr{Inl{Tuple{em, s}}}: Inr{Inl{(em, short.last(y, b, qs, i, q2, n, m, l, f, s))}}
    case Inr{Inr{h1}}: Inr{Inr{h1}}

# a stretch that closes the step
def closed(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, fi: Sp.Finish.law(~memory, ~limits, ~steps), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +qs: Th.Nexts(), +i: Nat, +n: Nat, +e: Nt.Res, h: Sp.Work.closes(r, t, us, Sp.Runs.near(qs, i), steps(r), n, e)) -> Ends(names, Prog(~memory, src), r, t, us, y, steps(r), Sp.Runs.near(qs, i), n, e):
  match h:
    case Tuple{+js, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+q2, Tuple{+v, Tuple{+h1, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}:
      %Equal.sym(Nt.Res, e, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h1), eq) : Ends(names, Prog(~memory, src), r, t, us, y, steps(r), Sp.Runs.near(qs, i), n, _)
      back.last(names, Prog(~memory, src), r, t, us, y, steps(r), qs, i, q2, n, m, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h1), ls, f,
        finish(~memory, ~limits, ~steps, src, max, names, r, run, of, t, us, y, js, c, ds, vs, q2, v, h1, x1, m, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h1), fi(src, max, names, r, run, of, t, us, js, c, ds, vs, q2, v, h1, x1, m, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h1), {==})))

# a call runs: the step ends here, or the rest of the chain ends it
def from.runs(~memory: Rt.Layout, +src: Rup.Source, +names: B.Names, +r: Sa.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +y: Maybe<&2, Nat>, +kn: Known(y, r, us), +b: Nat, +k: U32, +i: Nat, +c: Ss.Call, +qs: Th.Nexts(), +m: Nat, +e: Nt.Res,
  +j: Sa.Jobs.at(Sa.Role.cuts(r), Role.bs(r), us, k, i, c), z: Moves(r, t, us, c, Sp.Runs.near(qs, i), b, m, e), close: Sp.Work.closes(r, t, us, Sp.Runs.near(qs, i), b, m, e) -> Ends(names, Prog(~memory, src), r, t, us, y, b, Sp.Runs.near(qs, i), m, e), next: Within(y, Sp.Runs.near(qs, i)) -> Sp.Work.next(r, t, us, Sp.Runs.near(qs, i), b, m, e) -> Ends(names, Prog(~memory, src), r, t, us, y, b, Sp.Runs.near(qs, i), m, e)) ->
  Ends(names, Prog(~memory, src), r, t, us, y, b, Sp.Runs.near(qs, i), m, e):
  match z:
    case Inl{Inr{h}}: close(h)
    case Inl{Inl{h}}: stops.ends(names, Prog(~memory, src), r, t, us, y, b, Sp.Runs.near(qs, i), m, e, h)
    case Inr{Tuple{+go, x}}: next(within.runs(y, r, us, kn, k, i, c, qs, j, go))(x)

# FACT: from what a stretch comes to, the step ends. s: more than the steps that are left
def chain(~memory: Rt.Layout, ~limits: Cfg.Limits, ~steps: Sa.Role -> Nat, s: Nat, laws: Many(~memory, ~limits, ~steps, s), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~memory, ~limits, src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: Sa.Works.same(Sa.Talk.work(t), us), +y: Maybe<&2, Nat>, +kn: Known(y, r, us), +a: Sp.Near, +w: Within(y, a), +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, x: Sp.Work.next(r, t, us, a, steps(r), n, e)) ->
  Ends(names, Prog(~memory, src), r, t, us, y, steps(r), a, n, e):
  match s laws le x:
    case +s1 _ _ Inl{h}: Inl{h}
    case +s1 _ _ Inr{Inl{Tuple{em, +lt}}}: Inr{Inl{(em, short.first(y, steps(r), a, n, lt))}}
    case +s1 _ _ Inr{Inr{Inl{h}}}: Inr{Inr{Inl{h}}}
    case 0n _ +l1 Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+i, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}}: K.lt.zero(Ends(names, Prog(~memory, src), r, t, us, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 1n+(+p) Tuple{Tuple{nx, Tuple{rp, Tuple{rf, Tuple{bk, Tuple{fi, st}}}}}, more} +l1 Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+i, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}}:
      back(names, Prog(~memory, src), r, t, us, y, steps(r), a, Sp.Runs.near(qs, i), n, m, e, Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), eq, w, Unit{}, ls, f,
        from.runs(~memory, src, names, r, t, us, y, kn, steps(r), k, i, c, qs, m, Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), runs.jobs(r, t, us, k, o, i, c, ds, vs, qs, g, ws, h, x1), runs.moves(~memory, ~limits, ~steps, rp, bk, st, src, max, names, r, run, of, t, us, k, o, i, c, ds, vs, qs, g, ws, h, x1, m, Goes(r, c), {==}),
          x2 => closed(~memory, ~limits, ~steps, fi, src, max, names, r, run, of, t, us, y, qs, i, m, Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), x2), w2 => x2 => chain(~memory, ~limits, ~steps, p, more, src, max, names, r, run, of, t, us, same, y, kn, Sp.Runs.near(qs, i), w2, m, left(p, n, m, l1, fuel.lt(steps(r), n, m, f)), Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), x2)))
    case 0n _ +l1 Inr{Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}: K.lt.zero(Ends(names, Prog(~memory, src), r, t, us, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 1n+(+p) Tuple{Tuple{nx, Tuple{rp, Tuple{rf, Tuple{bk, Tuple{fi, st}}}}}, more} +l1 Inr{Inr{Inr{Inr{Inl{Tuple{+k, Tuple{+o, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+g, Tuple{+ws, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}:
      back(names, Prog(~memory, src), r, t, us, y, steps(r), a, Sp.Runs.near(qs, 0n), n, m, e, Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), eq, w, Unit{}, ls, f,
        chain(~memory, ~limits, ~steps, p, more, src, max, names, r, run, of, t, us, same, y, kn, Sp.Runs.near(qs, 0n), within.first(y, r, us, kn, qs), m, left(p, n, m, l1, fuel.lt(steps(r), n, m, f)), Ss.Go.run(m, g, ws, Ss.Here.state(h), Me.Role.funs(r)), rf(src, max, names, r, run, of, t, us, k, o, ds, vs, qs, g, ws, h, x1, m)))
    case 0n _ +l1 Inr{Inr{Inr{Inr{Inr{Inl{Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}: K.lt.zero(Ends(names, Prog(~memory, src), r, t, us, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 1n+(+p) Tuple{Tuple{nx, Tuple{rp, Tuple{rf, Tuple{bk, Tuple{fi, st}}}}}, more} +l1 Inr{Inr{Inr{Inr{Inr{Inl{Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}:
      back(names, Prog(~memory, src), r, t, us, y, steps(r), a, Sp.Idle.near(qs), n, m, e, Sp.Role.call(r, u => Wo.Code.next(u), m, Nil{}, h), eq, w, {==}, ls, f,
        chain(~memory, ~limits, ~steps, p, more, src, max, names, r, run, of, t, us, same, y, kn, Sp.Idle.near(qs), within.idle(y, qs), m, left(p, n, m, l1, fuel.lt(steps(r), n, m, f)), Sp.Role.call(r, u => Wo.Code.next(u), m, Nil{}, h), nx(src, max, names, r, run, of, t, us, same, ds, vs, qs, h, x1, m)))
    case 0n _ +l1 Inr{Inr{Inr{Inr{Inr{Inr{Tuple{+js, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+v, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}: K.lt.zero(Ends(names, Prog(~memory, src), r, t, us, y, steps(r), a, n, e), m, K.lt.le.lt(m, n, 0n, fuel.lt(steps(r), n, m, f), l1))
    case 1n+(+p) Tuple{Tuple{nx, Tuple{rp, Tuple{rf, Tuple{bk, Tuple{fi, st}}}}}, more} _ Inr{Inr{Inr{Inr{Inr{Inr{Tuple{+js, Tuple{+c, Tuple{+ds, Tuple{+vs, Tuple{+qs, Tuple{+v, Tuple{+h, Tuple{+m, Tuple{+eq, Tuple{+f, Tuple{+ls, +x1}}}}}}}}}}}}}}}}}:
      back(names, Prog(~memory, src), r, t, us, y, steps(r), a, Sp.Last.near(qs), n, m, e, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h), eq, w, {==}, ls, f,
        finish(~memory, ~limits, ~steps, src, max, names, r, run, of, t, us, y, js, c, ds, vs, qs, v, h, x1, m, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h), fi(src, max, names, r, run, of, t, us, js, c, ds, vs, qs, v, h, x1, m, Sp.Role.call(r, u => Wo.Code.finish(u), m, [v], h), {==})))

# In the memory of the WASM target
# --------------------------------

# the chain, written out: the solver takes no template that nothing uses
def Wasm.chain(+s: Nat, laws: Many(~Tune.layout(), ~Tune.limits(), ~Sp.One, s), +src: Rup.Source, +max: Nat, +names: B.Names, +r: Sa.Role, +run: Ro.Run, +of: Sp.Work.is_of(~Tune.layout(), ~Tune.limits(), src, max, names, r, run), +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +same: Sa.Works.same(Sa.Talk.work(t), us), +y: Maybe<&2, Nat>, +kn: Known(y, r, us), +a: Sp.Near, +w: Within(y, a), +n: Nat, +le: Gc.Le(n, s), +e: Nt.Res, x: Sp.Work.next(r, t, us, a, Sp.One(r), n, e)) ->
  Ends(names, Prog(~Tune.layout(), src), r, t, us, y, Sp.One(r), a, n, e):
  chain(~Tune.layout(), ~Tune.limits(), ~Sp.One, s, laws, src, max, names, r, run, of, t, us, same, y, kn, a, w, n, le, e, x)
