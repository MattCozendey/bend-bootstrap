# Selection proofs for the runtime dispatcher
# ===========================================
#
# A test observes one local. Neither the call nor its locals change while
# following a chain of tests in an eval, apply or call round.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./sim_spec.bend as Ss
import ./sim_env.bend as Se
import ./sim_run.bend as Sr
import ./sim_test.bend as St
import ./sim_end.bend as Sn
import ./sim_round.bend as Rd
import ./sim_rkit.bend as Rk

type Run is Data:
  Run{x: Ss.Fix, n: Nat, call: Ss.Call, ls: List<&2, Nt.Wd>, h: Ss.Here}

def Runs(r: Run, c: Nt.Ins) -> Data:
  match r:
    case Run{+x, +n, call, ls, h}:
      Rd.Round(x, Sn.Code.steps(x), 1n, n, call, Nt.Ins.run(n, c, ls, Ss.Here.state(h), Ss.Fix.fs(x)))

def At(r: Run, i: Nat, w: Nt.Wd) -> Data:
  match r:
    case Run{_, _, _, ls, _}:
      {Nt.Wds.get(ls, i) == Some{w} : Maybe<&2, Nt.Wd>}

def choose(+r: Run, +i: Nat, +w: Nt.Wd, +b: Bool, +o: Nt.Test, +yes: Nt.Ins, +no: Nt.Ins,
    g: At(r, i, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
    next: Runs(r, Sr.Pick(b, yes, no))) -> Runs(r, Rt.If1(o, Rt.L(i), yes, no)):
  match r:
    case Run{+x, +n, +call, +ls, +h}:
      Rk.same(x, n, call,
        Nt.Ins.run(n, Rt.If1(o, Rt.L(i), yes, no), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        Nt.Ins.run(n, Sr.Pick(b, yes, no), ls, Ss.Here.state(h), Ss.Fix.fs(x)),
        St.run.one(n, b, o, Rt.L(i), yes, no, ls, h, Ss.Fix.fs(x), w, Se.exp.loc(h, i, ls, w, g), t), next)

# Names for the continuations in Fun.eval, Fun.apply and Fun.call. The
# entry proofs in sim_rounds check them against the actual instructions.

def Eval.first(+q: Bk.Quan) -> Nt.Ins:
  Rt.Frame(Fl.Rt.pair_a(q), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 1n},
    Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 0n}, Rt.L(2n)]))

def Eval.second() -> Nt.Ins:
  Rt.Frame(Fl.Rt.pair_b(Bk.Quan.Q0{}), Rt.L(1n), Nt.Exp.load{Rt.L(0n), 0n},
    Rt.Go(Sl.Rt.eval(), [Nt.Exp.load{Rt.L(0n), 1n}, Rt.L(2n)]))

def Eval.q2() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q2{}}, Rt.L(0n), Eval.first(Bk.Quan.Q2{}), Sl.Ins.give(Rt.L(0n), Rt.L(1n)))

def Eval.q1() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q1{}}, Rt.L(0n), Eval.first(Bk.Quan.Q1{}), Eval.q2())

def Eval.q0() -> Nt.Ins:
  Rt.If1(Nt.Test.pair{Bk.Quan.Q0{}}, Rt.L(0n), Eval.second(), Eval.q1())

def Eval.split() -> Nt.Ins:
  Nt.Ins.call{Sl.Rt.split(), [Rt.L(0n)], Rt.Go(Sl.Rt.eval(), [Rt.L(2n), Rt.L(1n)])}

def Eval.ctor() -> Nt.Ins:
  Rt.If1(Nt.Test.is_ctor{}, Rt.L(0n), Eval.split(), Eval.q0())

def Eval.thunk() -> Nt.Ins:
  Nt.Ins.goto{Sl.Exp.code(Rt.L(0n)), [Rt.L(0n), Rt.L(1n)]}

def Eval.exp() -> Nt.Ins:
  Rt.If1(Nt.Test.exp{}, Rt.L(0n), Eval.thunk(), Eval.ctor())

def Eval.code() -> Nt.Ins:
  Rt.If1(Nt.Test.data{}, Rt.L(0n), Sl.Ins.give(Rt.L(0n), Rt.L(1n)), Eval.exp())

def Apply.call(t: Bool, k: Nat) -> Nt.Ins:
  Rt.Go(Rt.Rt.call(t), [Rt.L(3n), Rt.L(0n), Rt.L(5n), Rt.L(k)])

def Apply.frame(+t: Bool) -> Nt.Ins:
  Rt.Frame(Fl.Rt.apply(t), Rt.L(2n), Rt.L(6n), Apply.call(t, 7n))

def Apply.test(+t: Bool) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(6n), Apply.call(t, 2n), Apply.frame(t))

def Apply.rest(t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Tail(Rt.L(4n)), Apply.test(t)}

def Apply.arg(t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Head(Rt.L(4n)), Apply.rest(t)}

def Apply.tail(t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Tail(Rt.L(1n)), Apply.arg(t)}

def Apply.open(t: Bool) -> Nt.Ins:
  Nt.Ins.let{Rt.Head(Rt.L(1n)), Apply.tail(t)}

def Apply.code(t: Bool) -> Nt.Ins:
  Rt.If1(Nt.Test.nil{}, Rt.L(1n), Sl.Ins.give(Rt.L(0n), Rt.L(2n)), Apply.open(t))

def Call.code(t: Bool) -> Nt.Ins:
  Rt.If1(Nt.Test.lab{Cd.Name.quan(True{})}, Rt.L(0n), Sl.Ins.app(True{}, Rt.L(1n), Rt.L(2n), Rt.L(3n)), Rt.Call.live(t))
