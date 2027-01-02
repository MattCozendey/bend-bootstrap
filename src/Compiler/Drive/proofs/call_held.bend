# Calls: the value of a call, in a run of the relation
# ====================================================
#
# When a run of K is at a step from which it gets to the value v for the frames kf
# (call_on.bend, Gets), it is there after some more steps, and it held v and kf shortly
# before (gave).

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
import ./den.bend as D
import ./rel.bend as R
import ./call_on.bend as O
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A

def lt.add(n: Nat, m: Nat) -> K1.Yes(Nat.is_lt(n, Nat.add(Nat.add(n, m), 1n))):
  match n m:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p +m0:
      lt.add(p, m0)

# after more than n steps, the run is where v goes to kf, and it held them
def Gave(-x: R.Cx, -n: Nat, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => K1.P3(K1.Yes(Nat.is_lt(n, m)), {R.Cx.at(x, m) == Cd.Step.ret(v, kf) : Cd.Step}, R.Held(x, m, 0n, R.Hands(v, kf)))>

def gave(x: R.Cx, +n: Nat, +s: Cd.Step, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +e: {R.Cx.at(x, n) == s : Cd.Step}, h: O.Gets(R.Cx.defs(x), s, v, kf)) -> Gave(x, n, v, kf):
  match x:
    case R.Cx{+E, +s0, _, _, _, _}:
      (+m, +t, em, es, (+w, ew, hw)) = h
      -t3: Cd.Step = Cd.Step.next{t}
      +kd = D.Env.defs(E)
      -t2 = Cd.State.run(m, kd, Cd.State.run(n, kd, s0))
      +k = Nat.add(n, m)
      -t1 = Cd.State.run(k, kd, s0)
      +ek = {Equal.trans(Cd.Step, t1, t2, t3, K.run_add(n, m, kd, s0),
        (%Equal.sym(Cd.Step, Cd.State.run(n, kd, s0), s, e) : {Cd.State.run(m, kd, _) == t3 : Cd.Step}; em : {t2 == t3 : Cd.Step})) : {t1 == t3 : Cd.Step}}
      (Nat.add(k, 1n), lt.add(n, m),
        Equal.trans(Cd.Step, Cd.State.run(Nat.add(k, 1n), kd, s0), Cd.State.run(1n, kd, t1), Cd.Step.ret(v, kf), K.run_add(k, 1n, kd, s0),
          (%Equal.sym(Cd.Step, t1, t3, ek) : {Cd.State.run(1n, kd, _) == Cd.Step.ret(v, kf) : Cd.Step}; es : {Cd.State.run(1n, kd, t1) == Cd.Step.ret(v, kf) : Cd.Step})),
        (False{}, w, ((k, t, A.lt.add(k, 0n), ek, ew), hw)))
