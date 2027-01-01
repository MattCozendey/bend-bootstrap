# Drive: equalities under a test on Code values
# ============================================
#
# Compare the two sides on every constructor. Outside the requested
# category both sides project to g. If the test is still symbolic, compare
# it on both sides so a known equality still closes by reduction.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/proofs/view.bend as V
import ../../../Shared/proofs/view_pick.bend as P

def when(-R: Type, v: Cd.Val, -test: Cd.Val -> Bool, -f: Cd.Val -> R, -g: Cd.Val -> R,
    h: {test(v) == True{} : Bool},
    e: {V.val.sees(R, V.val.def_f(R, x => P.mask.f(test(x), R, g(x), f(x)))) == V.val.sees(R, V.val.def_f(R, x => P.mask.f(test(x), R, g(x), g(x)))) : Cd.Val -> R -> Type}) -> {f(v) == g(v) : R}:
  %h : {P.mask.f(_, R, g(v), f(v)) == P.mask.f(_, R, g(v), g(v)) : R}
  V.val.eq(R, v, x => P.mask.f(test(x), R, g(x), f(x)), x => P.mask.f(test(x), R, g(x), g(x)), e)

def unless(-R: Type, v: Cd.Val, -test: Cd.Val -> Bool, -f: Cd.Val -> R, -g: Cd.Val -> R,
    h: {test(v) == False{} : Bool},
    e: {V.val.sees(R, V.val.def_f(R, x => P.mask.f(test(x), R, f(x), g(x)))) == V.val.sees(R, V.val.def_f(R, x => P.mask.f(test(x), R, g(x), g(x)))) : Cd.Val -> R -> Type}) -> {f(v) == g(v) : R}:
  %h : {P.mask.f(_, R, f(v), g(v)) == P.mask.f(_, R, g(v), g(v)) : R}
  V.val.eq(R, v, x => P.mask.f(test(x), R, f(x), g(x)), x => P.mask.f(test(x), R, g(x), g(x)), e)
