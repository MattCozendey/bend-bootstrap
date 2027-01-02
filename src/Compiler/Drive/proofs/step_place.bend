# Drive: what the start of a block says of its values
# ==================================================
#
# The place of a template is a place of K only when the values fit it (den.bend: Tpl.pos.of).

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_less.bend as L
import ./tab_start.bend as St
import ./tab_begin.bend as Tb
import ../../../Shared/proofs/kit.bend as K1

def parts(+l: D.Fit, -E: D.Env, +env: Fl.Val, +t2: Dr.Tab, +ys: Cd.Val, +h: K1.Yes(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, env)))) -> K1.P2(K1.Yes(D.Vals.fit(l, ys)), {Fl.Val.length(env) == Dr.Tab.vals(t2) : Nat}):
  (K1.and.l(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, env), h), St.count.of(t2, False{}, env, K1.and.r(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, env), h)))

# the values env, which are ys in K, fit the template t; and there are as many as it takes
def fits(t: Dr.Tpl, +l: D.Fit, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, -s: Cd.Step, +d: R.Is(D.Val.den(E, env), ys), h: L.StepIs(D.Tpl.pos.if(l, t, E, env, kf), s)) -> K1.P2(K1.Yes(D.Vals.fit(D.Fit.start(l, R.Tpl.way(t)), ys)), {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}):
  match t:
    case Dr.Tpl{+w, +b, +t2, _}:
      +t3 = D.Fit.start(l, w)
      -t1 = D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), t2, D.Rho.of(ys)), kf)
      parts(t3, E, env, t2, ys, K1.p2.fst(K1.Yes(Bool.and(D.Vals.fit(t3, ys), D.Tab.fits(False{}, t2, env))), L.StepIs(t1, s), Tb.when.use(Bool.and(D.Vals.fit(t3, ys), D.Tab.fits(False{}, t2, env)), u => t1, s,
          (%d : L.StepIs(D.Tpl.pos.of(_, t3, b, t2, D.Env.defs(E), env, kf), s); h))))
