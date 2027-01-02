# Drive, tests: a state that is right, and what comes after it
# ============================================================

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./code_st.bend as St
import ./code_step.bend as Sp
import ../../../Shared/proofs/kit.bend as K1
import ./name_pair.bend as Sname_p
import ./terms.bend as Te

# the state with the code c and the environment e is right. In K, xs are the values of e,
# and gs the frames
def Spot(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, -xs: Cd.Val, -gs: List<&2, Cd.Frame>) -> Data:
  K1.P3(R.StOk(Sp.at(c, e, fs, t, o), x, env, r, n), St.Below(fs, x, r, gs), R.Is(R.den.defs(x, r, e), xs))

def Spot.st(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) -> R.StOk(Sp.at(c, e, fs, t, o), x, env, r, n):
  (a, _) = sp
  a

def Spot.fs(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) -> St.Below(fs, x, r, gs):
  (_, (b, _)) = sp
  b

def Spot.env(-c: Cd.Code, -e: List<&2, Dr.Sym>, -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -o: Dr.Mode, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat, -xs: Cd.Val, -gs: List<&2, Cd.Frame>, sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) ->
  R.Is(R.den.defs(x, r, e), xs):
  (_, (_, d)) = sp
  d

def Spot.tab(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) -> R.TabOk(t, x, env, r):
  St.tab.of(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp))

def right(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs)) -> R.Right(Sp.at(c, e, fs, t, o), x, env):
  (r, (n, Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp)))

# the state goes on with the code c2, the environment e2, and the table t2
def go(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +t2: Dr.Tab, +env2: Fl.Val, +p: D.Rho(), +g: R.Grown(r, p), +tb: R.TabOk(t2, x, env2, p), +ys: Cd.Val, +b: R.is.defs2(x, p, e2, ys),
  +k: {R.Cx.at(x, 1n+n) == Te.next.State(c2, ys, gs) : Cd.Step}) -> R.Right(Dr.St.go(Sp.at(c, e, fs, t, o), c2, e2, t2), x, env2):
  St.go.next(c, e, fs, t, o, x, env, r, n, Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), c2, e2, t2, env2, p, g, tb, gs, Spot.fs(c, e, fs, t, o, x, env, r, n, xs, gs, sp), ys, b, k)

# with the same table
def go.same(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +ys: Cd.Val, +b: R.is.defs2(x, r, e2, ys), +k: {R.Cx.at(x, 1n+n) == Te.next.State(c2, ys, gs) : Cd.Step}) -> R.Right(Dr.St.go(Sp.at(c, e, fs, t, o), c2, e2, t), x, env):
  St.go.same(c, e, fs, t, o, x, env, r, n, Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), c2, e2, gs, Spot.fs(c, e, fs, t, o, x, env, r, n, xs, gs, sp), ys, b, k)

# the same place of K, with the table t2
def names(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +t2: Dr.Tab, +env2: Fl.Val, +p: D.Rho(), g: R.Grown(r, p), tb: R.TabOk(t2, x, env2, p)) -> R.Right(Dr.St.names(Sp.at(c, e, fs, t, o), t2), x, env2):
  (p, (n, T.st.names(Sp.at(c, e, fs, t, o), x, env, r, n, Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), t2, env2, p, g, tb)))

# with the same names, and other values of the code
def names.same(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +t2: Dr.Tab, +env2: Fl.Val, tb: R.TabOk(t2, x, env2, r)) -> R.Right(Dr.St.names(Sp.at(c, e, fs, t, o), t2), x, env2):
  names(c, e, fs, t, o, x, env, r, n, xs, gs, sp, t2, env2, r, Sname_p.grown.refl(r), tb)
