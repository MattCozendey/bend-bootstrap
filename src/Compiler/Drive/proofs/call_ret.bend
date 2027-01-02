# Calls: the value of a call goes to a frame
# ==========================================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_run.bend as Ru
import ./code_st.bend as St
import ./call_held.bend as He
import ./call_words.bend as Wo
import ./call_does.bend as Do

# the run goes on
def went.later(go: Bool, +x: R.Cx, +n: Nat, +m: Nat, h: R.Went(go, x, n), l: Ki.Lt(n, m)) -> R.Went(go, x, m):
  match go:
    case True{}:
      Kt.le.lt(R.Cx.start(x), m, Kt.le.trans(1n+R.Cx.start(x), 1n+n, m, Kt.le.succ(1n+R.Cx.start(x), n, Kt.lt.le(R.Cx.start(x), n, h)), Kt.lt.le(n, m, l)))
    case False{}:
      Kt.le.trans(R.Cx.start(x), 1n+R.Cx.start(x), m, Kt.le.succ(R.Cx.start(x), R.Cx.start(x), Kt.le.refl(R.Cx.start(x))), Kt.lt.le(R.Cx.start(x), m, Kt.le.lt(R.Cx.start(x), m, Kt.le.trans(1n+R.Cx.start(x), 1n+n, m, h, Kt.lt.le(n, m, l)))))

# K held the value that it gave
def big.gave(+x: R.Cx, -n: Nat, +v: Cd.Val, +gs: List<&2, Cd.Frame>, g: He.Gave(x, n, v, gs)) -> Do.Big(v, x):
  (+m, p) = g
  (_, q) = p
  (_, h) = q
  +w = R.Hands(v, gs)
  (w, ((m, Wo.held.by(x, m, 0n, w, 8n, w, h, (%Equal.sym(Nat, Nat.add(w, 0n), w, Kt.add.zero(w)) : Ki.Le(_, Nat.add(w, 8n)); Kt.le.add(w, 8n)))), Kt.le.add(Wo.one(v), Sp.Frames.words(gs))))

# the frames of the state get the value v, which m names, once K has run the call
def ret.ok(m: Dr.Named, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  g: He.Gave(x, n, v, gs)) -> R.Right(Dr.Named.ret(Dr.St{u, fs, t, o}, m), x, env):
  match m:
    case Dr.Named{+s, +t2}:
      (+p, q) = mk
      (+gr, q2) = q
      (+j, g1) = g
      (+l, g2) = g1
      -t1 = R.Right(Dr.St{Dr.Run.val{s}, fs, t2, o}, x, env)
      Kt.both(R.TabOk(t2, x, env, p), R.is.defs(x, p, s, v), t1, q2, tb => d => Kt.both({R.Cx.at(x, j) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, j, 0n, R.Hands(v, gs)), t1, g2, k => hw => St.ok.use(u, fs, t, o, x, env, r, n, t1, h,
            _ => _ => w => _ => tk => pl => (p, (j, St.st.val(s, fs, t2, o, x, env, p, j, tb, gs, T.frs.grow(R.Cx.defs(x), r, p, gr, fs, R.Cx.frames(x), gs, a), v, d, k, went.later(Dr.Mode.goes(o), x, n, j, w, l),
              Ru.held.more(x, j, 0n, 4n, R.Hands(v, gs), hw), St.tasks.grow(St.tasks(o), r, p, gr, tk), pl))))))
