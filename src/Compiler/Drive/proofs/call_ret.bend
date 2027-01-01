# Calls: the value of a call goes to a frame
# ==========================================

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Naive/proofs/kit.bend as K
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

def lt.trans(+a: Nat, +b: Nat, +c: Nat, h: Ki.Lt(a, b), g: Ki.Lt(b, c)) -> Ki.Lt(a, c):
  Ki.lt.of(a, c, Ki.le.trans(1n+a, 1n+b, c, Ki.le.up(1n+a, b, Ki.lt.le(a, b, h)), Ki.lt.le(b, c, g)))

def le.lt(+a: Nat, +b: Nat, +c: Nat, h: Ki.Le(a, b), g: Ki.Lt(b, c)) -> Ki.Lt(a, c):
  Ki.lt.of(a, c, Ki.le.trans(1n+a, 1n+b, c, h, Ki.lt.le(b, c, g)))

def lt.weak(+a: Nat, +b: Nat, h: Ki.Lt(a, b)) -> Ki.Le(a, b):
  Ki.le.trans(a, 1n+a, b, Ki.le.up(a, a, Ki.le.refl(a)), Ki.lt.le(a, b, h))

# the run goes on
def went.later(go: Bool, +x: R.Cx, +n: Nat, +m: Nat, h: R.Went(go, x, n), l: Ki.Lt(n, m)) -> R.Went(go, x, m):
  match go:
    case True{}:
      lt.trans(R.Cx.start(x), n, m, h, l)
    case False{}:
      lt.weak(R.Cx.start(x), m, le.lt(R.Cx.start(x), n, m, h, l))

# K held the value that it gave
def big.gave(+x: R.Cx, -n: Nat, +v: Cd.Val, +gs: List<&2, Cd.Frame>, g: He.Gave(x, n, v, gs)) -> Do.Big(v, x):
  (+m, p) = g
  (_, q) = p
  (_, h) = q
  +w = R.Hands(v, gs)
  (w, ((m, Wo.held.by(x, m, 0n, w, 8n, w, h, (%Equal.sym(Nat, Nat.add(w, 0n), w, K.add_zero(w)) : Ki.Le(_, Nat.add(w, 8n)); Kt.le.add(w, 8n)))), Kt.le.add(Wo.one(v), Sp.Frames.words(gs))))

# the frames of the state get the value v, which m names, once K has run the call
def ret.ok(m: Dr.Named, +u: Dr.Run, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{u, fs, t, o}, x, env, r, n), +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs),
  g: He.Gave(x, n, v, gs)) -> R.Right(Dr.Named.ret(Dr.St{u, fs, t, o}, m), x, env):
  match m:
    case Dr.Named{+s, +t2}:
      (+p, q) = mk
      (+gr, q2) = q
      (+j, g1) = g
      (+l, g2) = g1
      Ki.p2.use(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, s), v), R.Right(Dr.St{Dr.Run.val{s}, fs, t2, o}, x, env), q2,
        tb => d => Ki.p2.use({R.Cx.at(x, j) == Cd.Step.ret(v, gs) : Cd.Step}, R.Held(x, j, 0n, R.Hands(v, gs)), R.Right(Dr.St{Dr.Run.val{s}, fs, t2, o}, x, env), g2,
          k => hw => St.ok.use(u, fs, t, o, x, env, r, n, R.Right(Dr.St{Dr.Run.val{s}, fs, t2, o}, x, env), h,
            _ => _ => w => _ => tk => pl => (p, (j, St.st.val(s, fs, t2, o, x, env, p, j, tb, gs, T.frs.grow(R.Cx.defs(x), r, p, gr, fs, R.Cx.frames(x), gs, a), v, d, k, went.later(Dr.Mode.goes(o), x, n, j, w, l),
              Ru.held.more(x, j, 0n, 4n, R.Hands(v, gs), hw), St.tasks.grow(St.tasks(o), r, p, gr, tk), pl))))))
