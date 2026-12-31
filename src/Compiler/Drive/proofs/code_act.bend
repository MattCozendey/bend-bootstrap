# Drive, codes: acts that are right
# =================================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
# the laws of other packages that the proofs use are filled in these files
import ./tab_names.bend as Tn

# K is stuck after m steps
def stuck.act(+x: R.Cx, +env: Fl.Val, +m: Nat, k: {R.Cx.at(x, m) == Cd.Step.stuck{} : Cd.Step}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (R.Cx.frames(x), ({==}, ({==}, (Unit{}, (m, k)))))

# build the name i first
def task.act(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, k: R.Named(r, i)) -> R.Act.is(Dr.Act.step{Dr.St.task(s, i)}, x, env):
  (r, (n, T.st.task(s, x, env, r, n, h, i, k)))

# Shared states
# -------------

def shared.ok(s: Dr.St, +b: Bool, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Right(Dr.St.shared(s, b), x, env):
  match s:
    case Dr.St{_, _, _, Dr.Mode{_, _, _, _, _, _, _}}:
      h

def memo.if(alone: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.St.memo.if(alone, s), x, env):
  match alone:
    case True{}:
      shared.ok(s, False{}, x, env, h)
    case False{}:
      h

def memo.ok(~limits: Cfg.Limits, +s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.St.memo(~limits, s), x, env):
  memo.if(Dr.St.is_alone(~limits, s), s, x, env, h)

def emit.if(~limits: Cfg.Limits, sh: Bool, +s: Dr.St, -act: Unit -> Dr.Act, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), g: R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.emit.if(~limits, sh, s, act), x, env):
  match sh:
    case True{}:
      memo.ok(~limits, s, x, env, h)
    case False{}:
      g

# do act in the state s
def emit.ok(~limits: Cfg.Limits, +s: Dr.St, -act: Unit -> Dr.Act, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), g: R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.emit(~limits, s, act), x, env):
  emit.if(~limits, Dr.Mode.is_shared(Dr.St.mode(s)), s, act, x, env, h, g)

# where the value of an entry is
def Ent.at(e: Dr.Ent) -> Maybe<&2, Fl.Atom>:
  match e:
    case Dr.Ent{at, _, _, _}:
      at

# do act with the place of the name i, whose entry is e
def use.ok(~limits: Cfg.Limits, e: Dr.Ent, +s: Dr.St, +i: Nat, -act: Fl.Atom -> Dr.Act, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), k: R.Named(r, i),
  g: @+a: Fl.Atom -> @+q: {Ent.at(e) == Some{a} : Maybe<&2, Fl.Atom>} -> R.Act.is(act(a), x, env)) -> R.Act.is(Dr.St.use(~limits, e, s, i, act), x, env):
  match e:
    case Dr.Ent{Some{+a}, _, _, _}:
      emit.ok(~limits, s, u => act(a), x, env, (r, (n, h)), g(a, {==}))
    case Dr.Ent{None{}, _, _, _}:
      task.act(s, x, env, r, n, h, i, k)
