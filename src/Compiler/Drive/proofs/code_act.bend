# Drive, codes: acts that are right
# =================================

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
# the laws of other packages that the proofs use are filled in these files
import ./tab_names.bend as Tn
import ../../../Shared/proofs/split.bend as By

# K is stuck after m steps
def stuck.act(+x: R.Cx, +env: Fl.Val, +m: Nat, k: {R.Cx.at(x, m) == Cd.Step.stuck{} : Cd.Step}) -> R.Act.is(Dr.Act.stuck(), x, env):
  (R.Cx.frames(x), ({==}, (m, k)))

# build the name i first
def task.act(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, k: R.Named(r, i)) -> R.Act.is(Dr.Act.step{Dr.St.task(s, i)}, x, env):
  (r, (n, T.st.task(s, x, env, r, n, h, i, k)))

# Shared states
# -------------

def shared.ok(s: Dr.St, +b: Bool, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Right(Dr.St.shared(s, b), x, env):
  match s:
    case Dr.St{_, _, _, Dr.Mode{_, _, _, _, _, _, _}}:
      h

def memo.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, +h: R.Right(s, x, env)) -> R.Act.is(Dr.St.memo(s), x, env):
  By.bool(Dr.St.is_alone(s), alone => R.Act.is(Dr.St.memo.if(alone, s), x, env), shared.ok(s, False{}, x, env, h), h)

# do act in the state s
def emit.ok(+s: Dr.St, -act: Unit -> Dr.Act, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), g: R.Act.is(act(Unit{}), x, env)) -> R.Act.is(Dr.St.emit(s, act), x, env):
  By.bool(Dr.Mode.is_shared(Dr.St.mode(s)), sh => R.Act.is(Dr.St.emit.if(sh, s, act), x, env), memo.ok(s, x, env, h), g)

# where the value of an entry is
def Ent.at(e: Dr.Ent) -> Maybe<&2, Fl.Atom>:
  match e:
    case Dr.Ent{at, _, _, _}:
      at

# do act with the place of the name i, whose entry is e
def use.ok(e: Dr.Ent, +s: Dr.St, +i: Nat, -act: Fl.Atom -> Dr.Act, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), k: R.Named(r, i),
  g: @+a: Fl.Atom -> @+q: {Ent.at(e) == Some{a} : Maybe<&2, Fl.Atom>} -> R.Act.is(act(a), x, env)) -> R.Act.is(Dr.St.use(e, s, i, act), x, env):
  match e:
    case Dr.Ent{Some{+a}, _, _, _}:
      emit.ok(s, u => act(a), x, env, (r, (n, h)), g(a, {==}))
    case Dr.Ent{None{}, _, _, _}:
      task.act(s, x, env, r, n, h, i, k)
