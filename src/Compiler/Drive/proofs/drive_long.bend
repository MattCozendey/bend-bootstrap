# Drive: the values of a block only become more
# =============================================
#
# Each instruction adds its values at the end, so the values with which the block started
# stay the first ones.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_spec.bend as T
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../Select/proofs/terms.bend as Te

# Lists
# -----

def append.con(+a: Fl.Val, -x: Fl.Val, -y: Fl.Val, e: {x == y : Fl.Val}) -> {Fl.Val.con{a, x} == Fl.Val.con{a, y} : Fl.Val}:
  Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{a, z}, x, y, e)

def append.snoc(e: Fl.Val, +vs: Fl.Val, +v: Fl.Val) -> {Fl.Val.snoc(Fl.Val.append(e, vs), v) == Fl.Val.append(e, Fl.Val.snoc(vs, v)) : Fl.Val}:
  match e:
    case Fl.Val.con{+a, +b}:
      append.con(a, Fl.Val.snoc(Fl.Val.append(b, vs), v), Fl.Val.append(b, Fl.Val.snoc(vs, v)), append.snoc(b, vs, v))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def append.assoc(e: Fl.Val, +vs: Fl.Val, +ws: Fl.Val) -> {Fl.Val.append(Fl.Val.append(e, vs), ws) == Fl.Val.append(e, Fl.Val.append(vs, ws)) : Fl.Val}:
  match e:
    case Fl.Val.con{+a, +b}:
      append.con(a, Fl.Val.append(Fl.Val.append(b, vs), ws), Fl.Val.append(b, Fl.Val.append(vs, ws)), append.assoc(b, vs, ws))
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.nil{}:
      {==}

def longer.snoc(+env0: Fl.Val, +env: Fl.Val, +v: Fl.Val, m: T.Longer(env0, env)) -> T.Longer(env0, Fl.Val.snoc(env, v)):
  (+vs, e) = m
  (Fl.Val.snoc(vs, v), (%Equal.sym(Fl.Val, env, Fl.Val.append(env0, vs), e) : {Fl.Val.snoc(_, v) == Fl.Val.append(env0, Fl.Val.snoc(vs, v)) : Fl.Val}; append.snoc(env0, vs, v)))

def longer.append(+env0: Fl.Val, +env: Fl.Val, +ws: Fl.Val, m: T.Longer(env0, env)) -> T.Longer(env0, Fl.Val.append(env, ws)):
  (+vs, e) = m
  (Fl.Val.append(vs, ws), (%Equal.sym(Fl.Val, env, Fl.Val.append(env0, vs), e) : {Fl.Val.append(_, ws) == Fl.Val.append(env0, Fl.Val.append(vs, ws)) : Fl.Val}; append.assoc(env0, vs, ws)))

# Binds
# -----

# the values after the step s
def After(s: Fl.Step, -env0: Fl.Val) -> Data:
  match s:
    case Fl.Step.next{Fl.State{_, env, _}}:
      T.Longer(env0, env)
    case _:
      Unit

def after.with(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step, -env0: Fl.Val, h: @+v: Fl.Val -> After(f(v), env0)) -> After(Fl.Step.with(m, f), env0):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      Unit{}

def after.fine(fine: Bool, -s: Fl.State, -env0: Fl.Val, h: After(Fl.State.step.of(Nil{}, s), env0)) -> After(Fl.State.step.if(fine, Nil{}, s), env0):
  match fine:
    case True{}:
      h
    case False{}:
      Unit{}

def after.if(ok: Bool, -c: Fl.Code, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> After(Fl.Step.if(ok, Fl.State{c, env, Nil{}}), env0):
  match ok:
    case True{}:
      m
    case False{}:
      Unit{}

def ran.env(r: R.Ran, d: Fl.Val) -> Fl.Val:
  match r:
    case R.Ran.ok{env}:
      env
    case _:
      d

def is_ok(r: R.Ran) -> Bool:
  match r:
    case R.Ran.ok{_}:
      True{}
    case _:
      False{}

def no.ok(-G: Type, -r: R.Ran, -env: Fl.Val, h: K.No(is_ok(r)), e: {r == R.Ran.ok{env} : R.Ran}) -> G:
  K.ft(G, (%e : {is_ok(_) == False{} : Bool}; h))

# Forks
# -----

def Going(w: R.Way, -env0: Fl.Val) -> Data:
  match w:
    case R.Way.yes{env}:
      T.Longer(env0, env)
    case _:
      Unit

def pick.going(b: Bool, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.pick(b, env), env0):
  match b:
    case True{}:
      m
    case False{}:
      Unit{}

def hit.going(same: Bool, full: Bool, +env: Fl.Val, +vs: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.hit(same, full, env, vs), env0):
  match same full:
    case True{} True{}:
      longer.append(env0, env, vs, m)
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def view.going(v: Maybe<&2, Fl.View>, k: List<&2, Word(8n)>, n: Nat, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.view(v, k, n, env), env0):
  match v:
    case Some{Fl.View{j, +vs}}:
      hit.going(Sd.Name.is_eq(j, k), Te.is_eq.of2(n, vs), env, vs, env0, m)
    case None{}:
      Unit{}

def if.going(fine: Bool, w: R.Way, -env0: Fl.Val, h: Going(w, env0)) -> Going(R.Way.if(fine, w), env0):
  match fine:
    case True{}:
      h
    case False{}:
      Unit{}

# on the way yes of a fork, the first values are the same
def fork.going(f: Dr.Fork, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Fork.way(f, env), env0):
  match f:
    case Dr.Fork.test{+r, +a, +b}:
      +t1 = Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b))
      if.going(Fl.Second.is_fine(Nt.Rel.is_two(r), env, b), R.Way.test(t1, env), env0, By.maybe(Bool, t1, b2 => Going(R.Way.test(b2, env), env0), Unit{}, c => pick.going(c, env, env0, m)))
    case Dr.Fork.mat{+a, +k}:
      if.going(Fl.Atom.is_term(env, a), R.Way.mat(Fl.Atom.val(env, a), k, env), env0, {\{Some: \{Fl.Val.lab: j => pick.going(Sd.Name.is_eq(j, k), env, env0, m); \{Fl.Val.rfl: Unit{}; \{Fl.Val.opq: Unit{}; \{Fl.Val.tup: _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => Unit{}; \{Fl.Val.nat: _ => Unit{}; \{Fl.Val.u32: _ => Unit{}; \{Fl.Val.word: _ => _ => Unit{}; \{Fl.Val.odd: _ => Unit{}; \{Fl.Val.fun: _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => Unit{}; \{Fl.Val.nil: Unit{}; \{Fl.Val.con: _ => _ => Unit{}; \{}}}}}}}}}}}}}}; \{None: Unit{}; \{}}} : @v2: Maybe<&2, Fl.Val> -> Going(R.Way.mat(v2, k, env), env0)}(Fl.Atom.val(env, a)))
    case Dr.Fork.arm{+a, +k, +n}:
      {\{Some: \{Fl.Val.odd: j2 => hit.going(Sd.Name.is_eq(j2, k), False{}, env, Fl.Val.nil{}, env0, m); \{Fl.Val.lab: j2 => view.going(Fl.Val.view(Fl.Val.lab{j2}), k, n, env, env0, m); \{Fl.Val.rfl: view.going(Fl.Val.view(Fl.Val.rfl{}), k, n, env, env0, m); \{Fl.Val.opq: view.going(Fl.Val.view(Fl.Val.opq{}), k, n, env, env0, m); \{Fl.Val.tup: q => a2 => b3 => view.going(Fl.Val.view(Fl.Val.tup{q, a2, b3}), k, n, env, env0, m); \{Fl.Val.ctor: j2 => vs => view.going(Fl.Val.view(Fl.Val.ctor{j2, vs}), k, n, env, env0, m); \{Fl.Val.nat: i => view.going(Fl.Val.view(Fl.Val.nat{i}), k, n, env, env0, m); \{Fl.Val.u32: i => view.going(Fl.Val.view(Fl.Val.u32{i}), k, n, env, env0, m); \{Fl.Val.word: i => w => view.going(Fl.Val.view(Fl.Val.word{i, w}), k, n, env, env0, m); \{Fl.Val.fun: f2 => vs => view.going(Fl.Val.view(Fl.Val.fun{f2, vs}), k, n, env, env0, m); \{Fl.Val.exp: f2 => vs => view.going(Fl.Val.view(Fl.Val.exp{f2, vs}), k, n, env, env0, m); \{Fl.Val.nil: view.going(Fl.Val.view(Fl.Val.nil{}), k, n, env, env0, m); \{Fl.Val.con: a2 => b3 => view.going(Fl.Val.view(Fl.Val.con{a2, b3}), k, n, env, env0, m); \{}}}}}}}}}}}}}}; \{None: Unit{}; \{}}} : @v3: Maybe<&2, Fl.Val> -> Going(R.Way.arm(v3, k, n, env), env0)}(Fl.Atom.val(env, a))
    case Dr.Fork.num{+t, +a}:
      if.going(Fl.Atom.is_term(env, a), R.Way.num(Fl.Atom.val(env, a), t, env), env0, By.maybe(Fl.Val, Fl.Atom.val(env, a), v => Going(R.Way.num(v, t, env), env0), Unit{}, u => pick.going(Fl.Val.is_num(t, u), env, env0, m)))
