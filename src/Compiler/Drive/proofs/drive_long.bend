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
import ./tab_kit.bend as Tk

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
  (+vs, +e) = m
  (Fl.Val.snoc(vs, v), (%Equal.sym(Fl.Val, env, Fl.Val.append(env0, vs), e) : {Fl.Val.snoc(_, v) == Fl.Val.append(env0, Fl.Val.snoc(vs, v)) : Fl.Val}; append.snoc(env0, vs, v)))

def longer.append(+env0: Fl.Val, +env: Fl.Val, +ws: Fl.Val, m: T.Longer(env0, env)) -> T.Longer(env0, Fl.Val.append(env, ws)):
  (+vs, +e) = m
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

def after.split(d: Bool, t: Maybe<&2, Fl.Two>, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> After(Fl.Step.split(d, t, Fl.Code.stuck{}, env, Nil{}), env0):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      after.if(Nt.Bool.is_eq(d, Cd.Quan.is_dead(q)), Fl.Code.stuck{}, Fl.Val.snoc(Fl.Val.snoc(env, a), b), env0, longer.snoc(env0, Fl.Val.snoc(env, a), b, longer.snoc(env0, env, a, m)))
    case None{}:
      Unit{}

def after.unpair(t: Maybe<&2, Fl.Two>, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> After(Fl.Step.unpair(t, Fl.Code.stuck{}, env, Nil{}), env0):
  match t:
    case Some{Fl.Two{+q, +a, +b}}:
      +l = {Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))} : Fl.Val}
      longer.snoc(env0, Fl.Val.snoc(Fl.Val.snoc(env, l), a), b, longer.snoc(env0, Fl.Val.snoc(env, l), a, longer.snoc(env0, env, l, m)))
    case None{}:
      Unit{}

def after.norm(t: Maybe<&2, Fl.Val>, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> After(Fl.Step.bind(t, Fl.Code.stuck{}, env, Nil{}), env0):
  match t:
    case Some{+v}:
      longer.snoc(env0, env, v, m)
    case None{}:
      Unit{}

def after.rfl(v: Fl.Val, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> After(Fl.Step.rfl(v, Fl.State{Fl.Code.stuck{}, env, Nil{}}), env0):
  match v:
    case Fl.Val.rfl{}:
      m
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}

def bind.after(b: Dr.Bind, +env: Fl.Val, +env0: Fl.Val, +m: T.Longer(env0, env)) -> After(Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}}), env0):
  match b:
    case Dr.Bind.op{+o}:
      after.fine(Fl.Op.is_fine(o, env), Fl.State{Fl.Code.op{o, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Op.run(o, env), v => Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, v), Nil{}}}, env0, v => longer.snoc(env0, env, v, m)))
    case Dr.Bind.split{+d, +a}:
      after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.split{d, a, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Atom.val(env, a), v => Fl.Step.split(d, Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}), env0, v => after.split(d, Fl.Val.two(v), env, env0, m)))
    case Dr.Bind.unpair{+a}:
      after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.unpair{a, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Atom.val(env, a), v => Fl.Step.unpair(Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}), env0, v => after.unpair(Fl.Val.two(v), env, env0, m)))
    case Dr.Bind.data{+a}:
      after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.data{a, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Atom.val(env, a), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{Fl.Code.stuck{}, env, Nil{}}), env0, v => after.if(Fl.Val.is_data(v), Fl.Code.stuck{}, env, env0, m)))
    case Dr.Bind.rfl{+a}:
      after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.rfl{a, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Atom.val(env, a), v => Fl.Step.rfl(v, Fl.State{Fl.Code.stuck{}, env, Nil{}}), env0, v => after.rfl(v, env, env0, m)))
    case Dr.Bind.norm{+a}:
      after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.norm{a, Fl.Code.stuck{}}, env, Nil{}}, env0,
        after.with(Fl.Atom.val(env, a), v => Fl.Step.bind(Fl.Val.norm(v), Fl.Code.stuck{}, env, Nil{}), env0, v => after.norm(Fl.Val.norm(v), env, env0, m)))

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

def no.ok(-G: Type, -r: R.Ran, -env: Fl.Val, h: {is_ok(r) == False{} : Bool}, e: {r == R.Ran.ok{env} : R.Ran}) -> G:
  Tk.ft(G, Equal.trans(Bool, True{}, is_ok(r), False{}, Equal.sym(Bool, is_ok(r), True{}, Equal.cong(R.Ran, Bool, z => is_ok(z), r, R.Ran.ok{env}, e)), h))

def ran.after(s: Fl.Step, -env0: Fl.Val, -env2: Fl.Val, h: After(s, env0), e: {R.Ran.step(s) == R.Ran.ok{env2} : R.Ran}) -> T.Longer(env0, env2):
  match s:
    case Fl.Step.next{Fl.State{_, +env, _}}:
      %(Equal.cong(R.Ran, Fl.Val, r => ran.env(r, env), R.Ran.ok{env}, R.Ran.ok{env2}, e)) : T.Longer(env0, _)
      h
    case Fl.Step.stuck{}:
      no.ok(T.Longer(env0, env2), R.Ran.stuck{}, env2, {==}, e)
    case Fl.Step.wrong{}:
      no.ok(T.Longer(env0, env2), R.Ran.wrong{}, env2, {==}, e)
    case Fl.Step.done{_}:
      no.ok(T.Longer(env0, env2), R.Ran.wrong{}, env2, {==}, e)

# after a bind, the first values are the same
def bind.longer(+b: Dr.Bind, +env: Fl.Val, +env2: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env), e: {R.Bind.ran(b, env) == R.Ran.ok{env2} : R.Ran}) -> T.Longer(env0, env2):
  ran.after(Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}}), env0, env2, bind.after(b, env, env0, m), e)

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

def test.going(b: Maybe<&2, Bool>, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.test(b, env), env0):
  match b:
    case Some{c}:
      pick.going(c, env, env0, m)
    case None{}:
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
      hit.going(Sd.Name.is_eq(j, k), Nat.is_eq(n, Fl.Val.length(vs)), env, vs, env0, m)
    case None{}:
      Unit{}

def mat.going(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.mat(v, k, env), env0):
  match v:
    case Some{Fl.Val.lab{j}}:
      pick.going(Sd.Name.is_eq(j, k), env, env0, m)
    case Some{Fl.Val.rfl{}}:
      Unit{}
    case Some{Fl.Val.opq{}}:
      Unit{}
    case Some{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Some{Fl.Val.ctor{_, _}}:
      Unit{}
    case Some{Fl.Val.nat{_}}:
      Unit{}
    case Some{Fl.Val.u32{_}}:
      Unit{}
    case Some{Fl.Val.word{_, _}}:
      Unit{}
    case Some{Fl.Val.odd{_}}:
      Unit{}
    case Some{Fl.Val.fun{_, _}}:
      Unit{}
    case Some{Fl.Val.exp{_, _}}:
      Unit{}
    case Some{Fl.Val.nil{}}:
      Unit{}
    case Some{Fl.Val.con{_, _}}:
      Unit{}
    case None{}:
      Unit{}

def arm.going(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, n: Nat, +env: Fl.Val, +env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.arm(v, k, n, env), env0):
  match v:
    case Some{Fl.Val.odd{j}}:
      hit.going(Sd.Name.is_eq(j, k), False{}, env, Fl.Val.nil{}, env0, m)
    case Some{Fl.Val.lab{j}}:
      view.going(Fl.Val.view(Fl.Val.lab{j}), k, n, env, env0, m)
    case Some{Fl.Val.rfl{}}:
      view.going(Fl.Val.view(Fl.Val.rfl{}), k, n, env, env0, m)
    case Some{Fl.Val.opq{}}:
      view.going(Fl.Val.view(Fl.Val.opq{}), k, n, env, env0, m)
    case Some{Fl.Val.tup{q, a, b}}:
      view.going(Fl.Val.view(Fl.Val.tup{q, a, b}), k, n, env, env0, m)
    case Some{Fl.Val.ctor{j, vs}}:
      view.going(Fl.Val.view(Fl.Val.ctor{j, vs}), k, n, env, env0, m)
    case Some{Fl.Val.nat{i}}:
      view.going(Fl.Val.view(Fl.Val.nat{i}), k, n, env, env0, m)
    case Some{Fl.Val.u32{i}}:
      view.going(Fl.Val.view(Fl.Val.u32{i}), k, n, env, env0, m)
    case Some{Fl.Val.word{i, w}}:
      view.going(Fl.Val.view(Fl.Val.word{i, w}), k, n, env, env0, m)
    case Some{Fl.Val.fun{f, vs}}:
      view.going(Fl.Val.view(Fl.Val.fun{f, vs}), k, n, env, env0, m)
    case Some{Fl.Val.exp{f, vs}}:
      view.going(Fl.Val.view(Fl.Val.exp{f, vs}), k, n, env, env0, m)
    case Some{Fl.Val.nil{}}:
      view.going(Fl.Val.view(Fl.Val.nil{}), k, n, env, env0, m)
    case Some{Fl.Val.con{a, b}}:
      view.going(Fl.Val.view(Fl.Val.con{a, b}), k, n, env, env0, m)
    case None{}:
      Unit{}

def num.going(v: Maybe<&2, Fl.Val>, t: Nt.Num, -env: Fl.Val, -env0: Fl.Val, m: T.Longer(env0, env)) -> Going(R.Way.num(v, t, env), env0):
  match v:
    case Some{u}:
      pick.going(Fl.Val.is_num(t, u), env, env0, m)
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
      if.going(Fl.Second.is_fine(Nt.Rel.is_two(r), env, b), R.Way.test(Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), env), env0, test.going(Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), env, env0, m))
    case Dr.Fork.mat{+a, +k}:
      if.going(Fl.Atom.is_term(env, a), R.Way.mat(Fl.Atom.val(env, a), k, env), env0, mat.going(Fl.Atom.val(env, a), k, env, env0, m))
    case Dr.Fork.arm{+a, +k, +n}:
      arm.going(Fl.Atom.val(env, a), k, n, env, env0, m)
    case Dr.Fork.num{+t, +a}:
      if.going(Fl.Atom.is_term(env, a), R.Way.num(Fl.Atom.val(env, a), t, env), env0, num.going(Fl.Atom.val(env, a), t, env, env0, m))
