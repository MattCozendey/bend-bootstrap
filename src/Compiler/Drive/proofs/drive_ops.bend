# Drive: an instruction does the same, whatever comes after it
# =============================================================
#
# The relation says what a bind and a fork do alone, with no code, frames or blocks
# (R.Bind.ran, R.Fork.way). Here are their steps in a program.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./rel.bend as R

# Binds
# -----

# the step to the code c with the frames fs, of an instruction that does r
def Ran.then(r: R.Ran, c: Fl.Code, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match r:
    case R.Ran.ok{env}:
      Fl.Step.next{Fl.State{c, env, fs}}
    case R.Ran.stuck{}:
      Fl.Step.stuck{}
    case R.Ran.wrong{}:
      Fl.Step.wrong{}

# a: the step with c and fs; b: the step alone
def Same(-a: Fl.Step, -b: Fl.Step, -c: Fl.Code, -fs: List<&2, Fl.Frame>) -> Data:
  {a == Ran.then(R.Ran.step(b), c, fs) : Fl.Step}

def with.same(m: Maybe<&2, Fl.Val>, -f: Fl.Val -> Fl.Step, -g: Fl.Val -> Fl.Step, -c: Fl.Code, -fs: List<&2, Fl.Frame>, h: @+v: Fl.Val -> Same(f(v), g(v), c, fs)) -> Same(Fl.Step.with(m, f), Fl.Step.with(m, g), c, fs):
  match m:
    case Some{+v}:
      h(v)
    case None{}:
      {==}

def fine.same(fine: Bool, -bs: List<&2, Fl.Block>, -s: Fl.State, -s0: Fl.State, -c: Fl.Code, -fs: List<&2, Fl.Frame>, h: Same(Fl.State.step.of(bs, s), Fl.State.step.of(Nil{}, s0), c, fs)) ->
  Same(Fl.State.step.if(fine, bs, s), Fl.State.step.if(fine, Nil{}, s0), c, fs):
  match fine:
    case True{}:
      h
    case False{}:
      {==}

def if.same(ok: Bool, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Same(Fl.Step.if(ok, Fl.State{c, env, fs}), Fl.Step.if(ok, Fl.State{Fl.Code.stuck{}, env, Nil{}}), c, fs):
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def split.same(d: Bool, t: Maybe<&2, Fl.Two>, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Same(Fl.Step.split(d, t, c, env, fs), Fl.Step.split(d, t, Fl.Code.stuck{}, env, Nil{}), c, fs):
  match t:
    case Some{Fl.Two{q, a, b}}:
      if.same(Nt.Bool.is_eq(d, Cd.Quan.is_dead(q)), c, Fl.Val.snoc(Fl.Val.snoc(env, a), b), fs)
    case None{}:
      {==}

def unpair.same(t: Maybe<&2, Fl.Two>, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Same(Fl.Step.unpair(t, c, env, fs), Fl.Step.unpair(t, Fl.Code.stuck{}, env, Nil{}), c, fs):
  match t:
    case Some{Fl.Two{_, _, _}}:
      {==}
    case None{}:
      {==}

def norm.same(m: Maybe<&2, Fl.Val>, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Same(Fl.Step.bind(m, c, env, fs), Fl.Step.bind(m, Fl.Code.stuck{}, env, Nil{}), c, fs):
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def rfl.same(v: Fl.Val, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Same(Fl.Step.rfl(v, Fl.State{c, env, fs}), Fl.Step.rfl(v, Fl.State{Fl.Code.stuck{}, env, Nil{}}), c, fs):
  match v:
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
    case Fl.Val.con{_, _}:
      {==}

def bind.same(b: Dr.Bind, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>) ->
  Same(Fl.State.step(bs, Fl.State{Dr.Bind.code(b, c), env, fs}), Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}}), c, fs):
  match b:
    case Dr.Bind.op{+o}:
      fine.same(Fl.Op.is_fine(o, env), bs, Fl.State{Fl.Code.op{o, c}, env, fs}, Fl.State{Fl.Code.op{o, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Op.run(o, env), v => Fl.Step.next{Fl.State{c, Fl.Val.snoc(env, v), fs}}, v => Fl.Step.next{Fl.State{Fl.Code.stuck{}, Fl.Val.snoc(env, v), Nil{}}}, c, fs, v => {==}))
    case Dr.Bind.split{+d, +a}:
      fine.same(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.split{d, a, c}, env, fs}, Fl.State{Fl.Code.split{d, a, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Atom.val(env, a), v => Fl.Step.split(d, Fl.Val.two(v), c, env, fs), v => Fl.Step.split(d, Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}), c, fs, v => split.same(d, Fl.Val.two(v), c, env, fs)))
    case Dr.Bind.unpair{+a}:
      fine.same(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.unpair{a, c}, env, fs}, Fl.State{Fl.Code.unpair{a, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Atom.val(env, a), v => Fl.Step.unpair(Fl.Val.two(v), c, env, fs), v => Fl.Step.unpair(Fl.Val.two(v), Fl.Code.stuck{}, env, Nil{}), c, fs, v => unpair.same(Fl.Val.two(v), c, env, fs)))
    case Dr.Bind.data{+a}:
      fine.same(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.data{a, c}, env, fs}, Fl.State{Fl.Code.data{a, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Atom.val(env, a), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{c, env, fs}), v => Fl.Step.if(Fl.Val.is_data(v), Fl.State{Fl.Code.stuck{}, env, Nil{}}), c, fs, v => if.same(Fl.Val.is_data(v), c, env, fs)))
    case Dr.Bind.rfl{+a}:
      fine.same(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.rfl{a, c}, env, fs}, Fl.State{Fl.Code.rfl{a, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Atom.val(env, a), v => Fl.Step.rfl(v, Fl.State{c, env, fs}), v => Fl.Step.rfl(v, Fl.State{Fl.Code.stuck{}, env, Nil{}}), c, fs, v => rfl.same(v, c, env, fs)))
    case Dr.Bind.norm{+a}:
      fine.same(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.norm{a, c}, env, fs}, Fl.State{Fl.Code.norm{a, Fl.Code.stuck{}}, env, Nil{}}, c, fs,
        with.same(Fl.Atom.val(env, a), v => Fl.Step.bind(Fl.Val.norm(v), c, env, fs), v => Fl.Step.bind(Fl.Val.norm(v), Fl.Code.stuck{}, env, Nil{}), c, fs, v => norm.same(Fl.Val.norm(v), c, env, fs)))

# it does r in each program
def bind.then(+b: Dr.Bind, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>, +r: R.Ran, e: {R.Bind.ran(b, env) == r : R.Ran}) ->
  {Fl.State.step(bs, Fl.State{Dr.Bind.code(b, c), env, fs}) == Ran.then(r, c, fs) : Fl.Step}:
  %e : {Fl.State.step(bs, Fl.State{Dr.Bind.code(b, c), env, fs}) == Ran.then(_, c, fs) : Fl.Step}
  bind.same(b, c, env, fs, bs)

# a number that it makes has the same words
def bind.words(b: Dr.Bind, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fs.State.words(Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}}) == Fs.State.words(Fl.State{Dr.Bind.code(b, c), env, fs}) : Nat}:
  match b:
    case Dr.Bind.op{Fl.Op.tup{_, _, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.con{_, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.whole{_}}:
      {==}
    case Dr.Bind.op{Fl.Op.ctor{_, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.fun{_, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.exp{_, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.prim{_, _, _}}:
      {==}
    case Dr.Bind.op{Fl.Op.pick{_, _, _, _, _}}:
      {==}
    case Dr.Bind.split{_, _}:
      {==}
    case Dr.Bind.unpair{_}:
      {==}
    case Dr.Bind.data{_}:
      {==}
    case Dr.Bind.rfl{_}:
      {==}
    case Dr.Bind.norm{_}:
      {==}

# Forks
# -----

# the step of a fork that goes the way w
def Way.then(w: R.Way, o: Fl.Code, h: Fl.Code, m: Fl.Code, env: Fl.Val, fs: List<&2, Fl.Frame>) -> Fl.Step:
  match w:
    case R.Way.yes{env2}:
      Fl.Step.next{Fl.State{h, env2, fs}}
    case R.Way.no{}:
      Fl.Step.next{Fl.State{m, env, fs}}
    case R.Way.other{}:
      Fl.Step.next{Fl.State{o, env, fs}}
    case R.Way.stuck{}:
      Fl.Step.stuck{}
    case R.Way.wrong{}:
      Fl.Step.wrong{}

def pick.way(b: Bool, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {Fl.Step.pick(b, h, m, env, fs) == Way.then(R.Way.pick(b, env), o, h, m, env, fs) : Fl.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def test.way(b: Maybe<&2, Bool>, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {Fl.Step.test(b, h, m, env, fs) == Way.then(R.Way.test(b, env), o, h, m, env, fs) : Fl.Step}:
  match b:
    case Some{c}:
      pick.way(c, o, h, m, env, fs)
    case None{}:
      {==}

def rel.way(r: Nt.Rel, u: Maybe<&2, Fl.Val>, v: Maybe<&2, Fl.Val>, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fl.Step.with2(u, v, x => y => Fl.Step.test(Fl.Rel.run(r, x, y), h, m, env, fs)) == Way.then(R.Way.test(Fl.Rel.maybe(r, u, v), env), o, h, m, env, fs) : Fl.Step}:
  match u v:
    case Some{x} Some{y}:
      test.way(Fl.Rel.run(r, x, y), o, h, m, env, fs)
    case Some{_} None{}:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def mat.way(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fl.Step.with(v, u => Fl.Step.mat(u, k, h, m, env, fs)) == Way.then(R.Way.mat(v, k, env), o, h, m, env, fs) : Fl.Step}:
  match v:
    case Some{Fl.Val.lab{j}}:
      pick.way(Sd.Name.is_eq(j, k), o, h, m, env, fs)
    case Some{Fl.Val.rfl{}}:
      {==}
    case Some{Fl.Val.opq{}}:
      {==}
    case Some{Fl.Val.tup{_, _, _}}:
      {==}
    case Some{Fl.Val.ctor{_, _}}:
      {==}
    case Some{Fl.Val.nat{_}}:
      {==}
    case Some{Fl.Val.u32{_}}:
      {==}
    case Some{Fl.Val.word{_, _}}:
      {==}
    case Some{Fl.Val.odd{_}}:
      {==}
    case Some{Fl.Val.fun{_, _}}:
      {==}
    case Some{Fl.Val.exp{_, _}}:
      {==}
    case Some{Fl.Val.nil{}}:
      {==}
    case Some{Fl.Val.con{_, _}}:
      {==}
    case None{}:
      {==}

def hit.way(same: Bool, full: Bool, -vs: Fl.Val, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -n: Nat, e: {Nat.is_eq(n, Fl.Val.length(vs)) == full : Bool}) ->
  {Fl.Step.arm.if(same, n, vs, h, o, m, env, fs) == Way.then(R.Way.hit(same, Nat.is_eq(n, Fl.Val.length(vs)), env, vs), o, h, m, env, fs) : Fl.Step}:
  match same full:
    case True{} True{}:
      %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), True{}, e) : {Fl.Step.arm.hit(_, vs, h, o, env, fs) == Way.then(R.Way.hit(True{}, _, env, vs), o, h, m, env, fs) : Fl.Step}
      {==}
    case True{} False{}:
      %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), False{}, e) : {Fl.Step.arm.hit(_, vs, h, o, env, fs) == Way.then(R.Way.hit(True{}, _, env, vs), o, h, m, env, fs) : Fl.Step}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), True{}, e) : {Fl.Step.next{Fl.State{m, env, fs}} == Way.then(R.Way.hit(False{}, _, env, vs), o, h, m, env, fs) : Fl.Step}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, Nat.is_eq(n, Fl.Val.length(vs)), False{}, e) : {Fl.Step.next{Fl.State{m, env, fs}} == Way.then(R.Way.hit(False{}, _, env, vs), o, h, m, env, fs) : Fl.Step}
      {==}

def view.way(v: Maybe<&2, Fl.View>, k: List<&2, Word(8n)>, +n: Nat, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fl.Step.arm.of(v, k, n, h, o, m, env, fs) == Way.then(R.Way.view(v, k, n, env), o, h, m, env, fs) : Fl.Step}:
  match v:
    case Some{Fl.View{j, +vs}}:
      hit.way(Sd.Name.is_eq(j, k), Nat.is_eq(n, Fl.Val.length(vs)), vs, o, h, m, env, fs, n, {==})
    case None{}:
      {==}

def odd.way(b: Bool, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {Fl.Step.pick(b, o, m, env, fs) == Way.then(R.Way.hit(b, False{}, env, Fl.Val.nil{}), o, h, m, env, fs) : Fl.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def arm.way(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, +n: Nat, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fl.Step.with(v, u => Fl.Step.arm(u, k, n, h, o, m, env, fs)) == Way.then(R.Way.arm(v, k, n, env), o, h, m, env, fs) : Fl.Step}:
  match v:
    case Some{Fl.Val.odd{j}}:
      odd.way(Sd.Name.is_eq(j, k), o, h, m, env, fs)
    case Some{Fl.Val.lab{j}}:
      view.way(Fl.Val.view(Fl.Val.lab{j}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.rfl{}}:
      view.way(Fl.Val.view(Fl.Val.rfl{}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.opq{}}:
      view.way(Fl.Val.view(Fl.Val.opq{}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.tup{q, a, b}}:
      view.way(Fl.Val.view(Fl.Val.tup{q, a, b}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.ctor{j, vs}}:
      view.way(Fl.Val.view(Fl.Val.ctor{j, vs}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.nat{i}}:
      view.way(Fl.Val.view(Fl.Val.nat{i}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.u32{i}}:
      view.way(Fl.Val.view(Fl.Val.u32{i}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.word{i, w}}:
      view.way(Fl.Val.view(Fl.Val.word{i, w}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.fun{f, vs}}:
      view.way(Fl.Val.view(Fl.Val.fun{f, vs}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.exp{f, vs}}:
      view.way(Fl.Val.view(Fl.Val.exp{f, vs}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.nil{}}:
      view.way(Fl.Val.view(Fl.Val.nil{}), k, n, o, h, m, env, fs)
    case Some{Fl.Val.con{a, b}}:
      view.way(Fl.Val.view(Fl.Val.con{a, b}), k, n, o, h, m, env, fs)
    case None{}:
      {==}

# s: the state of the fork
def fine.way(fine: Bool, -bs: List<&2, Fl.Block>, -s: Fl.State, -w: R.Way, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, e: {Fl.State.step.of(bs, s) == Way.then(w, o, h, m, env, fs) : Fl.Step}) ->
  {Fl.State.step.if(fine, bs, s) == Way.then(R.Way.if(fine, w), o, h, m, env, fs) : Fl.Step}:
  match fine:
    case True{}:
      e
    case False{}:
      {==}

def num.way(v: Maybe<&2, Fl.Val>, t: Nt.Num, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) ->
  {Fl.Step.with(v, u => Fl.Step.pick(Fl.Val.is_num(t, u), h, m, env, fs)) == Way.then(R.Way.num(v, t, env), o, h, m, env, fs) : Fl.Step}:
  match v:
    case Some{u}:
      pick.way(Fl.Val.is_num(t, u), o, h, m, env, fs)
    case None{}:
      {==}

def fork.same(f: Dr.Fork, +o: Fl.Code, +h: Fl.Code, +m: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>) ->
  {Fl.State.step(bs, Fl.State{Dr.Fork.code(f, o, h, m), env, fs}) == Way.then(R.Fork.way(f, env), o, h, m, env, fs) : Fl.Step}:
  match f:
    case Dr.Fork.test{+r, +a, +b}:
      fine.way(Fl.Second.is_fine(Nt.Rel.is_two(r), env, b), bs, Fl.State{Fl.Code.test{r, a, b, h, m}, env, fs}, R.Way.test(Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), env), o, h, m, env, fs,
        rel.way(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b), o, h, m, env, fs))
    case Dr.Fork.mat{+a, +k}:
      fine.way(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.mat{a, k, h, m}, env, fs}, R.Way.mat(Fl.Atom.val(env, a), k, env), o, h, m, env, fs, mat.way(Fl.Atom.val(env, a), k, o, h, m, env, fs))
    case Dr.Fork.arm{+a, +k, +n}:
      arm.way(Fl.Atom.val(env, a), k, n, o, h, m, env, fs)
    case Dr.Fork.num{+t, +a}:
      fine.way(Fl.Atom.is_term(env, a), bs, Fl.State{Fl.Code.num{t, a, h, m}, env, fs}, R.Way.num(Fl.Atom.val(env, a), t, env), o, h, m, env, fs, num.way(Fl.Atom.val(env, a), t, o, h, m, env, fs))

# it goes the way w in each program
def fork.then(+f: Dr.Fork, +o: Fl.Code, +h: Fl.Code, +m: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>, +w: R.Way, e: {R.Fork.way(f, env) == w : R.Way}) ->
  {Fl.State.step(bs, Fl.State{Dr.Fork.code(f, o, h, m), env, fs}) == Way.then(w, o, h, m, env, fs) : Fl.Step}:
  %e : {Fl.State.step(bs, Fl.State{Dr.Fork.code(f, o, h, m), env, fs}) == Way.then(_, o, h, m, env, fs) : Fl.Step}
  fork.same(f, o, h, m, env, fs, bs)

def fork.words(f: Dr.Fork, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> {0n == Fs.State.words(Fl.State{Dr.Fork.code(f, o, h, m), env, fs}) : Nat}:
  match f:
    case Dr.Fork.test{_, _, _}:
      {==}
    case Dr.Fork.mat{_, _}:
      {==}
    case Dr.Fork.arm{_, _, _}:
      {==}
    case Dr.Fork.num{_, _}:
      {==}

# Tests of numbers, and frames
# ----------------------------

def num.then(+t: Nt.Num, +a: Fl.Atom, +h: Fl.Code, +m: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, k: R.True(Fl.Val.is_term(u))) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.num{t, a, h, m}, env, fs}) == Fl.Step.pick(Fl.Val.is_num(t, u), h, m, env, fs) : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) :
    {Fl.State.step.if(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})), bs, Fl.State{Fl.Code.num{t, a, h, m}, env, fs}) == Fl.Step.pick(Fl.Val.is_num(t, u), h, m, env, fs) : Fl.Step}
  %Equal.sym(Bool, Fl.Val.is_term(u), True{}, k) : {Fl.State.step.if(_, bs, Fl.State{Fl.Code.num{t, a, h, m}, env, fs}) == Fl.Step.pick(Fl.Val.is_num(t, u), h, m, env, fs) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) : {Fl.Step.with(_, v => Fl.Step.pick(Fl.Val.is_num(t, v), h, m, env, fs)) == Fl.Step.pick(Fl.Val.is_num(t, u), h, m, env, fs) : Fl.Step}
  {==}

def push.then(+f: Nt.Fn, +as: List<&2, Fl.Atom>, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +bs: List<&2, Fl.Block>, +vs: Fl.Val, e: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}) ->
  {Fl.State.step(bs, Fl.State{Fl.Code.push{f, as, c}, env, fs}) == Fl.Step.next{Fl.State{c, env, Con{Fl.Frame{f, vs}, fs}}} : Fl.Step}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) :
    {Fl.Step.with(_, ws => Fl.Step.next{Fl.State{c, env, Con{Fl.Frame{f, ws}, fs}}}) == Fl.Step.next{Fl.State{c, env, Con{Fl.Frame{f, vs}, fs}}} : Fl.Step}
  {==}
