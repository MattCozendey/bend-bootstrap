# Drive: long runs with an index
# ==============================
#
# Drive.fast does what Drive.run does, step for step: in a run it only has the environment
# in another form.

import Base
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_kit.bend as K
import ./code_kit.bend as Ki
import ./fast_env.bend as E

def Syms() -> Data:
  List<&2, Dr.Sym>

# What a pace stands for
# ----------------------

# the state s at the code c with the environment e
def At(s: Dr.St, c: Cd.Code, e: Syms()) -> Dr.St:
  Dr.St.as(s, Dr.Run.code{c, e})

def Pace.acted(cx: Dr.Ctx, q: Dr.Pace) -> Dr.Acted:
  match q:
    case Dr.Pace.act{a, w}:
      Dr.Acted{a, w}
    case Dr.Pace.walk{c, e, s, w}:
      Dr.Acted{Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), w}

# in a run: the index is right, and the run goes on
def Pace.fits(q: Dr.Pace) -> Data:
  match q:
    case Dr.Pace.act{_, _}:
      Unit
    case Dr.Pace.walk{c, +e, +s, _}:
      R.P3(E.Env.has(e, Dr.Env.syms(e)), R.True(Dr.St.walks(s, Dr.Env.syms(e))), R.True(Dr.Code.lists(1n, c)))

# The acts of a run
# -----------------

def any.map(a: Bool, -p: Bool, -q: Bool, f: @e: R.True(p) -> R.True(q), h: R.True(Dr.Bool.any(a, u => p))) -> R.True(Dr.Bool.any(a, u => q)):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def all.r(a: Bool, -b: Bool, h: R.True(Dr.Bool.all(a, u => b))) -> R.True(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(R.True(b), h)

def longer.if(z: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Dr.Bool.all(z, u => b) == False{} : Bool}:
  match z:
    case True{}:
      h
    case False{}:
      {==}

# a list with more symbols is another one
def longer.no(a: Syms(), b: Syms(), h: R.True(Nat.is_lt(E.Len(b), E.Len(a)))) -> {Dr.Syms.is_eq(a, b) == False{} : Bool}:
  match a b:
    case Nil{} +b0:
      E.lt.zero({Dr.Syms.is_eq(Nil{}, b0) == False{} : Bool}, E.Len(b0), h)
    case Con{_, _} Nil{}:
      {==}
    case Con{x, +r} Con{y, +s}:
      longer.if(Dr.Sym.is_eq(x, y), Dr.Syms.is_eq(r, s), longer.no(r, s, h))

def Start(ev: Maybe<&2, Syms()>) -> Syms():
  Maybe.default(&2, Syms(), ev, Nil{})

def leave.no(ev: Maybe<&2, Syms()>, -c: Cd.Code, +e: Syms(), -fs: List<&2, Dr.Fr>, -t: Dr.Tab, -sh: Bool, -no: Bool, -sl: Bool, -pl: Bool, h: R.True(Nat.is_lt(E.Len(Start(ev)), E.Len(e)))) ->
  R.True(Bool.not(Dr.St.can_leave(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}))):
  match ev:
    case None{}:
      {==}
    case Some{+ev0}:
      %Equal.sym(Bool, Dr.Syms.is_eq(e, ev0), False{}, longer.no(e, ev0, h)) : R.True(Bool.not(_))
      {==}

# what the states of a run do is what their codes say
def act.at(s: Dr.St, +cx: Dr.Ctx, +c: Cd.Code, +e: Syms(), h: R.True(Dr.St.walks(s, e))) -> {Dr.St.act(cx, At(s, c, e)) == Dr.St.code(c, cx, At(s, c, e), e) : Dr.Act}:
  match s:
    case Dr.St{_, +fs, +t, Dr.Mode{Nil{}, +sh, +no, +sl, +pl, True{}, +ev}}:
      %Equal.sym(Bool, Dr.Bool.any(Nat.is_lt(Dr.Tab.vals(t), Dr.Block.limit()), u => Bool.not(Dr.St.can_leave(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}))), True{},
        any.map(Nat.is_lt(Dr.Tab.vals(t), Dr.Block.limit()), Nat.is_lt(E.Len(Start(ev)), E.Len(e)), Bool.not(Dr.St.can_leave(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}})),
          g => leave.no(ev, c, e, fs, t, sh, no, sl, pl, g), h)) :
        {Dr.St.act.if(_, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}) == Dr.St.code(c, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}, e) : Dr.Act}
      {==}
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff({Dr.St.act(cx, At(s, c, e)) == Dr.St.code(c, cx, At(s, c, e), e) : Dr.Act}, h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff({Dr.St.act(cx, At(s, c, e)) == Dr.St.code(c, cx, At(s, c, e), e) : Dr.Act}, h)

# a step of a run keeps all but the code and the environment
def go.at(s: Dr.St, -e: Syms(), -c: Cd.Code, -d: Cd.Code, -e2: Syms(), h: R.True(Dr.St.walks(s, e))) -> {Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}:
  match s:
    case Dr.St{_, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}:
      {==}
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff({Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}, h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff({Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}, h)

def walks.snoc(s: Dr.St, +e: Syms(), -x: Dr.Sym, h: R.True(Dr.St.walks(s, e))) -> R.True(Dr.St.walks(s, Dr.Syms.snoc(e, x))):
  match s:
    case Dr.St{_, fs, +t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, +ev}}:
      any.map(Nat.is_lt(Dr.Tab.vals(t), Dr.Block.limit()), Nat.is_lt(E.Len(Start(ev)), E.Len(e)), Nat.is_lt(E.Len(Start(ev)), E.Len(Dr.Syms.snoc(e, x))),
        g => (%Equal.sym(Nat, E.Len(Dr.Syms.snoc(e, x)), 1n+E.Len(e), E.snoc.length(e, x)) : R.True(Nat.is_lt(E.Len(Start(ev)), _)); E.lt.s(E.Len(Start(ev)), E.Len(e), g)), h)
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff(R.True(Dr.St.walks(s, Dr.Syms.snoc(e, x))), h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff(R.True(Dr.St.walks(s, Dr.Syms.snoc(e, x))), h)

def walks.append(xs: Syms(), +s: Dr.St, +e: Syms(), h: R.True(Dr.St.walks(s, e))) -> R.True(Dr.St.walks(s, Dr.Syms.append(e, xs))):
  match xs:
    case Nil{}:
      %Equal.sym(Syms(), Dr.Syms.append(e, Nil{}), e, E.append.nil(e)) : R.True(Dr.St.walks(s, _))
      h
    case Con{+x, +rest}:
      %E.append.snoc(e, x, rest) : R.True(Dr.St.walks(s, _))
      walks.append(rest, s, Dr.Syms.snoc(e, x), walks.snoc(s, e, x, h))

# One act more
# ------------

def go.pick(z: Bool, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) ->
  {Pace.acted(cx, Dr.Bit.pick(~Dr.Pace, z, u => Dr.Pace.walk{c, e, s, w}, u => Dr.Pace.act{Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), w})) == Dr.Acted{Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), w} : Dr.Acted}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def go.tick(m: Maybe<&2, Dr.World>, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) ->
  {Pace.acted(cx, Dr.Pace.tick(m, w, w1 => Dr.Bit.pick(~Dr.Pace, Dr.Code.lists(1n, c), u => Dr.Pace.walk{c, e, s, w1}, u => Dr.Pace.act{Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), w1}))) == Dr.World.act(m, cx, At(s, c, Dr.Env.syms(e)), w) : Dr.Acted}:
  match m:
    case None{}:
      {==}
    case Some{+w1}:
      go.pick(Dr.Code.lists(1n, c), c, e, cx, s, w1)

def go.same(+c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) -> {Pace.acted(cx, Dr.Pace.go(c, e, cx, s, w)) == Dr.World.next(cx, At(s, c, Dr.Env.syms(e)), w) : Dr.Acted}:
  go.tick(Dr.World.tick(w), c, e, cx, s, w)

def go.pick.fits(z: Bool, -c: Cd.Code, -e: Dr.Env, -a: Dr.Act, -s: Dr.St, -w: Dr.World, i: E.Env.has(e, Dr.Env.syms(e)), k: R.True(Dr.St.walks(s, Dr.Env.syms(e))), q: {Dr.Code.lists(1n, c) == z : Bool}) ->
  Pace.fits(Dr.Bit.pick(~Dr.Pace, z, u => Dr.Pace.walk{c, e, s, w}, u => Dr.Pace.act{a, w})):
  match z:
    case True{}:
      (i, (k, q))
    case False{}:
      Unit{}

def go.tick.fits(m: Maybe<&2, Dr.World>, +c: Cd.Code, -e: Dr.Env, -cx: Dr.Ctx, -s: Dr.St, -w: Dr.World, i: E.Env.has(e, Dr.Env.syms(e)), k: R.True(Dr.St.walks(s, Dr.Env.syms(e)))) ->
  Pace.fits(Dr.Pace.tick(m, w, w1 => Dr.Bit.pick(~Dr.Pace, Dr.Code.lists(1n, c), u => Dr.Pace.walk{c, e, s, w1}, u => Dr.Pace.act{Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), w1}))):
  match m:
    case None{}:
      Unit{}
    case Some{w1}:
      go.pick.fits(Dr.Code.lists(1n, c), c, e, Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), s, w1, i, k, {==})

# e has the symbols E
def go.fits(+c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, +E0: Syms(), +i: E.Env.has(e, E0), k: R.True(Dr.St.walks(s, E0))) -> Pace.fits(Dr.Pace.go(c, e, cx, s, w)):
  go.tick.fits(Dr.World.tick(w), c, e, cx, s, w,
    (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) : E.Env.has(e, _); i),
    (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) : R.True(Dr.St.walks(s, _)); k))

# A step of a run
# ---------------

def run.fail(n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> {Dr.Driven{None{}, w, h} == Dr.Drive.run(n, cx, t, Dr.Acted{Dr.Act.fail{}, w}, h) : Dr.Driven}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# after the act a in the world w, Drive.run goes on as after q
def Stepped(-a: Dr.Act, -q: Dr.Pace, -n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> Data:
  R.P3({Dr.Drive.run(1n+n, cx, t, Dr.Acted{a, w}, h) == Dr.Drive.run(n, cx, t, Pace.acted(cx, q), h) : Dr.Driven},
    {Dr.Driven{None{}, w, h} == Dr.Drive.run(0n, cx, t, Dr.Acted{a, w}, h) : Dr.Driven},
    Pace.fits(q))

def step.fail(+n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> Stepped(Dr.Act.fail{}, Dr.Pace.act{Dr.Act.fail{}, w}, n, cx, t, w, h):
  (run.fail(n, cx, t, w, h), ({==}, Unit{}))

# a step to the code d and the environment E0, which e has
def step.go(+n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, -c: Cd.Code, +d: Cd.Code, +e: Dr.Env, -e0: Syms(), +E0: Syms(), +s: Dr.St, +i: E.Env.has(e, E0), k0: R.True(Dr.St.walks(s, e0)), k: R.True(Dr.St.walks(s, E0))) ->
  Stepped(Dr.Act.step{Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0)))}, Dr.Pace.go(d, e, cx, s, w), n, cx, t, w, h):
  ((%Equal.sym(Dr.Acted, Pace.acted(cx, Dr.Pace.go(d, e, cx, s, w)), Dr.World.next(cx, At(s, d, Dr.Env.syms(e)), w), go.same(d, e, cx, s, w)) :
      {Dr.Drive.run(n, cx, t, Dr.World.next(cx, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), w), h) == Dr.Drive.run(n, cx, t, _, h) : Dr.Driven};
    (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) :
        {Dr.Drive.run(n, cx, t, Dr.World.next(cx, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), w), h) == Dr.Drive.run(n, cx, t, Dr.World.next(cx, At(s, d, _), w), h) : Dr.Driven};
      (%Equal.sym(Dr.St, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), At(s, d, E0), go.at(s, e0, c, d, E0, k0)) :
          {Dr.Drive.run(n, cx, t, Dr.World.next(cx, _, w), h) == Dr.Drive.run(n, cx, t, Dr.World.next(cx, At(s, d, E0), w), h) : Dr.Driven};
        {==}))),
    ({==}, go.fits(d, e, cx, s, w, E0, i, k)))

def step.open(p: Dr.Sym, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, -c: Cd.Code, +d: Cd.Code, +e: Dr.Env, +E0: Syms(), +s: Dr.St, i: E.Env.has(e, E0), +k: R.True(Dr.St.walks(s, E0))) ->
  Stepped(Dr.St.open(p, At(s, c, E0), d, E0), Dr.Pace.open(p, d, e, cx, s, w), n, cx, t, w, h):
  match p:
    case Dr.Sym.con{+a, +b}:
      step.go(n, cx, t, w, h, c, d, Dr.Env.add(Dr.Env.add(e, a), b), E0, Dr.Syms.append(E0, Con{a, Con{b, Nil{}}}), s, E.env.adds(Con{a, Con{b, Nil{}}}, e, E0, i), k, walks.append(Con{a, Con{b, Nil{}}}, s, E0, k))
    case Dr.Sym.nam{_}:
      step.fail(n, cx, t, w, h)
    case Dr.Sym.imm{_}:
      step.fail(n, cx, t, w, h)

def step.code(c: Cd.Code, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +e: Dr.Env, +E0: Syms(), +s: Dr.St, +i: E.Env.has(e, E0), +k: R.True(Dr.St.walks(s, E0)), l: R.True(Dr.Code.lists(1n, c))) ->
  Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h):
  match c:
    case Cd.Code.open{+a, +d}:
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, a), Dr.Atom.sym(E0, a), E.env.sym(e, E0, a, i)) : Stepped(Dr.St.open(Dr.Atom.sym(E0, a), At(s, Cd.Code.open{a, d}, E0), d, E0), Dr.Pace.open(_, d, e, cx, s, w), n, cx, t, w, h)
      step.open(Dr.Atom.sym(E0, a), n, cx, t, w, h, Cd.Code.open{a, d}, d, e, E0, s, i, k)
    case Cd.Code.con{+a, +b, +d}:
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, a), Dr.Atom.sym(E0, a), E.env.sym(e, E0, a, i)) : Stepped(Dr.St.code(Cd.Code.con{a, b, d}, cx, At(s, Cd.Code.con{a, b, d}, E0), E0), Dr.Pace.go(d, Dr.Env.add(e, Dr.Sym.con{_, Dr.Env.sym(e, b)}), cx, s, w), n, cx, t, w, h)
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, b), Dr.Atom.sym(E0, b), E.env.sym(e, E0, b, i)) : Stepped(Dr.St.code(Cd.Code.con{a, b, d}, cx, At(s, Cd.Code.con{a, b, d}, E0), E0), Dr.Pace.go(d, Dr.Env.add(e, Dr.Sym.con{Dr.Atom.sym(E0, a), _}), cx, s, w), n, cx, t, w, h)
      step.go(n, cx, t, w, h, Cd.Code.con{a, b, d}, d, Dr.Env.add(e, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}), E0, Dr.Syms.snoc(E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}), s,
        E.env.add(e, E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}, i), k, walks.snoc(s, E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}, k))
    case Cd.Code.ret{_}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.lit{_}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.eval{_}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.app{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.apply{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.call{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.jump{_}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.push{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.exp{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.split{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.unpair{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.data{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.mat{_, _, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.rfl{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.min{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.cut{_, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.more{_, _, _}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.stuck{}:
      K.ff(Stepped(Dr.St.code(c, cx, At(s, c, E0), E0), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), l)

def step.at(+c: Cd.Code, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +e: Dr.Env, +s: Dr.St, f: Pace.fits(Dr.Pace.walk{c, e, s, w})) ->
  Stepped(Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h):
  Ki.p3.use(E.Env.has(e, Dr.Env.syms(e)), R.True(Dr.St.walks(s, Dr.Env.syms(e))), R.True(Dr.Code.lists(1n, c)), Stepped(Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h), f, i => k => l =>
    (%Equal.sym(Dr.Act, Dr.St.act(cx, At(s, c, Dr.Env.syms(e))), Dr.St.code(c, cx, At(s, c, Dr.Env.syms(e)), Dr.Env.syms(e)), act.at(s, cx, c, Dr.Env.syms(e), k)) : Stepped(_, Dr.Pace.step(c, e, cx, s, w), n, cx, t, w, h);
      step.code(c, n, cx, t, w, h, e, Dr.Env.syms(e), s, i, k, l)))

# The next act
# ------------

# an index of e
def Index(e: Syms()) -> Dr.Env:
  Dr.Env.adds(e, Dr.Env{0n, Nil{}})

def index.syms(+e: Syms()) -> {Dr.Env.syms(Index(e)) == e : Syms()}:
  E.env.syms(Index(e), e, E.env.adds(e, Dr.Env{0n, Nil{}}, Nil{}, E.env.none()))

def as.same(s: Dr.St, -r: Dr.Run, e: {Dr.St.next(s) == r : Dr.Run}) -> {Dr.St.as(s, r) == s : Dr.St}:
  match s:
    case Dr.St{+q, +fs, +t, +o}:
      %e : {Dr.St{_, fs, t, o} == Dr.St{q, fs, t, o} : Dr.St}
      {==}

def start.same(ok: Bool, +c: Cd.Code, +e: Syms(), +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, q: {Dr.St.next(s) == Dr.Run.code{c, e} : Dr.Run}) -> {Pace.acted(cx, Dr.Pace.start(ok, c, e, cx, s, w)) == Dr.Acted{Dr.St.act(cx, s), w} : Dr.Acted}:
  match ok:
    case True{}:
      %Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : {Dr.Acted{Dr.St.act(cx, At(s, c, _)), w} == Dr.Acted{Dr.St.act(cx, s), w} : Dr.Acted}
      %Equal.sym(Dr.St, At(s, c, e), s, as.same(s, Dr.Run.code{c, e}, q)) : {Dr.Acted{Dr.St.act(cx, _), w} == Dr.Acted{Dr.St.act(cx, s), w} : Dr.Acted}
      {==}
    case False{}:
      {==}

def start.fits(ok: Bool, -c: Cd.Code, +e: Syms(), -cx: Dr.Ctx, +s: Dr.St, -w: Dr.World, k: @g: R.True(ok) -> R.True(Dr.St.walks(s, e)), l: R.True(Dr.Code.lists(1n, c))) -> Pace.fits(Dr.Pace.start(ok, c, e, cx, s, w)):
  match ok:
    case True{}:
      ((%Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : E.Env.has(Index(e), _); E.env.adds(e, Dr.Env{0n, Nil{}}, Nil{}, E.env.none())),
        ((%Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : R.True(Dr.St.walks(s, _)); k({==})), l))
    case False{}:
      Unit{}

# Pace.run is an act of the state s, and an index is right
def Ran(-q: Dr.Pace, -r: Dr.Acted, -cx: Dr.Ctx) -> Data:
  R.P2({Pace.acted(cx, q) == r : Dr.Acted}, Pace.fits(q))

def run.same(r: Dr.Run, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, q: {Dr.St.next(s) == r : Dr.Run}) -> Ran(Dr.Pace.run(r, cx, s, w), Dr.Acted{Dr.St.act(cx, s), w}, cx):
  match r:
    case Dr.Run.code{Cd.Code.open{+a, +d}, +e}:
      (start.same(Dr.Bool.all(Dr.Code.lists(3n, d), u => Dr.St.walks(s, e)), Cd.Code.open{a, d}, e, cx, s, w, q),
        start.fits(Dr.Bool.all(Dr.Code.lists(3n, d), u => Dr.St.walks(s, e)), Cd.Code.open{a, d}, e, cx, s, w, g => all.r(Dr.Code.lists(3n, d), Dr.St.walks(s, e), g), {==}))
    case Dr.Run.code{Cd.Code.con{+a, +b, +d}, +e}:
      (start.same(Dr.Bool.all(Dr.Code.lists(3n, d), u => Dr.St.walks(s, e)), Cd.Code.con{a, b, d}, e, cx, s, w, q),
        start.fits(Dr.Bool.all(Dr.Code.lists(3n, d), u => Dr.St.walks(s, e)), Cd.Code.con{a, b, d}, e, cx, s, w, g => all.r(Dr.Code.lists(3n, d), Dr.St.walks(s, e), g), {==}))
    case Dr.Run.code{Cd.Code.ret{_}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.lit{_}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.eval{_}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.app{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.apply{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.call{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.jump{_}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.push{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.tup{_, _, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.clo{_, _, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.exp{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.pap{_, _, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.split{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.unpair{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.data{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.mat{_, _, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.case{_, _, _, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.rfl{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.min{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.cut{_, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.more{_, _, _}, _}:
      ({==}, Unit{})
    case Dr.Run.code{Cd.Code.stuck{}, _}:
      ({==}, Unit{})
    case Dr.Run.val{_}:
      ({==}, Unit{})
    case Dr.Run.app{_, _, _}:
      ({==}, Unit{})
    case Dr.Run.args{_, _}:
      ({==}, Unit{})

def next.tick(m: Maybe<&2, Dr.World>, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) -> Ran(Dr.Pace.tick(m, w, w1 => Dr.Pace.run(Dr.St.next(s), cx, s, w1)), Dr.World.act(m, cx, s, w), cx):
  match m:
    case None{}:
      ({==}, Unit{})
    case Some{+w1}:
      run.same(Dr.St.next(s), cx, s, w1, {==})

def next.same(+cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) -> Ran(Dr.Pace.next(cx, s, w), Dr.World.next(cx, s, w), cx):
  next.tick(Dr.World.tick(w), cx, s, w)

def next.fits(+cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) -> Pace.fits(Dr.Pace.next(cx, s, w)):
  Ki.p2.use({Pace.acted(cx, Dr.Pace.next(cx, s, w)) == Dr.World.next(cx, s, w) : Dr.Acted}, Pace.fits(Dr.Pace.next(cx, s, w)), Pace.fits(Dr.Pace.next(cx, s, w)), next.same(cx, s, w), _ => f => f)

def of.same(+cx: Dr.Ctx, r: Dr.Acted) -> Ran(Dr.Pace.of(r), r, cx):
  match r:
    case Dr.Acted{a, w}:
      ({==}, Unit{})

# What follows an act
# -------------------
#
# The same for two ways to go on that give the same.

def held.same(r: Dr.Held, -f: Maybe<&2, Dr.Bind> -> Dr.St -> Dr.World -> Dr.Driven, -g: Maybe<&2, Dr.Bind> -> Dr.St -> Dr.World -> Dr.Driven, k: @+b: Maybe<&2, Dr.Bind> -> @+s: Dr.St -> @+w: Dr.World -> {f(b, s, w) == g(b, s, w) : Dr.Driven}) ->
  {Dr.Held.then(r, f) == Dr.Held.then(r, g) : Dr.Driven}:
  match r:
    case Dr.Held{+b, +s, +w}:
      k(b, s, w)

def new.same(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, -f: Fl.Code -> Dr.World -> Dr.Driven, -g: Fl.Code -> Dr.World -> Dr.Driven, k: @+c: Fl.Code -> @+w: Dr.World -> {f(c, w) == g(c, w) : Dr.Driven}) ->
  {Dr.Plain.new(r, cx, t, f) == Dr.Plain.new(r, cx, t, g) : Dr.Driven}:
  match r:
    case Dr.Placed{+u, +w}:
      k(Dr.Plain.code(cx, u, t), Dr.World.plain(w, Some{u}))

def jump.same(w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -f: Fl.Code -> Dr.World -> Dr.Driven, -g: Fl.Code -> Dr.World -> Dr.Driven, k: @+c: Fl.Code -> @+w: Dr.World -> {f(c, w) == g(c, w) : Dr.Driven}) ->
  {Dr.Plain.jump(w, cx, t, f) == Dr.Plain.jump(w, cx, t, g) : Dr.Driven}:
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+q}}:
      k(Dr.Plain.code(cx, q, t), Dr.World{u, ms, td, z, Some{q}})
    case Dr.World{+u, +ms, +td, +z, None{}}:
      new.same(Dr.World.place(Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, f, g, k)

def chosen.same(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -f: Dr.St -> Dr.Chooser -> Dr.Driven, -g: Dr.St -> Dr.Chooser -> Dr.Driven, k: @+s: Dr.St -> @+h: Dr.Chooser -> {f(s, h) == g(s, h) : Dr.Driven}) ->
  {Dr.Chosen.go(r, yes, no, f) == Dr.Chosen.go(r, yes, no, g) : Dr.Driven}:
  match r:
    case Dr.Chosen{True{}, +h}:
      k(yes, h)
    case Dr.Chosen{False{}, +h}:
      k(no, h)

def shape.if(small: Bool, +n: Nat, -f: Nat -> Dr.Driven, -g: Nat -> Dr.Driven, -f0: Unit -> Dr.Driven, -g0: Unit -> Dr.Driven, k: @+n: Nat -> {f(n) == g(n) : Dr.Driven}, k0: @u: Unit -> {f0(u) == g0(u) : Dr.Driven}) ->
  {Dr.Shape.if(small, n, f, f0) == Dr.Shape.if(small, n, g, g0) : Dr.Driven}:
  match small:
    case True{}:
      k(n)
    case False{}:
      k0(Unit{})

def shape.same(r: Maybe<&2, Nat>, -f: Nat -> Dr.Driven, -g: Nat -> Dr.Driven, -f0: Unit -> Dr.Driven, -g0: Unit -> Dr.Driven, k: @+n: Nat -> {f(n) == g(n) : Dr.Driven}, k0: @u: Unit -> {f0(u) == g0(u) : Dr.Driven}) ->
  {Dr.Shape.then(r, f, f0) == Dr.Shape.then(r, g, g0) : Dr.Driven}:
  match r:
    case None{}:
      k0(Unit{})
    case Some{+n}:
      shape.if(Nat.is_lt(n, 16n), n, f, g, f0, g0, k, k0)

def fork.go(r: Dr.Driven, +o: Dr.Fork, +c: Fl.Code, -f: Dr.World -> Dr.Chooser -> Dr.Driven, -g: Dr.World -> Dr.Chooser -> Dr.Driven, k: @+w: Dr.World -> @+h: Dr.Chooser -> {f(w, h) == g(w, h) : Dr.Driven}) ->
  {Dr.Driven.fork(o, c, r, f) == Dr.Driven.fork(o, c, r, g) : Dr.Driven}:
  match r:
    case Dr.Driven{Some{+d}, +w, +h}:
      %Equal.sym(Dr.Driven, f(w, h), g(w, h), k(w, h)) : {Dr.Driven.fork.of(o, c, d, _) == Dr.Driven.fork.of(o, c, d, g(w, h)) : Dr.Driven}
      {==}
    case Dr.Driven{None{}, _, _}:
      {==}

def fork.same(-r: Dr.Driven, +s: Dr.Driven, e: {r == s : Dr.Driven}, +o: Dr.Fork, +c: Fl.Code, -f: Dr.World -> Dr.Chooser -> Dr.Driven, -g: Dr.World -> Dr.Chooser -> Dr.Driven, k: @+w: Dr.World -> @+h: Dr.Chooser -> {f(w, h) == g(w, h) : Dr.Driven}) ->
  {Dr.Driven.fork(o, c, r, f) == Dr.Driven.fork(o, c, s, g) : Dr.Driven}:
  %Equal.sym(Dr.Driven, r, s, e) : {Dr.Driven.fork(o, c, _, f) == Dr.Driven.fork(o, c, s, g) : Dr.Driven}
  fork.go(s, o, c, f, g, k)

# The law
# -------

def Same(-n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -q: Dr.Pace, -h: Dr.Chooser) -> Data:
  {Dr.Drive.fast(n, cx, t, q, h) == Dr.Drive.run(n, cx, t, Pace.acted(cx, q), h) : Dr.Driven}

def on(+p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +s: Dr.St, +w: Dr.World, +h: Dr.Chooser, i: Same(p, cx, t, Dr.Pace.next(cx, s, w), h)) -> {Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h) == Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h) : Dr.Driven}:
  Ki.p2.use({Pace.acted(cx, Dr.Pace.next(cx, s, w)) == Dr.World.next(cx, s, w) : Dr.Acted}, Pace.fits(Dr.Pace.next(cx, s, w)), {Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h) == Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h) : Dr.Driven}, next.same(cx, s, w), e => _ =>
    (%e : {Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h) == Dr.Drive.run(p, cx, t, _, h) : Dr.Driven}; i))

def fast.same(n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, q: Dr.Pace, +h: Dr.Chooser, f: Pace.fits(q)) -> Same(n, cx, t, q, h):
  match n q:
    case 0n Dr.Pace.act{Dr.Act.step{_}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.bind{_, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.hold{_, _, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.fork{_, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.guard{_, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.shape{_, _, _, _, _, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.ask{_, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.memo{_}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.end{_, _}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.fields{_}, _}:
      {==}
    case 0n Dr.Pace.act{Dr.Act.fail{}, _}:
      {==}
    case 0n Dr.Pace.walk{+c, +e, +s, +w}:
      Ki.p3.use({Dr.Drive.run(1n, cx, t, Pace.acted(cx, Dr.Pace.walk{c, e, s, w}), h) == Dr.Drive.run(0n, cx, t, Pace.acted(cx, Dr.Pace.step(c, e, cx, s, w)), h) : Dr.Driven},
        {Dr.Driven{None{}, w, h} == Dr.Drive.run(0n, cx, t, Pace.acted(cx, Dr.Pace.walk{c, e, s, w}), h) : Dr.Driven}, Pace.fits(Dr.Pace.step(c, e, cx, s, w)),
        Same(0n, cx, t, Dr.Pace.walk{c, e, s, w}, h), step.at(c, 0n, cx, t, w, h, e, s, f), _ => g => _ => g)
    case 1n+_ Dr.Pace.act{Dr.Act.end{_, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{Dr.Act.fields{_}, _}:
      {==}
    case 1n+_ Dr.Pace.act{Dr.Act.fail{}, _}:
      {==}
    case 1n+(+p) Dr.Pace.act{Dr.Act.step{+s}, +w}:
      on(p, cx, t, s, w, h, fast.same(p, cx, t, Dr.Pace.next(cx, s, w), h, next.fits(cx, s, w)))
    case 1n+(+p) Dr.Pace.act{Dr.Act.bind{+b, +s}, +w}:
      %Equal.sym(Dr.Driven, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h), Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), on(p, cx, t, s, w, h, fast.same(p, cx, t, Dr.Pace.next(cx, s, w), h, next.fits(cx, s, w)))) : {Dr.Driven.bind(b, _) == Dr.Driven.bind(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h)) : Dr.Driven}
      {==}
    case 1n+(+p) Dr.Pace.act{Dr.Act.hold{+k, +as, +i, +nd, +s}, +w}:
      held.same(Dr.Placed.held(Dr.World.place(w, k), cx, k, as, i, nd, s), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s2, w2), h)), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s2, w2), h)), b => s2 => w2 =>
        (%Equal.sym(Dr.Driven, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s2, w2), h), Dr.Drive.run(p, cx, t, Dr.World.next(cx, s2, w2), h), on(p, cx, t, s2, w2, h, fast.same(p, cx, t, Dr.Pace.next(cx, s2, w2), h, next.fits(cx, s2, w2)))) : {Dr.Driven.held(b, _) == Dr.Driven.held(b, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s2, w2), h)) : Dr.Driven}; {==}))
    case 1n+(+p) Dr.Pace.act{Dr.Act.guard{+u, +a, +s}, +w}:
      jump.same(w, cx, t, c => w2 => Dr.Driven.guard(u, a, c, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w2), h)), c => w2 => Dr.Driven.guard(u, a, c, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h)), c => w2 =>
        (%Equal.sym(Dr.Driven, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w2), h), Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h), on(p, cx, t, s, w2, h, fast.same(p, cx, t, Dr.Pace.next(cx, s, w2), h, next.fits(cx, s, w2)))) : {Dr.Driven.guard(u, a, c, _) == Dr.Driven.guard(u, a, c, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h)) : Dr.Driven}; {==}))
    case 1n+(+p) Dr.Pace.act{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      chosen.same(Dr.Chooser.ask(h, z, k), yes, no, s => h2 => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h2), s => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h2), s => h2 => on(p, cx, t, s, w, h2, fast.same(p, cx, t, Dr.Pace.next(cx, s, w), h2, next.fits(cx, s, w))))
    case 1n+(+p) Dr.Pace.act{Dr.Act.memo{+s}, +w}:
      Ki.p2.use({Pace.acted(cx, Dr.Pace.of(Dr.World.recall(s, w))) == Dr.World.recall(s, w) : Dr.Acted}, Pace.fits(Dr.Pace.of(Dr.World.recall(s, w))), Same(1n+p, cx, t, Dr.Pace.act{Dr.Act.memo{s}, w}, h), of.same(cx, Dr.World.recall(s, w)), e => g =>
        (%e : {Dr.Drive.fast(p, cx, t, Dr.Pace.of(Dr.World.recall(s, w)), h) == Dr.Drive.run(p, cx, t, _, h) : Dr.Driven}; fast.same(p, cx, t, Dr.Pace.of(Dr.World.recall(s, w)), h, g)))
    case 1n+(+p) Dr.Pace.act{Dr.Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      shape.same(Dr.Drive.guess(U32.to_nat(400), cx, Dr.St.act(cx, Dr.St.opened(s, y, z, k))),
        r => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, m, w2), h2))),
        r => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2))),
        u => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, g, w), h), u => Dr.Drive.run(p, cx, t, Dr.World.next(cx, g, w), h),
        r => jump.same(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, m, w2), h2)),
          o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, r}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2)), o => w1 =>
          fork.same(Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h), on(p, cx, t, Dr.St.shaped(s, a, k, x, y, z, r), w1, h, fast.same(p, cx, t, Dr.Pace.next(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1), h, next.fits(cx, Dr.St.shaped(s, a, k, x, y, z, r), w1))), Dr.Fork.arm{a, k, r}, o,
            w2 => h2 => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, m, w2), h2), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2), w2 => h2 => on(p, cx, t, m, w2, h2, fast.same(p, cx, t, Dr.Pace.next(cx, m, w2), h2, next.fits(cx, m, w2))))),
        u => on(p, cx, t, g, w, h, fast.same(p, cx, t, Dr.Pace.next(cx, g, w), h, next.fits(cx, g, w))))
    case 1n+(+p) Dr.Pace.act{Dr.Act.fork{+o, +s, +m}, +w}:
      fork.same(Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, s, w), h), Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), on(p, cx, t, s, w, h, fast.same(p, cx, t, Dr.Pace.next(cx, s, w), h, next.fits(cx, s, w))), o, Fl.Code.stuck{},
        w2 => h2 => Dr.Drive.fast(p, cx, t, Dr.Pace.next(cx, m, w2), h2), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2), w2 => h2 => on(p, cx, t, m, w2, h2, fast.same(p, cx, t, Dr.Pace.next(cx, m, w2), h2, next.fits(cx, m, w2))))
    case 1n+(+p) Dr.Pace.walk{+c, +e, +s, +w}:
      Ki.p3.use({Dr.Drive.run(1n+p, cx, t, Pace.acted(cx, Dr.Pace.walk{c, e, s, w}), h) == Dr.Drive.run(p, cx, t, Pace.acted(cx, Dr.Pace.step(c, e, cx, s, w)), h) : Dr.Driven},
        {Dr.Driven{None{}, w, h} == Dr.Drive.run(0n, cx, t, Pace.acted(cx, Dr.Pace.walk{c, e, s, w}), h) : Dr.Driven}, Pace.fits(Dr.Pace.step(c, e, cx, s, w)),
        Same(1n+p, cx, t, Dr.Pace.walk{c, e, s, w}, h), step.at(c, p, cx, t, w, h, e, s, f), g => _ => i =>
        (%Equal.sym(Dr.Driven, Dr.Drive.run(1n+p, cx, t, Pace.acted(cx, Dr.Pace.walk{c, e, s, w}), h), Dr.Drive.run(p, cx, t, Pace.acted(cx, Dr.Pace.step(c, e, cx, s, w)), h), g) : {Dr.Drive.fast(p, cx, t, Dr.Pace.step(c, e, cx, s, w), h) == _ : Dr.Driven};
          fast.same(p, cx, t, Dr.Pace.step(c, e, cx, s, w), h, i)))

# LAW: the code of a template is what Drive.run gives
def drive.of(+s: Dr.St, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser) ->
  {Dr.Tpl.drive.of(Some{s}, cx, t, w, h) == Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s, Dr.World.plain(w, None{})), h) : Dr.Driven}:
  on(Dr.Drive.depth(Dr.World.left(w)), cx, t, s, Dr.World.plain(w, None{}), h, fast.same(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.Pace.next(cx, s, Dr.World.plain(w, None{})), h, next.fits(cx, s, Dr.World.plain(w, None{}))))
