# Drive: long runs with an index
# ==============================
#
# Drive.fast does what Drive.run does. In a run it has the environment in another form, and
# it does many steps at once that only move values (Dr.Pace.loop).

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_kit.bend as K
import ./code_kit.bend as Ki
import ./fast_env.bend as E
import ../../../Shared/proofs/nums.bend as Nu

def Syms() -> Data:
  List<&2, Dr.Sym>

# What a pace stands for
# ----------------------

# the state s at the code c with the environment e
def At(s: Dr.St, c: Cd.Code, e: Syms()) -> Dr.St:
  Dr.St.as(s, Dr.Run.code{c, e})

def Pace.acted(~limits: Cfg.Limits, cx: Dr.Ctx, q: Dr.Pace) -> Dr.Acted:
  match q:
    case Dr.Pace.act{_, a, w}:
      Dr.Acted{a, w}
    case Dr.Pace.walk{_, c, e, s, w}:
      Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w}

def Pace.left(q: Dr.Pace) -> Nat:
  match q:
    case Dr.Pace.act{n, _, _}:
      n
    case Dr.Pace.walk{n, _, _, _, _}:
      n

# in a run: the index is right, and the run goes on
def Pace.fits(~limits: Cfg.Limits, q: Dr.Pace) -> Data:
  match q:
    case Dr.Pace.act{_, _, _}:
      Unit
    case Dr.Pace.walk{_, c, +e, +s, _}:
      R.P3(E.Env.has(e, Dr.Env.syms(e)), R.True(Dr.St.walks(~limits, s, Dr.Env.syms(e))), R.True(Dr.Code.lists(1n, c)))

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
def act.at(~limits: Cfg.Limits, s: Dr.St, +cx: Dr.Ctx, +c: Cd.Code, +e: Syms(), h: R.True(Dr.St.walks(~limits, s, e))) -> {Dr.St.act(~limits, cx, At(s, c, e)) == Dr.St.code(~limits, c, cx, At(s, c, e), e) : Dr.Act}:
  match s:
    case Dr.St{_, +fs, +t, Dr.Mode{Nil{}, +sh, +no, +sl, +pl, True{}, +ev}}:
      %Equal.sym(Bool, Dr.Bool.any(Nat.is_lt(Dr.Tab.vals(t), Cfg.limit(~Dr.Block.limit(limits))), u => Bool.not(Dr.St.can_leave(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}))), True{},
        any.map(Nat.is_lt(Dr.Tab.vals(t), Cfg.limit(~Dr.Block.limit(limits))), Nat.is_lt(E.Len(Start(ev)), E.Len(e)), Bool.not(Dr.St.can_leave(Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}})),
          g => leave.no(ev, c, e, fs, t, sh, no, sl, pl, g), h)) :
        {Dr.St.act.if(~limits, _, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}) == Dr.St.code(~limits, c, cx, Dr.St{Dr.Run.code{c, e}, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}, e) : Dr.Act}
      {==}
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff({Dr.St.act(~limits, cx, At(s, c, e)) == Dr.St.code(~limits, c, cx, At(s, c, e), e) : Dr.Act}, h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff({Dr.St.act(~limits, cx, At(s, c, e)) == Dr.St.code(~limits, c, cx, At(s, c, e), e) : Dr.Act}, h)

# a step of a run keeps all but the code and the environment
def go.at(~limits: Cfg.Limits, s: Dr.St, -e: Syms(), -c: Cd.Code, -d: Cd.Code, -e2: Syms(), h: R.True(Dr.St.walks(~limits, s, e))) -> {Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}:
  match s:
    case Dr.St{_, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev}}:
      {==}
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff({Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}, h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff({Dr.St.go(At(s, c, e), d, e2, Dr.St.tab(At(s, c, e))) == At(s, d, e2) : Dr.St}, h)

def walks.snoc(~limits: Cfg.Limits, s: Dr.St, +e: Syms(), -x: Dr.Sym, h: R.True(Dr.St.walks(~limits, s, e))) -> R.True(Dr.St.walks(~limits, s, Dr.Syms.snoc(e, x))):
  match s:
    case Dr.St{_, fs, +t, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, +ev}}:
      any.map(Nat.is_lt(Dr.Tab.vals(t), Cfg.limit(~Dr.Block.limit(limits))), Nat.is_lt(E.Len(Start(ev)), E.Len(e)), Nat.is_lt(E.Len(Start(ev)), E.Len(Dr.Syms.snoc(e, x))),
        g => (%Equal.sym(Nat, E.Len(Dr.Syms.snoc(e, x)), 1n+E.Len(e), E.snoc.length(e, x)) : R.True(Nat.is_lt(E.Len(Start(ev)), _)); E.lt.s(E.Len(Start(ev)), E.Len(e), g)), h)
    case Dr.St{r, fs, t, Dr.Mode{Nil{}, sh, no, sl, pl, False{}, ev}}:
      K.ff(R.True(Dr.St.walks(~limits, s, Dr.Syms.snoc(e, x))), h)
    case Dr.St{r, fs, t, Dr.Mode{Con{_, _}, sh, no, sl, pl, go, ev}}:
      K.ff(R.True(Dr.St.walks(~limits, s, Dr.Syms.snoc(e, x))), h)

def walks.append(~limits: Cfg.Limits, xs: Syms(), +s: Dr.St, +e: Syms(), h: R.True(Dr.St.walks(~limits, s, e))) -> R.True(Dr.St.walks(~limits, s, Dr.Syms.append(e, xs))):
  match xs:
    case Nil{}:
      %Equal.sym(Syms(), Dr.Syms.append(e, Nil{}), e, E.append.nil(e)) : R.True(Dr.St.walks(~limits, s, _))
      h
    case Con{+x, +rest}:
      %E.append.snoc(e, x, rest) : R.True(Dr.St.walks(~limits, s, _))
      walks.append(~limits, rest, s, Dr.Syms.snoc(e, x), walks.snoc(~limits, s, e, x, h))

# One act more
# ------------

def go.pick(~limits: Cfg.Limits, z: Bool, +n: Nat, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) ->
  R.P2({Pace.acted(~limits, cx, Dr.Bit.pick(~Dr.Pace, z, u => Dr.Pace.walk{n, c, e, s, w}, u => Dr.Pace.act{n, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w})) == Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w} : Dr.Acted}, {Pace.left(Dr.Bit.pick(~Dr.Pace, z, u => Dr.Pace.walk{n, c, e, s, w}, u => Dr.Pace.act{n, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w})) == n : Nat}):
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def go.tick(~limits: Cfg.Limits, m: Maybe<&2, Dr.World>, +n: Nat, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) ->
  R.P2({Pace.acted(~limits, cx, Dr.Pace.tick(m, n, w, w1 => Dr.Bit.pick(~Dr.Pace, Dr.Code.lists(1n, c), u => Dr.Pace.walk{n, c, e, s, w1}, u => Dr.Pace.act{n, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w1}))) == Dr.World.act(~limits, m, cx, At(s, c, Dr.Env.syms(e)), w) : Dr.Acted}, {Pace.left(Dr.Pace.tick(m, n, w, w1 => Dr.Bit.pick(~Dr.Pace, Dr.Code.lists(1n, c), u => Dr.Pace.walk{n, c, e, s, w1}, u => Dr.Pace.act{n, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w1}))) == n : Nat}):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+w1}:
      go.pick(~limits, Dr.Code.lists(1n, c), n, c, e, cx, s, w1)

def go.same(~limits: Cfg.Limits, +n: Nat, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World) ->
  R.P2({Pace.acted(~limits, cx, Dr.Pace.go(~limits, n, c, e, cx, s, w)) == Dr.World.next(~limits, cx, At(s, c, Dr.Env.syms(e)), w) : Dr.Acted}, {Pace.left(Dr.Pace.go(~limits, n, c, e, cx, s, w)) == n : Nat}):
  go.tick(~limits, Dr.World.tick(w), n, c, e, cx, s, w)

def go.pick.fits(~limits: Cfg.Limits, z: Bool, -n: Nat, -c: Cd.Code, -e: Dr.Env, -a: Dr.Act, -s: Dr.St, -w: Dr.World, i: E.Env.has(e, Dr.Env.syms(e)), k: R.True(Dr.St.walks(~limits, s, Dr.Env.syms(e))), q: {Dr.Code.lists(1n, c) == z : Bool}) ->
  Pace.fits(~limits, Dr.Bit.pick(~Dr.Pace, z, u => Dr.Pace.walk{n, c, e, s, w}, u => Dr.Pace.act{n, a, w})):
  match z:
    case True{}:
      (i, (k, q))
    case False{}:
      Unit{}

def go.tick.fits(~limits: Cfg.Limits, m: Maybe<&2, Dr.World>, -n: Nat, +c: Cd.Code, -e: Dr.Env, -cx: Dr.Ctx, -s: Dr.St, -w: Dr.World, i: E.Env.has(e, Dr.Env.syms(e)), k: R.True(Dr.St.walks(~limits, s, Dr.Env.syms(e)))) ->
  Pace.fits(~limits, Dr.Pace.tick(m, n, w, w1 => Dr.Bit.pick(~Dr.Pace, Dr.Code.lists(1n, c), u => Dr.Pace.walk{n, c, e, s, w1}, u => Dr.Pace.act{n, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w1}))):
  match m:
    case None{}:
      Unit{}
    case Some{w1}:
      go.pick.fits(~limits, Dr.Code.lists(1n, c), n, c, e, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), s, w1, i, k, {==})

# e has the symbols E
def go.fits(~limits: Cfg.Limits, -n: Nat, +c: Cd.Code, +e: Dr.Env, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, +E0: Syms(), +i: E.Env.has(e, E0), k: R.True(Dr.St.walks(~limits, s, E0))) -> Pace.fits(~limits, Dr.Pace.go(~limits, n, c, e, cx, s, w)):
  go.tick.fits(~limits, Dr.World.tick(w), n, c, e, cx, s, w,
    (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) : E.Env.has(e, _); i),
    (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) : R.True(Dr.St.walks(~limits, s, _)); k))

# A step of a run
# ---------------

def run.fail(~limits: Cfg.Limits, n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> {Dr.Driven{None{}, w, h} == Dr.Drive.run(~limits, n, cx, t, Dr.Acted{Dr.Act.fail{}, w}, h) : Dr.Driven}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# after the act a in the world w, Drive.run goes on as after q
def Stepped(~limits: Cfg.Limits, -a: Dr.Act, -q: Dr.Pace, -n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> Data:
  R.P4({Dr.Drive.run(~limits, 1n+n, cx, t, Dr.Acted{a, w}, h) == Dr.Drive.run(~limits, Pace.left(q), cx, t, Pace.acted(~limits, cx, q), h) : Dr.Driven},
    {Dr.Driven{None{}, w, h} == Dr.Drive.run(~limits, 0n, cx, t, Dr.Acted{a, w}, h) : Dr.Driven},
    Pace.fits(~limits, q), Ki.Le(Pace.left(q), n))

def step.fail(~limits: Cfg.Limits, +n: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -w: Dr.World, -h: Dr.Chooser) -> Stepped(~limits, Dr.Act.fail{}, Dr.Pace.act{n, Dr.Act.fail{}, w}, n, cx, t, w, h):
  (run.fail(~limits, n, cx, t, w, h), ({==}, (Unit{}, Ki.le.refl(n))))

# a step to the code d and the environment E0, which e has
def step.go(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, -c: Cd.Code, +d: Cd.Code, +e: Dr.Env, -e0: Syms(), +E0: Syms(), +s: Dr.St, +i: E.Env.has(e, E0), k0: R.True(Dr.St.walks(~limits, s, e0)), k: R.True(Dr.St.walks(~limits, s, E0))) ->
  Stepped(~limits, Dr.Act.step{Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0)))}, Dr.Pace.go(~limits, n, d, e, cx, s, w), n, cx, t, w, h):
  Ki.p2.use({Pace.acted(~limits, cx, Dr.Pace.go(~limits, n, d, e, cx, s, w)) == Dr.World.next(~limits, cx, At(s, d, Dr.Env.syms(e)), w) : Dr.Acted}, {Pace.left(Dr.Pace.go(~limits, n, d, e, cx, s, w)) == n : Nat},
    Stepped(~limits, Dr.Act.step{Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0)))}, Dr.Pace.go(~limits, n, d, e, cx, s, w), n, cx, t, w, h), go.same(~limits, n, d, e, cx, s, w), g => +l =>
    ((%Equal.sym(Dr.Acted, Pace.acted(~limits, cx, Dr.Pace.go(~limits, n, d, e, cx, s, w)), Dr.World.next(~limits, cx, At(s, d, Dr.Env.syms(e)), w), g) : {Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), w), h) == Dr.Drive.run(~limits, Pace.left(Dr.Pace.go(~limits, n, d, e, cx, s, w)), cx, t, _, h) : Dr.Driven};
      (%Equal.sym(Nat, Pace.left(Dr.Pace.go(~limits, n, d, e, cx, s, w)), n, l) : {Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), w), h) == Dr.Drive.run(~limits, _, cx, t, Dr.World.next(~limits, cx, At(s, d, Dr.Env.syms(e)), w), h) : Dr.Driven};
        (%Equal.sym(Syms(), Dr.Env.syms(e), E0, E.env.syms(e, E0, i)) : {Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), w), h) == Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, At(s, d, _), w), h) : Dr.Driven};
          (%Equal.sym(Dr.St, Dr.St.go(At(s, c, e0), d, E0, Dr.St.tab(At(s, c, e0))), At(s, d, E0), go.at(~limits, s, e0, c, d, E0, k0)) :
              {Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, _, w), h) == Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, At(s, d, E0), w), h) : Dr.Driven};
            {==})))),
      ({==}, (go.fits(~limits, n, d, e, cx, s, w, E0, i, k), (%Equal.sym(Nat, Pace.left(Dr.Pace.go(~limits, n, d, e, cx, s, w)), n, l) : Ki.Le(_, n); Ki.le.refl(n))))))

def step.open(~limits: Cfg.Limits, p: Dr.Sym, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, -c: Cd.Code, +d: Cd.Code, +e: Dr.Env, +E0: Syms(), +s: Dr.St, i: E.Env.has(e, E0), +k: R.True(Dr.St.walks(~limits, s, E0))) ->
  Stepped(~limits, Dr.St.open(p, At(s, c, E0), d, E0), Dr.Pace.open(~limits, n, p, d, e, cx, s, w), n, cx, t, w, h):
  match p:
    case Dr.Sym.con{+a, +b}:
      step.go(~limits, n, cx, t, w, h, c, d, Dr.Env.add(Dr.Env.add(e, a), b), E0, Dr.Syms.append(E0, Con{a, Con{b, Nil{}}}), s, E.env.adds(Con{a, Con{b, Nil{}}}, e, E0, i), k, walks.append(~limits, Con{a, Con{b, Nil{}}}, s, E0, k))
    case Dr.Sym.nam{_}:
      step.fail(~limits, n, cx, t, w, h)
    case Dr.Sym.imm{_}:
      step.fail(~limits, n, cx, t, w, h)

def step.code(~limits: Cfg.Limits, c: Cd.Code, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +e: Dr.Env, +E0: Syms(), +s: Dr.St, +i: E.Env.has(e, E0), +k: R.True(Dr.St.walks(~limits, s, E0)), l: R.True(Dr.Code.lists(1n, c))) ->
  Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h):
  match c:
    case Cd.Code.open{+a, +d}:
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, a), Dr.Atom.sym(E0, a), E.env.sym(e, E0, a, i)) : Stepped(~limits, Dr.St.open(Dr.Atom.sym(E0, a), At(s, Cd.Code.open{a, d}, E0), d, E0), Dr.Pace.open(~limits, n, _, d, e, cx, s, w), n, cx, t, w, h)
      step.open(~limits, Dr.Atom.sym(E0, a), n, cx, t, w, h, Cd.Code.open{a, d}, d, e, E0, s, i, k)
    case Cd.Code.con{+a, +b, +d}:
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, a), Dr.Atom.sym(E0, a), E.env.sym(e, E0, a, i)) : Stepped(~limits, Dr.St.code(~limits, Cd.Code.con{a, b, d}, cx, At(s, Cd.Code.con{a, b, d}, E0), E0), Dr.Pace.go(~limits, n, d, Dr.Env.add(e, Dr.Sym.con{_, Dr.Env.sym(e, b)}), cx, s, w), n, cx, t, w, h)
      %Equal.sym(Dr.Sym, Dr.Env.sym(e, b), Dr.Atom.sym(E0, b), E.env.sym(e, E0, b, i)) : Stepped(~limits, Dr.St.code(~limits, Cd.Code.con{a, b, d}, cx, At(s, Cd.Code.con{a, b, d}, E0), E0), Dr.Pace.go(~limits, n, d, Dr.Env.add(e, Dr.Sym.con{Dr.Atom.sym(E0, a), _}), cx, s, w), n, cx, t, w, h)
      step.go(~limits, n, cx, t, w, h, Cd.Code.con{a, b, d}, d, Dr.Env.add(e, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}), E0, Dr.Syms.snoc(E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}), s,
        E.env.add(e, E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}, i), k, walks.snoc(~limits, s, E0, Dr.Sym.con{Dr.Atom.sym(E0, a), Dr.Atom.sym(E0, b)}, k))
    case Cd.Code.ret{_}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.lit{_}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.eval{_}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.app{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.apply{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.call{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.jump{_}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.push{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.tup{_, _, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.clo{_, _, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.exp{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.pap{_, _, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.split{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.unpair{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.data{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.mat{_, _, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.case{_, _, _, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.rfl{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.min{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.cut{_, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.more{_, _, _}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)
    case Cd.Code.stuck{}:
      K.ff(Stepped(~limits, Dr.St.code(~limits, c, cx, At(s, c, E0), E0), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), l)

def step.at(~limits: Cfg.Limits, +c: Cd.Code, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +e: Dr.Env, +s: Dr.St, f: Pace.fits(~limits, Dr.Pace.walk{1n+n, c, e, s, w})) ->
  Stepped(~limits, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h):
  Ki.p3.use(E.Env.has(e, Dr.Env.syms(e)), R.True(Dr.St.walks(~limits, s, Dr.Env.syms(e))), R.True(Dr.Code.lists(1n, c)), Stepped(~limits, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h), f, i => k => l =>
    (%Equal.sym(Dr.Act, Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), Dr.St.code(~limits, c, cx, At(s, c, Dr.Env.syms(e)), Dr.Env.syms(e)), act.at(~limits, s, cx, c, Dr.Env.syms(e), k)) : Stepped(~limits, _, Dr.Pace.step(~limits, n, c, e, cx, s, w), n, cx, t, w, h);
      step.code(~limits, c, n, cx, t, w, h, e, Dr.Env.syms(e), s, i, k, l)))

# The next act
# ------------

# an index of e
def Index(e: Syms()) -> Dr.Env:
  Dr.Env.adds(e, Dr.Env{0n, Nil{}})

def index.syms(+e: Syms()) -> {Dr.Env.syms(Index(e)) == e : Syms()}:
  E.env.syms(Index(e), e, E.env.adds(e, Dr.Env{0n, Nil{}}, Nil{}, E.env.none()))

def Next(s: Dr.St) -> Dr.Run:
  match s:
    case Dr.St{r, _, _, _}:
      r

def as.same(s: Dr.St, -r: Dr.Run, e: {Next(s) == r : Dr.Run}) -> {Dr.St.as(s, r) == s : Dr.St}:
  match s:
    case Dr.St{+q, +fs, +t, +o}:
      %e : {Dr.St{_, fs, t, o} == Dr.St{q, fs, t, o} : Dr.St}
      {==}

def start.same(~limits: Cfg.Limits, ok: Bool, +n: Nat, +c: Cd.Code, +e: Syms(), +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, q: {Next(s) == Dr.Run.code{c, e} : Dr.Run}) ->
  R.P2({Pace.acted(~limits, cx, Dr.Pace.start(~limits, ok, n, c, e, cx, s, w)) == Dr.Acted{Dr.St.act(~limits, cx, s), w} : Dr.Acted}, {Pace.left(Dr.Pace.start(~limits, ok, n, c, e, cx, s, w)) == n : Nat}):
  match ok:
    case True{}:
      ((%Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : {Dr.Acted{Dr.St.act(~limits, cx, At(s, c, _)), w} == Dr.Acted{Dr.St.act(~limits, cx, s), w} : Dr.Acted};
        (%Equal.sym(Dr.St, At(s, c, e), s, as.same(s, Dr.Run.code{c, e}, q)) : {Dr.Acted{Dr.St.act(~limits, cx, _), w} == Dr.Acted{Dr.St.act(~limits, cx, s), w} : Dr.Acted};
          {==})), {==})
    case False{}:
      ({==}, {==})

def start.fits(~limits: Cfg.Limits, ok: Bool, -n: Nat, -c: Cd.Code, +e: Syms(), -cx: Dr.Ctx, +s: Dr.St, -w: Dr.World, k: @g: R.True(ok) -> R.True(Dr.St.walks(~limits, s, e)), l: R.True(Dr.Code.lists(1n, c))) -> Pace.fits(~limits, Dr.Pace.start(~limits, ok, n, c, e, cx, s, w)):
  match ok:
    case True{}:
      ((%Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : E.Env.has(Index(e), _); E.env.adds(e, Dr.Env{0n, Nil{}}, Nil{}, E.env.none())),
        ((%Equal.sym(Syms(), Dr.Env.syms(Index(e)), e, index.syms(e)) : R.True(Dr.St.walks(~limits, s, _)); k({==})), l))
    case False{}:
      Unit{}

# q is the act r, with n steps left, and an index is right
def Ran(~limits: Cfg.Limits, -q: Dr.Pace, -n: Nat, -r: Dr.Acted, -cx: Dr.Ctx) -> Data:
  R.P3({Pace.acted(~limits, cx, q) == r : Dr.Acted}, {Pace.left(q) == n : Nat}, Pace.fits(~limits, q))

def run.same(~limits: Cfg.Limits, r: Dr.Run, +n: Nat, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, q: {Next(s) == r : Dr.Run}) -> Ran(~limits, Dr.Pace.run(~limits, r, n, cx, s, w), n, Dr.Acted{Dr.St.act(~limits, cx, s), w}, cx):
  match r:
    case Dr.Run.code{Cd.Code.open{+a, +d}, +e}:
      Ki.p2.use({Pace.acted(~limits, cx, Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.open{a, d}, e, cx, s, w)) == Dr.Acted{Dr.St.act(~limits, cx, s), w} : Dr.Acted}, {Pace.left(Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.open{a, d}, e, cx, s, w)) == n : Nat},
        Ran(~limits, Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.open{a, d}, e, cx, s, w), n, Dr.Acted{Dr.St.act(~limits, cx, s), w}, cx), start.same(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.open{a, d}, e, cx, s, w, q),
        i => j => (i, (j, start.fits(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.open{a, d}, e, cx, s, w, g => all.r(Dr.Code.lists(6n, d), Dr.St.walks(~limits, s, e), g), {==}))))
    case Dr.Run.code{Cd.Code.con{+a, +b, +d}, +e}:
      Ki.p2.use({Pace.acted(~limits, cx, Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w)) == Dr.Acted{Dr.St.act(~limits, cx, s), w} : Dr.Acted}, {Pace.left(Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w)) == n : Nat},
        Ran(~limits, Dr.Pace.start(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w), n, Dr.Acted{Dr.St.act(~limits, cx, s), w}, cx), start.same(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w, q),
        i => j => (i, (j, start.fits(~limits, Dr.Bool.all(Dr.Code.lists(6n, d), u => Dr.St.walks(~limits, s, e)), n, Cd.Code.con{a, b, d}, e, cx, s, w, g => all.r(Dr.Code.lists(6n, d), Dr.St.walks(~limits, s, e), g), {==}))))
    case Dr.Run.code{Cd.Code.ret{_}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.lit{_}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.eval{_}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.app{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.apply{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.call{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.jump{_}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.push{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.tup{_, _, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.clo{_, _, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.exp{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.pap{_, _, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.split{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.unpair{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.data{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.mat{_, _, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.case{_, _, _, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.rfl{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.min{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.cut{_, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.more{_, _, _}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.code{Cd.Code.stuck{}, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.val{_}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.app{_, _, _}:
      ({==}, ({==}, Unit{}))
    case Dr.Run.args{_, _}:
      ({==}, ({==}, Unit{}))

# Drive.run goes on with q as with n steps from the act r
def Goes(~limits: Cfg.Limits, -q: Dr.Pace, -n: Nat, -r: Dr.Acted, -cx: Dr.Ctx, -t: Dr.Tpl, -h: Dr.Chooser) -> Data:
  R.P3({Dr.Drive.run(~limits, Pace.left(q), cx, t, Pace.acted(~limits, cx, q), h) == Dr.Drive.run(~limits, n, cx, t, r, h) : Dr.Driven}, Pace.fits(~limits, q), Ki.Le(Pace.left(q), n))

def goes.of(~limits: Cfg.Limits, -q: Dr.Pace, +n: Nat, -r: Dr.Acted, -cx: Dr.Ctx, -t: Dr.Tpl, -h: Dr.Chooser, k: Ran(~limits, q, n, r, cx)) -> Goes(~limits, q, n, r, cx, t, h):
  Ki.p3.use({Pace.acted(~limits, cx, q) == r : Dr.Acted}, {Pace.left(q) == n : Nat}, Pace.fits(~limits, q), Goes(~limits, q, n, r, cx, t, h), k, a => +l => f =>
    ((%Equal.sym(Dr.Acted, Pace.acted(~limits, cx, q), r, a) : {Dr.Drive.run(~limits, Pace.left(q), cx, t, _, h) == Dr.Drive.run(~limits, n, cx, t, r, h) : Dr.Driven};
        (%Equal.sym(Nat, Pace.left(q), n, l) : {Dr.Drive.run(~limits, _, cx, t, r, h) == Dr.Drive.run(~limits, n, cx, t, r, h) : Dr.Driven}; {==})),
      (f, (%Equal.sym(Nat, Pace.left(q), n, l) : Ki.Le(_, n); Ki.le.refl(n)))))

# Steps that only move values
# ---------------------------

def Here(c: Cd.Code, e: Syms(), fs: List<&2, Dr.Fr>, tb: Dr.Tab, o: Dr.Mode) -> Dr.St:
  Dr.St{Dr.Run.code{c, e}, fs, tb, o}

def moved.same(o: Dr.Mode, h: R.True(Dr.Mode.runs(o))) -> {Dr.Mode.moved(o) == o : Dr.Mode}:
  match o:
    case Dr.Mode{Nil{}, _, _, _, _, True{}, _}:
      {==}
    case Dr.Mode{Nil{}, _, _, _, _, False{}, _}:
      K.ff({Dr.Mode.moved(o) == o : Dr.Mode}, h)
    case Dr.Mode{Con{_, _}, _, _, _, _, _, _}:
      K.ff({Dr.Mode.moved(o) == o : Dr.Mode}, h)

def runs.framed(o: Dr.Mode, h: R.True(Dr.Mode.runs(o))) -> R.True(Dr.Mode.runs(Dr.Mode.framed(o))):
  match o:
    case Dr.Mode{Nil{}, _, _, _, _, True{}, _}:
      {==}
    case Dr.Mode{Nil{}, _, _, _, _, False{}, _}:
      h
    case Dr.Mode{Con{_, _}, _, _, _, _, _, _}:
      h

def runs.enter(o: Dr.Mode, -sh: Bool, -e: Syms(), h: R.True(Dr.Mode.runs(o))) -> R.True(Dr.Mode.runs(Dr.Mode.enter(o, sh, e))):
  match o:
    case Dr.Mode{Nil{}, _, _, _, _, True{}, _}:
      {==}
    case Dr.Mode{Nil{}, _, _, _, _, False{}, _}:
      h
    case Dr.Mode{Con{_, _}, _, _, _, _, _, _}:
      h

# what such a state does is what its code says
def act.code(~limits: Cfg.Limits, o: Dr.Mode, +c: Cd.Code, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +cx: Dr.Ctx, h: R.True(Dr.Mode.runs(o)), k: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))))) ->
  {Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)) == Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e) : Dr.Act}:
  match o:
    case Dr.Mode{Nil{}, +sh, +no, +sl, +pl, True{}, +ev}:
      +s = Here(c, e, fs, tb, Dr.Mode{Nil{}, sh, no, sl, pl, True{}, ev})
      %Equal.sym(Bool, Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))), True{}, k) : {Dr.St.act.if(~limits, Dr.Bool.any(_, u => Bool.not(Dr.St.can_leave(s))), cx, s) == Dr.St.code(~limits, c, cx, s, e) : Dr.Act}
      {==}
    case Dr.Mode{Nil{}, _, _, _, _, False{}, _}:
      K.ff({Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)) == Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e) : Dr.Act}, h)
    case Dr.Mode{Con{_, _}, _, _, _, _, _, _}:
      K.ff({Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)) == Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e) : Dr.Act}, h)

def next.at(~limits: Cfg.Limits, w: Dr.World, -q: Nat, -cx: Dr.Ctx, -s: Dr.St) -> {Dr.World.next(~limits, cx, s, Dr.World.at(w, 1n+q)) == Dr.Acted{Dr.St.act(~limits, cx, s), Dr.World.at(w, q)} : Dr.Acted}:
  match w:
    case Dr.World{_, _, _, _, _}:
      {==}

# a step to the code d and the environment e, and then what q2 says of this place
def moves(~limits: Cfg.Limits, +q2: Dr.Pace, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), ih: Goes(~limits, q2, p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, e, fs, tb, o), e), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, q2, 1n+p, Dr.Acted{Dr.Act.step{Here(d, e, fs, tb, o)}, Dr.World.at(w, 1n+q)}, cx, t, h):
  Ki.p3.use({Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h) == Dr.Drive.run(~limits, p, cx, t, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, e, fs, tb, o), e), Dr.World.at(w, q)}, h) : Dr.Driven}, Pace.fits(~limits, q2), Ki.Le(Pace.left(q2), p),
    Goes(~limits, q2, 1n+p, Dr.Acted{Dr.Act.step{Here(d, e, fs, tb, o)}, Dr.World.at(w, 1n+q)}, cx, t, h), ih, g => f => l =>
    ((%Equal.sym(Dr.Acted, Dr.World.next(~limits, cx, Here(d, e, fs, tb, o), Dr.World.at(w, 1n+q)), Dr.Acted{Dr.St.act(~limits, cx, Here(d, e, fs, tb, o)), Dr.World.at(w, q)}, next.at(~limits, w, q, cx, Here(d, e, fs, tb, o))) :
          {Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h) == Dr.Drive.run(~limits, p, cx, t, _, h) : Dr.Driven};
        (%Equal.sym(Dr.Act, Dr.St.act(~limits, cx, Here(d, e, fs, tb, o)), Dr.St.code(~limits, d, cx, Here(d, e, fs, tb, o), e), act.code(~limits, o, d, e, fs, tb, cx, hr, hs)) :
            {Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h) == Dr.Drive.run(~limits, p, cx, t, Dr.Acted{_, Dr.World.at(w, q)}, h) : Dr.Driven}; g)),
      (f, Ki.le.up(Pace.left(q2), p, l))))

def stop.goes(~limits: Cfg.Limits, +n: Nat, -z: Nat, -c: Cd.Code, -cx: Dr.Ctx, -e: Syms(), -fs: List<&2, Dr.Fr>, -tb: Dr.Tab, -o: Dr.Mode, -w: Dr.World, -t: Dr.Tpl, -h: Dr.Chooser) ->
  Goes(~limits, Dr.Pace.stop(~limits, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e), Dr.World.at(w, z)}, cx, t, h):
  ({==}, (Unit{}, Ki.le.refl(n)))

def list.goes(~limits: Cfg.Limits, +n: Nat, +z: Nat, +c: Cd.Code, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, hr: R.True(Dr.Mode.runs(o)), hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), +l: R.True(Dr.Code.lists(1n, c))) ->
  Goes(~limits, Dr.Pace.list(~limits, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e), Dr.World.at(w, z)}, cx, t, h):
  +s = Here(c, e, fs, tb, o)
  +w0 = Dr.World.at(w, z)
  %act.code(~limits, o, c, e, fs, tb, cx, hr, hs) : Goes(~limits, Dr.Pace.list(~limits, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{_, w0}, cx, t, h)
  goes.of(~limits, Dr.Pace.start(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0), n, Dr.Acted{Dr.St.act(~limits, cx, s), w0}, cx, t, h,
    Ki.p2.use({Pace.acted(~limits, cx, Dr.Pace.start(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0)) == Dr.Acted{Dr.St.act(~limits, cx, s), w0} : Dr.Acted}, {Pace.left(Dr.Pace.start(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0)) == n : Nat},
      Ran(~limits, Dr.Pace.start(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0), n, Dr.Acted{Dr.St.act(~limits, cx, s), w0}, cx), start.same(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0, {==}),
      a => b => (a, (b, start.fits(~limits, Dr.St.walks(~limits, s, e), n, c, e, cx, s, w0, g => g, l)))))

def cut.goes(~limits: Cfg.Limits, sh: Bool, +as: List<&2, Cd.Atom>, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), es: {Dr.Mode.is_shared(o) == sh : Bool}, ih: Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w), p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, Dr.Atom.syms(e, as), fs, tb, o), Dr.Atom.syms(e, as)), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Bit.pick(~Dr.Pace, sh, u => Dr.Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.cut{as, d}, cx, e, fs, tb, o, w), u => Dr.Pace.loop(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w)), 1n+p, Dr.Acted{Dr.St.code(~limits, Cd.Code.cut{as, d}, cx, Here(Cd.Code.cut{as, d}, e, fs, tb, o), e), Dr.World.at(w, 1n+q)}, cx, t, h):
  match sh:
    case True{}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.cut{as, d}, cx, e, fs, tb, o, w, t, h)
    case False{}:
      %Equal.sym(Bool, Dr.Mode.is_shared(o), False{}, es) : Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w), 1n+p, Dr.Acted{Dr.St.cut(~limits, _, Dr.St.go(Here(Cd.Code.cut{as, d}, e, fs, tb, o), d, Dr.Atom.syms(e, as), tb)), Dr.World.at(w, 1n+q)}, cx, t, h)
      %Equal.sym(Dr.Mode, Dr.Mode.moved(o), o, moved.same(o, hr)) : Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w), 1n+p, Dr.Acted{Dr.Act.step{Here(d, Dr.Atom.syms(e, as), fs, tb, _)}, Dr.World.at(w, 1n+q)}, cx, t, h)
      moves(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w), d, p, q, cx, Dr.Atom.syms(e, as), fs, tb, o, w, t, h, hr, hs, ih)

def open.sym(~limits: Cfg.Limits, v: Dr.Sym, +a: Cd.Atom, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), ev: {Dr.Atom.sym(e, a) == v : Dr.Sym}, ih: @+x: Dr.Sym -> @+y: Dr.Sym -> Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o), Dr.Syms.append(e, Con{x, Con{y, Nil{}}})), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Sym.opened(~Dr.Pace, v, x => y => Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), u => Dr.Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w)), 1n+p, Dr.Acted{Dr.St.open(v, Here(Cd.Code.open{a, d}, e, fs, tb, o), d, e), Dr.World.at(w, 1n+q)}, cx, t, h):
  match v:
    case Dr.Sym.con{+x, +y}:
      %Equal.sym(Dr.Mode, Dr.Mode.moved(o), o, moved.same(o, hr)) : Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), 1n+p, Dr.Acted{Dr.Act.step{Here(d, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, _)}, Dr.World.at(w, 1n+q)}, cx, t, h)
      moves(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), d, p, q, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w, t, h, hr, hs, ih(x, y))
    case Dr.Sym.nam{+i}:
      %ev : Goes(~limits, Dr.Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w), 1n+p, Dr.Acted{Dr.St.open(_, Here(Cd.Code.open{a, d}, e, fs, tb, o), d, e), Dr.World.at(w, 1n+q)}, cx, t, h)
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w, t, h)
    case Dr.Sym.imm{+i}:
      %ev : Goes(~limits, Dr.Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w), 1n+p, Dr.Acted{Dr.St.open(_, Here(Cd.Code.open{a, d}, e, fs, tb, o), d, e), Dr.World.at(w, 1n+q)}, cx, t, h)
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w, t, h)

def open.goes(~limits: Cfg.Limits, long: Bool, +a: Cd.Atom, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), ih: @+x: Dr.Sym -> @+y: Dr.Sym -> Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o), Dr.Syms.append(e, Con{x, Con{y, Nil{}}})), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Bit.pick(~Dr.Pace, long, u => Dr.Pace.list(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w), u => Dr.Sym.opened(~Dr.Pace, Dr.Atom.sym(e, a), x => y => Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w), u => Dr.Pace.stop(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w))), 1n+p, Dr.Acted{Dr.St.code(~limits, Cd.Code.open{a, d}, cx, Here(Cd.Code.open{a, d}, e, fs, tb, o), e), Dr.World.at(w, 1n+q)}, cx, t, h):
  match long:
    case True{}:
      list.goes(~limits, 1n+p, 1n+q, Cd.Code.open{a, d}, cx, e, fs, tb, o, w, t, h, hr, hs, {==})
    case False{}:
      open.sym(~limits, Dr.Atom.sym(e, a), a, d, p, q, cx, e, fs, tb, o, w, t, h, hr, hs, {==}, ih)

def con.goes(~limits: Cfg.Limits, long: Bool, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), ih: Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w), p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o), Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)})), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Bit.pick(~Dr.Pace, long, u => Dr.Pace.list(~limits, 1n+p, 1n+q, Cd.Code.con{a, b, d}, cx, e, fs, tb, o, w), u => Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w)), 1n+p, Dr.Acted{Dr.St.code(~limits, Cd.Code.con{a, b, d}, cx, Here(Cd.Code.con{a, b, d}, e, fs, tb, o), e), Dr.World.at(w, 1n+q)}, cx, t, h):
  match long:
    case True{}:
      list.goes(~limits, 1n+p, 1n+q, Cd.Code.con{a, b, d}, cx, e, fs, tb, o, w, t, h, hr, hs, {==})
    case False{}:
      %Equal.sym(Dr.Mode, Dr.Mode.moved(o), o, moved.same(o, hr)) : Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w), 1n+p, Dr.Acted{Dr.Act.step{Here(d, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, _)}, Dr.World.at(w, 1n+q)}, cx, t, h)
      moves(~limits, Dr.Pace.loop(~limits, p, q, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w), d, p, q, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w, t, h, hr, hs, ih)

def push.goes(~limits: Cfg.Limits, +f: Cd.Code, +as: List<&2, Cd.Atom>, +d: Cd.Code, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), ih: Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w), p, Dr.Acted{Dr.St.code(~limits, d, cx, Here(d, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o)), e), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w), 1n+p, Dr.Acted{Dr.St.code(~limits, Cd.Code.push{f, as, d}, cx, Here(Cd.Code.push{f, as, d}, e, fs, tb, o), e), Dr.World.at(w, 1n+q)}, cx, t, h):
  %Equal.sym(Dr.Mode, Dr.Mode.moved(Dr.Mode.framed(o)), Dr.Mode.framed(o), moved.same(Dr.Mode.framed(o), runs.framed(o, hr))) : Goes(~limits, Dr.Pace.loop(~limits, p, q, d, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w), 1n+p, Dr.Acted{Dr.Act.step{Here(d, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, _)}, Dr.World.at(w, 1n+q)}, cx, t, h)
  moves(~limits, Dr.Pace.loop(~limits, p, q, d, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w), d, p, q, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w, t, h, runs.framed(o, hr), hs, ih)

def ret.goes(~limits: Cfg.Limits, fs: List<&2, Dr.Fr>, +a: Cd.Atom, +p: Nat, +q: Nat, +cx: Dr.Ctx, +e: Syms(), +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))),
  ih: @+f: Cd.Code -> @+vs: Syms() -> @+rest: List<&2, Dr.Fr> -> Goes(~limits, Dr.Pace.loop(~limits, p, q, f, cx, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), w), p, Dr.Acted{Dr.St.code(~limits, f, cx, Here(f, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)))), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), Dr.World.at(w, q)}, cx, t, h)) ->
  Goes(~limits, Dr.Pace.loop(~limits, 1n+p, 1n+q, Cd.Code.ret{a}, cx, e, fs, tb, o, w), 1n+p, Dr.Acted{Dr.St.code(~limits, Cd.Code.ret{a}, cx, Here(Cd.Code.ret{a}, e, fs, tb, o), e), Dr.World.at(w, 1n+q)}, cx, t, h):
  match fs:
    case Con{Dr.Fr{+f, +vs, Dr.Mark.one{}}, +rest}:
      %Equal.sym(Dr.Mode, Dr.Mode.moved(o), o, moved.same(o, hr)) : Goes(~limits, Dr.Pace.loop(~limits, p, q, f, cx, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), w), 1n+p, Dr.Acted{Dr.Act.step{Here(f, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(_, Dr.Mode.is_shared(_), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))))}, Dr.World.at(w, 1n+q)}, cx, t, h)
      moves(~limits, Dr.Pace.loop(~limits, p, q, f, cx, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), w), f, p, q, cx, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), w, t, h, runs.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), hr), hs, ih(f, vs, rest))
    case Con{Dr.Fr{+f, +vs, Dr.Mark.some{}}, +rest}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.ret{a}, cx, e, Con{Dr.Fr{f, vs, Dr.Mark.some{}}, rest}, tb, o, w, t, h)
    case Con{Dr.Fr{+f, +vs, Dr.Mark.two{}}, +rest}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.ret{a}, cx, e, Con{Dr.Fr{f, vs, Dr.Mark.two{}}, rest}, tb, o, w, t, h)
    case Nil{}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.ret{a}, cx, e, Nil{}, tb, o, w, t, h)

def loop.goes(~limits: Cfg.Limits, n: Nat, z: Nat, c: Cd.Code, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +hr: R.True(Dr.Mode.runs(o)), +hs: R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))))) ->
  Goes(~limits, Dr.Pace.loop(~limits, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e), Dr.World.at(w, z)}, cx, t, h):
  match n z c:
    case 0n +z0 +c0:
      stop.goes(~limits, 0n, z0, c0, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 0n +c0:
      stop.goes(~limits, 1n+p, 0n, c0, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.cut{+as, +d}:
      cut.goes(~limits, Dr.Mode.is_shared(o), as, d, p, q, cx, e, fs, tb, o, w, t, h, hr, hs, {==}, loop.goes(~limits, p, q, d, cx, Dr.Atom.syms(e, as), fs, tb, o, w, t, h, hr, hs))
    case 1n+(+p) 1n+(+q) Cd.Code.open{+a, +d}:
      open.goes(~limits, Dr.Code.lists(6n, d), a, d, p, q, cx, e, fs, tb, o, w, t, h, hr, hs, +x => +y => loop.goes(~limits, p, q, d, cx, Dr.Syms.append(e, Con{x, Con{y, Nil{}}}), fs, tb, o, w, t, h, hr, hs))
    case 1n+(+p) 1n+(+q) Cd.Code.con{+a, +b, +d}:
      con.goes(~limits, Dr.Code.lists(6n, d), a, b, d, p, q, cx, e, fs, tb, o, w, t, h, hr, hs, loop.goes(~limits, p, q, d, cx, Dr.Syms.snoc(e, Dr.Sym.con{Dr.Atom.sym(e, a), Dr.Atom.sym(e, b)}), fs, tb, o, w, t, h, hr, hs))
    case 1n+(+p) 1n+(+q) Cd.Code.push{+f, +as, +d}:
      push.goes(~limits, f, as, d, p, q, cx, e, fs, tb, o, w, t, h, hr, hs, loop.goes(~limits, p, q, d, cx, e, Con{Dr.Fr{f, Dr.Atom.syms(e, as), Dr.Mark.one{}}, fs}, tb, Dr.Mode.framed(o), w, t, h, runs.framed(o, hr), hs))
    case 1n+(+p) 1n+(+q) Cd.Code.ret{+a}:
      ret.goes(~limits, fs, a, p, q, cx, e, tb, o, w, t, h, hr, hs, +f => +vs => +rest => loop.goes(~limits, p, q, f, cx, Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), rest, tb, Dr.Mode.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a))), w, t, h, runs.enter(o, Dr.Mode.is_shared(o), Dr.Syms.snoc(vs, Dr.Atom.sym(e, a)), hr), hs))
    case 1n+(+p) 1n+(+q) Cd.Code.lit{+x0}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.lit{x0}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.eval{+x0}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.eval{x0}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.app{+x0, +x1, +x2}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.app{x0, x1, x2}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.apply{+x0, +x1, +x2}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.apply{x0, x1, x2}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.call{+x0, +x1}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.call{x0, x1}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.jump{+x0}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.jump{x0}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.tup{+x0, +x1, +x2, +x3}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.tup{x0, x1, x2, x3}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.clo{+x0, +x1, +x2, +x3}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.clo{x0, x1, x2, x3}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.exp{+x0, +x1, +x2}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.exp{x0, x1, x2}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.pap{+x0, +x1, +x2, +x3}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.pap{x0, x1, x2, x3}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.split{+x0, +x1, +x2}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.split{x0, x1, x2}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.unpair{+x0, +x1}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.unpair{x0, x1}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.data{+x0, +x1}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.data{x0, x1}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.mat{+x0, +x1, +x2, +x3}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.mat{x0, x1, x2, x3}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.case{+x0, +x1, +x2, +x3, +x4}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.case{x0, x1, x2, x3, x4}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.rfl{+x0, +x1}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.rfl{x0, x1}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.min{+x0, +x1}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.min{x0, x1}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.more{+x0, +x1, +x2}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.more{x0, x1, x2}, cx, e, fs, tb, o, w, t, h)
    case 1n+(+p) 1n+(+q) Cd.Code.stuck{}:
      stop.goes(~limits, 1n+p, 1n+q, Cd.Code.stuck{}, cx, e, fs, tb, o, w, t, h)

def all.l(a: Bool, -b: Bool, h: R.True(Dr.Bool.all(a, u => b))) -> R.True(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def pick.goes(~limits: Cfg.Limits, ok: Bool, +n: Nat, +z: Nat, +c: Cd.Code, +cx: Dr.Ctx, +e: Syms(), +fs: List<&2, Dr.Fr>, +tb: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, +k: {Dr.Bool.all(Dr.Mode.runs(o), u => Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))) == ok : Bool}) ->
  Goes(~limits, Dr.Pace.pick(~limits, ok, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)), Dr.World.at(w, z)}, cx, t, h):
  match ok:
    case True{}:
      +hr = {all.l(Dr.Mode.runs(o), Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))), k) : R.True(Dr.Mode.runs(o))}
      +hs = {all.r(Dr.Mode.runs(o), Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))), k) : R.True(Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits))))}
      %Equal.sym(Dr.Act, Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)), Dr.St.code(~limits, c, cx, Here(c, e, fs, tb, o), e), act.code(~limits, o, c, e, fs, tb, cx, hr, hs)) : Goes(~limits, Dr.Pace.loop(~limits, n, z, c, cx, e, fs, tb, o, w), n, Dr.Acted{_, Dr.World.at(w, z)}, cx, t, h)
      loop.goes(~limits, n, z, c, cx, e, fs, tb, o, w, t, h, hr, hs)
    case False{}:
      goes.of(~limits, Dr.Pace.run(~limits, Dr.Run.code{c, e}, n, cx, Here(c, e, fs, tb, o), Dr.World.at(w, z)), n, Dr.Acted{Dr.St.act(~limits, cx, Here(c, e, fs, tb, o)), Dr.World.at(w, z)}, cx, t, h, run.same(~limits, Dr.Run.code{c, e}, n, cx, Here(c, e, fs, tb, o), Dr.World.at(w, z), {==}))

# the act of the state s
def from.goes(~limits: Cfg.Limits, +z: Nat, +n: Nat, +cx: Dr.Ctx, s: Dr.St, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser) -> Goes(~limits, Dr.Pace.from(~limits, z, n, cx, s, w), n, Dr.Acted{Dr.St.act(~limits, cx, s), Dr.World.at(w, z)}, cx, t, h):
  match s:
    case Dr.St{Dr.Run.code{+c, +e}, +fs, +tb, +o}:
      pick.goes(~limits, Dr.Bool.all(Dr.Mode.runs(o), u => Nat.is_lt(Dr.Tab.vals(tb), Cfg.limit(~Dr.Block.limit(limits)))), n, z, c, cx, e, fs, tb, o, w, t, h, {==})
    case Dr.St{Dr.Run.val{_}, _, _, _}:
      ({==}, (Unit{}, Ki.le.refl(n)))
    case Dr.St{Dr.Run.app{_, _, _}, _, _, _}:
      ({==}, (Unit{}, Ki.le.refl(n)))
    case Dr.St{Dr.Run.args{_, _}, _, _, _}:
      ({==}, (Unit{}, Ki.le.refl(n)))

def next.goes(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +s: Dr.St, w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser) -> Goes(~limits, Dr.Pace.next(~limits, n, cx, s, w), n, Dr.World.next(~limits, cx, s, w), cx, t, h):
  match w:
    case Dr.World{+u, +ms, +td, 1n+(+z), +pl}:
      from.goes(~limits, z, n, cx, s, Dr.World{u, ms, td, 1n+z, pl}, t, h)
    case Dr.World{_, _, _, 0n, _}:
      ({==}, (Unit{}, Ki.le.refl(n)))

def of.same(~limits: Cfg.Limits, -n: Nat, +cx: Dr.Ctx, r: Dr.Acted) -> Ran(~limits, Dr.Pace.of(n, r), n, r, cx):
  match r:
    case Dr.Acted{a, w}:
      ({==}, ({==}, Unit{}))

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

def jump.same(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -f: Fl.Code -> Dr.World -> Dr.Driven, -g: Fl.Code -> Dr.World -> Dr.Driven, k: @+c: Fl.Code -> @+w: Dr.World -> {f(c, w) == g(c, w) : Dr.Driven}) ->
  {Dr.Plain.jump(~limits, w, cx, t, f) == Dr.Plain.jump(~limits, w, cx, t, g) : Dr.Driven}:
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+q}}:
      k(Dr.Plain.code(cx, q, t), Dr.World{u, ms, td, z, Some{q}})
    case Dr.World{+u, +ms, +td, +z, None{}}:
      new.same(Dr.World.place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, f, g, k)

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
      shape.if(Nat.is_lt(n, Nu.n16()), n, f, g, f0, g0, k, k0)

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

# m is no less than the steps that q has left
def Same(~limits: Cfg.Limits, -m: Nat, -cx: Dr.Ctx, -t: Dr.Tpl, -q: Dr.Pace, -h: Dr.Chooser) -> Data:
  {Dr.Drive.fast(~limits, m, cx, t, q, h) == Dr.Drive.run(~limits, Pace.left(q), cx, t, Pace.acted(~limits, cx, q), h) : Dr.Driven}

def next.fits(~limits: Cfg.Limits, +p: Nat, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser) -> Pace.fits(~limits, Dr.Pace.next(~limits, p, cx, s, w)):
  Ki.p3.use({Dr.Drive.run(~limits, Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.next(~limits, p, cx, s, w)), h) == Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h) : Dr.Driven}, Pace.fits(~limits, Dr.Pace.next(~limits, p, cx, s, w)), Ki.Le(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), p),
    Pace.fits(~limits, Dr.Pace.next(~limits, p, cx, s, w)), next.goes(~limits, p, cx, s, w, t, h), _ => f => _ => f)

def next.le(~limits: Cfg.Limits, +l: Nat, +p: Nat, +cx: Dr.Ctx, +s: Dr.St, +w: Dr.World, +t: Dr.Tpl, +h: Dr.Chooser, k: Ki.Le(p, l)) -> Ki.Le(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), l):
  Ki.p3.use({Dr.Drive.run(~limits, Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.next(~limits, p, cx, s, w)), h) == Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h) : Dr.Driven}, Pace.fits(~limits, Dr.Pace.next(~limits, p, cx, s, w)), Ki.Le(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), p),
    Ki.Le(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), l), next.goes(~limits, p, cx, s, w, t, h), _ => _ => j => Ki.le.trans(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), p, l, j, k))

def on(~limits: Cfg.Limits, -l: Nat, +p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +s: Dr.St, +w: Dr.World, +h: Dr.Chooser, i: Same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h)) -> {Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h) == Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h) : Dr.Driven}:
  Ki.p3.use({Dr.Drive.run(~limits, Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.next(~limits, p, cx, s, w)), h) == Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h) : Dr.Driven}, Pace.fits(~limits, Dr.Pace.next(~limits, p, cx, s, w)), Ki.Le(Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), p),
    {Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h) == Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h) : Dr.Driven}, next.goes(~limits, p, cx, s, w, t, h), e => _ => _ =>
    Equal.trans(Dr.Driven, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h), Dr.Drive.run(~limits, Pace.left(Dr.Pace.next(~limits, p, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.next(~limits, p, cx, s, w)), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), i, e))

def fast.same(~limits: Cfg.Limits, m: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, q: Dr.Pace, +h: Dr.Chooser, f: Pace.fits(~limits, q), +k: Ki.Le(Pace.left(q), m)) -> Same(~limits, m, cx, t, q, h):
  match m q:
    case 0n Dr.Pace.act{0n, Dr.Act.step{_}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.bind{_, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.hold{_, _, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.fork{_, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.guard{_, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.shape{_, _, _, _, _, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.ask{_, _, _, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.memo{_}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.end{_, _}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.fields{_}, _}:
      {==}
    case 0n Dr.Pace.act{0n, Dr.Act.fail{}, _}:
      {==}
    case 0n Dr.Pace.act{1n+(+p), +a, +w}:
      K.ff(Same(~limits, 0n, cx, t, Dr.Pace.act{1n+p, a, w}, h), k)
    case 0n Dr.Pace.walk{1n+(+p), +c, +e, +s, +w}:
      K.ff(Same(~limits, 0n, cx, t, Dr.Pace.walk{1n+p, c, e, s, w}, h), k)
    case 0n Dr.Pace.walk{0n, +c, +e, +s, +w}:
      Ki.p4.use({Dr.Drive.run(~limits, 1n, cx, t, Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w}, h) == Dr.Drive.run(~limits, Pace.left(Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), h) : Dr.Driven},
        {Dr.Driven{None{}, w, h} == Dr.Drive.run(~limits, 0n, cx, t, Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w}, h) : Dr.Driven}, Pace.fits(~limits, Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), Ki.Le(Pace.left(Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), 0n),
        Same(~limits, 0n, cx, t, Dr.Pace.walk{0n, c, e, s, w}, h), step.at(~limits, c, 0n, cx, t, w, h, e, s, f), _ => g => _ => _ => g)
    case 1n+_ Dr.Pace.act{0n, Dr.Act.step{_}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.bind{_, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.hold{_, _, _, _, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.fork{_, _, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.guard{_, _, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.shape{_, _, _, _, _, _, _, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.ask{_, _, _, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.memo{_}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.end{_, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.fields{_}, _}:
      {==}
    case 1n+_ Dr.Pace.act{0n, Dr.Act.fail{}, _}:
      {==}
    case 1n+(+l) Dr.Pace.walk{0n, +c, +e, +s, +w}:
      Ki.p4.use({Dr.Drive.run(~limits, 1n, cx, t, Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w}, h) == Dr.Drive.run(~limits, Pace.left(Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), cx, t, Pace.acted(~limits, cx, Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), h) : Dr.Driven},
        {Dr.Driven{None{}, w, h} == Dr.Drive.run(~limits, 0n, cx, t, Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w}, h) : Dr.Driven}, Pace.fits(~limits, Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), Ki.Le(Pace.left(Dr.Pace.step(~limits, 0n, c, e, cx, s, w)), 0n),
        Same(~limits, 1n+l, cx, t, Dr.Pace.walk{0n, c, e, s, w}, h), step.at(~limits, c, 0n, cx, t, w, h, e, s, f), _ => g => _ => _ => g)
    case 1n+_ Dr.Pace.act{1n+_, Dr.Act.end{_, _}, _}:
      {==}
    case 1n+_ Dr.Pace.act{1n+_, Dr.Act.fields{_}, _}:
      {==}
    case 1n+_ Dr.Pace.act{1n+_, Dr.Act.fail{}, _}:
      {==}
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.step{+s}, +w}:
      on(~limits, l, p, cx, t, s, w, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h, next.fits(~limits, p, cx, s, w, t, h), next.le(~limits, l, p, cx, s, w, t, h, k)))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.bind{+b, +s}, +w}:
      %Equal.sym(Dr.Driven, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), on(~limits, l, p, cx, t, s, w, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h, next.fits(~limits, p, cx, s, w, t, h), next.le(~limits, l, p, cx, s, w, t, h, k)))) : {Dr.Driven.bind(b, _) == Dr.Driven.bind(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h)) : Dr.Driven}
      {==}
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.hold{+b0, +as, +i, +nd, +s}, +w}:
      held.same(Dr.Placed.held(Dr.World.place(~limits, w, b0), cx, b0, as, i, nd, s), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s2, w2), h)), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h)), b => s2 => w2 =>
        (%Equal.sym(Dr.Driven, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s2, w2), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h), on(~limits, l, p, cx, t, s2, w2, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s2, w2), h, next.fits(~limits, p, cx, s2, w2, t, h), next.le(~limits, l, p, cx, s2, w2, t, h, k)))) : {Dr.Driven.held(b, _) == Dr.Driven.held(b, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h)) : Dr.Driven}; {==}))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.guard{+u, +a, +s}, +w}:
      jump.same(~limits, w, cx, t, c => w2 => Dr.Driven.guard(u, a, c, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w2), h)), c => w2 => Dr.Driven.guard(u, a, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)), c => w2 =>
        (%Equal.sym(Dr.Driven, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w2), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h), on(~limits, l, p, cx, t, s, w2, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w2), h, next.fits(~limits, p, cx, s, w2, t, h), next.le(~limits, l, p, cx, s, w2, t, h, k)))) : {Dr.Driven.guard(u, a, c, _) == Dr.Driven.guard(u, a, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)) : Dr.Driven}; {==}))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.ask{+z, +k0, +yes, +no}, +w}:
      chosen.same(Dr.Chooser.ask(h, z, k0), yes, no, s => h2 => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h2), s => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2), s => h2 => on(~limits, l, p, cx, t, s, w, h2, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h2, next.fits(~limits, p, cx, s, w, t, h2), next.le(~limits, l, p, cx, s, w, t, h2, k))))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.memo{+s}, +w}:
      +r = Dr.World.recall(~limits, s, w)
      Ki.p3.use({Pace.acted(~limits, cx, Dr.Pace.of(p, r)) == r : Dr.Acted}, {Pace.left(Dr.Pace.of(p, r)) == p : Nat}, Pace.fits(~limits, Dr.Pace.of(p, r)), Same(~limits, 1n+l, cx, t, Dr.Pace.act{1n+p, Dr.Act.memo{s}, w}, h), of.same(~limits, p, cx, r), e => +j => g =>
        (%e : {Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.of(p, r), h) == Dr.Drive.run(~limits, p, cx, t, _, h) : Dr.Driven};
          (%j : {Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.of(p, r), h) == Dr.Drive.run(~limits, _, cx, t, Pace.acted(~limits, cx, Dr.Pace.of(p, r)), h) : Dr.Driven};
            fast.same(~limits, l, cx, t, Dr.Pace.of(p, r), h, g, (%Equal.sym(Nat, Pace.left(Dr.Pace.of(p, r)), p, j) : Ki.Le(_, l); k)))))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.shape{+a, +k0, +x, +y, +z, +s, +m2, +g}, +w}:
      shape.same(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, z, k0))),
        r => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k0, r}, o, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2))),
        r => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k0, r}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m2, w2), h2))),
        u => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, g, w), h), u => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h),
        r => jump.same(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k0, r}, o, Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2)),
          o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k0, r}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m2, w2), h2)), o => w1 =>
          fork.same(Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h), on(~limits, l, p, cx, t, Dr.St.shaped(s, a, k0, x, y, z, r), w1, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1), h, next.fits(~limits, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1, t, h), next.le(~limits, l, p, cx, Dr.St.shaped(s, a, k0, x, y, z, r), w1, t, h, k))), Dr.Fork.arm{a, k0, r}, o,
            w2 => h2 => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m2, w2), h2), w2 => h2 => on(~limits, l, p, cx, t, m2, w2, h2, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2, next.fits(~limits, p, cx, m2, w2, t, h2), next.le(~limits, l, p, cx, m2, w2, t, h2, k))))),
        u => on(~limits, l, p, cx, t, g, w, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, g, w), h, next.fits(~limits, p, cx, g, w, t, h), next.le(~limits, l, p, cx, g, w, t, h, k))))
    case 1n+(+l) Dr.Pace.act{1n+(+p), Dr.Act.fork{+o, +s, +m2}, +w}:
      fork.same(Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h), Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), on(~limits, l, p, cx, t, s, w, h, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, s, w), h, next.fits(~limits, p, cx, s, w, t, h), next.le(~limits, l, p, cx, s, w, t, h, k))), o, Fl.Code.stuck{},
        w2 => h2 => Dr.Drive.fast(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m2, w2), h2), w2 => h2 => on(~limits, l, p, cx, t, m2, w2, h2, fast.same(~limits, l, cx, t, Dr.Pace.next(~limits, p, cx, m2, w2), h2, next.fits(~limits, p, cx, m2, w2, t, h2), next.le(~limits, l, p, cx, m2, w2, t, h2, k))))
    case 1n+(+l) Dr.Pace.walk{1n+(+p), +c, +e, +s, +w}:
      +q2 = Dr.Pace.step(~limits, p, c, e, cx, s, w)
      +r = {Dr.Acted{Dr.St.act(~limits, cx, At(s, c, Dr.Env.syms(e))), w} : Dr.Acted}
      Ki.p4.use({Dr.Drive.run(~limits, 1n+p, cx, t, r, h) == Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h) : Dr.Driven}, {Dr.Driven{None{}, w, h} == Dr.Drive.run(~limits, 0n, cx, t, r, h) : Dr.Driven}, Pace.fits(~limits, q2), Ki.Le(Pace.left(q2), p),
        Same(~limits, 1n+l, cx, t, Dr.Pace.walk{1n+p, c, e, s, w}, h), step.at(~limits, c, p, cx, t, w, h, e, s, f), g => _ => i => j =>
        Equal.trans(Dr.Driven, Dr.Drive.fast(~limits, l, cx, t, q2, h), Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h), Dr.Drive.run(~limits, 1n+p, cx, t, r, h),
          fast.same(~limits, l, cx, t, q2, h, i, Ki.le.trans(Pace.left(q2), p, l, j, k)), Equal.sym(Dr.Driven, Dr.Drive.run(~limits, 1n+p, cx, t, r, h), Dr.Drive.run(~limits, Pace.left(q2), cx, t, Pace.acted(~limits, cx, q2), h), g)))

# LAW: the code of a template is what Drive.run gives
def drive.of(~limits: Cfg.Limits, +s: Dr.St, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser) ->
  {Dr.Tpl.drive.of(~limits, Some{s}, cx, t, w, h) == Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s, Dr.World.plain(w, None{})), h) : Dr.Driven}:
  +n = Dr.Drive.depth(Dr.World.left(w))
  +w0 = Dr.World.plain(w, None{})
  on(~limits, n, n, cx, t, s, w0, h, fast.same(~limits, n, cx, t, Dr.Pace.next(~limits, n, cx, s, w0), h, next.fits(~limits, n, cx, s, w0, t, h), next.le(~limits, n, n, cx, s, w0, t, h, Ki.le.refl(n))))
