# Drive: a second path to a shared state
# ======================================
#
# Law recall.ok. The path goes to the block of the state, or on in the state itself.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./code_tail.bend as Ta
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_leave.bend as Le
import ./code_out.bend as Ou

# the act of r is right
def Acted.right(r: Dr.Acted, -x: R.Cx, +env: Fl.Val) -> Data:
  match r:
    case Dr.Acted{a, _}:
      R.Act.is(a, x, env)

def or.ok(m: Maybe<&2, Dr.Act>, -other: Unit -> Dr.Act, -x: R.Cx, -env: Fl.Val, h: A.Maybe.right(m, x, env), g: R.Act.is(other(Unit{}), x, env)) -> R.Act.is(Dr.Act.or(m, other), x, env):
  match m:
    case Some{_}:
      h
    case None{}:
      g

# go on with s, on this path alone
def on.ok(+s: Dr.St, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> R.Act.is(Dr.Act.step{Dr.St.shared(s, False{})}, x, env):
  Ac.shared.ok(s, False{}, x, env, h)

# The template that the state has
# -------------------------------

# Dr.Recall.go, for the act m of the jump
def Hit.go(copy: Bool, m: Maybe<&2, Dr.Act>, +s: Dr.St, w: Dr.World) -> Dr.Acted:
  match copy:
    case True{}:
      Dr.Acted{Dr.Act.step{Dr.St.shared(s, False{})}, w}
    case False{}:
      Dr.Acted{Dr.Act.or(m, u => Dr.Act.step{Dr.St.shared(s, False{})}), w}

# Dr.Recall.hit, for the act m of the jump
def Hit.acted(~limits: Cfg.Limits, i: Dr.Hit, m: Maybe<&2, Dr.Act>, +s: Dr.St, +g: Dr.Tpl, +w: Dr.World) -> Dr.Acted:
  match i:
    case Dr.Hit.none{}:
      Dr.Acted{Dr.Act.step{Dr.St.shared(s, False{})}, Dr.World.memo(~limits, w, Dr.Tpl.hash(g), Dr.Memo.tpl{g, None{}})}
    case _:
      Hit.go(Dr.Recall.copies(~limits, s, w), m, s, w)

def go.eq(~limits: Cfg.Limits, copy: Bool, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> {Dr.Recall.go(~limits, copy, s, g, as, w) == Hit.go(copy, Dr.St.goto(~limits, s, g, as), s, w) : Dr.Acted}:
  match copy:
    case True{}:
      {==}
    case False{}:
      {==}

def hit.eq(~limits: Cfg.Limits, i: Dr.Hit, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World) -> {Dr.Recall.hit(~limits, i, s, g, as, w) == Hit.acted(~limits, i, Dr.St.goto(~limits, s, g, as), s, g, w) : Dr.Acted}:
  match i:
    case Dr.Hit.none{}:
      {==}
    case Dr.Hit.open{}:
      go.eq(~limits, Dr.Recall.copies(~limits, s, w), s, g, as, w)
    case Dr.Hit.at{_}:
      go.eq(~limits, Dr.Recall.copies(~limits, s, w), s, g, as, w)

def go.ok(copy: Bool, m: Maybe<&2, Dr.Act>, +s: Dr.St, -w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(m, x, env)) -> Acted.right(Hit.go(copy, m, s, w), x, env):
  match copy:
    case True{}:
      on.ok(s, x, env, h)
    case False{}:
      or.ok(m, u => Dr.Act.step{Dr.St.shared(s, False{})}, x, env, l, on.ok(s, x, env, h))

def acted.ok(~limits: Cfg.Limits, i: Dr.Hit, m: Maybe<&2, Dr.Act>, +s: Dr.St, +g: Dr.Tpl, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(m, x, env)) -> Acted.right(Hit.acted(~limits, i, m, s, g, w), x, env):
  match i:
    case Dr.Hit.none{}:
      on.ok(s, x, env, h)
    case Dr.Hit.open{}:
      go.ok(Dr.Recall.copies(~limits, s, w), m, s, w, x, env, h, l)
    case Dr.Hit.at{_}:
      go.ok(Dr.Recall.copies(~limits, s, w), m, s, w, x, env, h, l)

def hit.ok(~limits: Cfg.Limits, +i: Dr.Hit, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(Dr.St.goto(~limits, s, g, as), x, env)) -> Acted.right(Dr.Recall.hit(~limits, i, s, g, as, w), x, env):
  %Equal.sym(Dr.Acted, Dr.Recall.hit(~limits, i, s, g, as, w), Hit.acted(~limits, i, Dr.St.goto(~limits, s, g, as), s, g, w), hit.eq(~limits, i, s, g, as, w)) : Acted.right(_, x, env)
  acted.ok(~limits, i, Dr.St.goto(~limits, s, g, as), s, g, w, x, env, h, l)

def boxes.ok(~limits: Cfg.Limits, copy: Bool, +s: Dr.St, -w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(Dr.St.box(~limits, s), x, env)) -> Acted.right(Dr.Recall.boxes(~limits, copy, s, w), x, env):
  match copy:
    case True{}:
      on.ok(s, x, env, h)
    case False{}:
      or.ok(Dr.St.box(~limits, s), u => Dr.Act.step{Dr.St.shared(s, False{})}, x, env, l, on.ok(s, x, env, h))

def box.ok(~limits: Cfg.Limits, i: Dr.Hit, +s: Dr.St, +g: Dr.Tpl, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(Dr.St.box(~limits, s), x, env)) -> Acted.right(Dr.Recall.box(~limits, i, s, g, w), x, env):
  match i:
    case Dr.Hit.none{}:
      on.ok(s, x, env, h)
    case Dr.Hit.open{}:
      boxes.ok(~limits, Dr.Recall.copies(~limits, s, w), s, w, x, env, h, l)
    case Dr.Hit.at{_}:
      boxes.ok(~limits, Dr.Recall.copies(~limits, s, w), s, w, x, env, h, l)

def few.ok(~limits: Cfg.Limits, few: Bool, +s: Dr.St, +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env), l: A.Maybe.right(Dr.St.leave.if(~limits, few, s, g, as), x, env)) -> Acted.right(Dr.Recall.if(~limits, few, s, g, as, w), x, env):
  match few:
    case True{}:
      hit.ok(~limits, Dr.World.find(~limits, w, g), s, g, as, w, x, env, h, l)
    case False{}:
      box.ok(~limits, Dr.World.find(~limits, w, g), s, g, w, x, env, h, l)

# a name that the template of the code c misses is one of the state. ks: what K held at first
def top.miss(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +xs: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +i: Nat, +g: Dr.Tpl, +m: {Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), sl) == Dr.Made.miss{i, g} : Dr.Made},
  ks: Sigma<&2, &2, List<&2, Dr.Sym>, e0 => Sigma<&2, &2, Cd.Val, ys => R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)>>) -> R.Named(r, i):
  Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
    {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}), R.Named(r, i),
    Ta.frs.part(fs, Dr.Frs.count(fs, True{}, Cfg.limit(~Dr.Frs.room(limits))), R.Cx.defs(x), r, R.Cx.frames(x), hs, b),
    gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
      {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Named(r, i), q,
      a => a2 => Le.miss.of(~limits, i, g, t, x, env, r, T.Way.is_first(Fl.Way.run{}), gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs, ks,
        (%m : Le.Leads(~limits, _, T.Way.is_first(Fl.Way.run{}), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs); Le.tpl.leads(~limits, Fl.Way.run{}, c, e, Dr.Frs.top(~limits, fs), sl, t, x, env, r, tb, xs, d, gs, hs, a2)
          : Le.Leads(~limits, Dr.Made.miss{i, g}, T.Way.is_first(Fl.Way.run{}), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs)))))

def code.miss(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +i: Nat, +g: Dr.Tpl,
  +m: {Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)) == Dr.Made.miss{i, g} : Dr.Made}) -> R.Named(r, i):
  St.ok.use(Dr.Run.code{c, e}, fs, t, o, x, env, r, n, R.Named(r, i), h,
    tb => at => _ => l => _ => _ => St.here.use(c, e, fs, t, o, x, r, n, R.Named(r, i), at,
      xs => hs => b => d => _ => top.miss(~limits, c, e, fs, Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d, hs, b, i, g, m, Le.held.use(Dr.Mode.start(o), fs, x, r, n, l))))

# m: the template of the state
def made.ok(~limits: Cfg.Limits, m: Dr.Made, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +w: Dr.World, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  q: {Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})) == m : Dr.Made}) -> Acted.right(Dr.Recall.made(~limits, m, Dr.St{Dr.Run.code{c, e}, fs, t, o}, w), x, env):
  match m:
    case Dr.Made.ok{+g, +as}:
      few.ok(~limits, Nat.is_le(List.length(&2, Fl.Atom, as), Cfg.limit(~Dr.Jump.limit(limits))), Dr.St{Dr.Run.code{c, e}, fs, t, o}, g, as, w, x, env, (r, (n, h)), Ou.leave.run(~limits, Dr.Run.code{c, e}, fs, t, o, x, env, r, n, h, g, as, q))
    case Dr.Made.miss{+i, +g}:
      Ac.task.act(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n, h, i, code.miss(~limits, c, e, fs, t, o, x, env, r, n, h, i, g, (%Fu.top.is(~limits, c, e, fs, t, o) : {_ == Dr.Made.miss{i, g} : Dr.Made}; q)))
    case Dr.Made.no{}:
      on.ok(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, (r, (n, h)))

# The law
# -------

# there: the World knows the state
def recall.of(~limits: Cfg.Limits, there: Bool, s: Dr.St, +w: Dr.World, +x: R.Cx, +env: Fl.Val, h: R.Right(s, x, env)) -> Acted.right(Dr.Recall.of(~limits, there, s, Dr.St.topped(~limits, s), w), x, env):
  match there s:
    case False{} +s0:
      on.ok(s0, x, env, h)
    case True{} Dr.St{Dr.Run.code{+c, +e}, +fs, +t, +o}:
      (+r, q) = h
      (+n, +ok) = q
      %Equal.sym(Dr.Acted, Dr.Recall.of(~limits, True{}, Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}), w), Dr.Recall.made(~limits, Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})), Dr.St{Dr.Run.code{c, e}, fs, t, o}, w), Fu.recall.is(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}), w)) : Acted.right(_, x, env)
      made.ok(~limits, Dr.St.made(~limits, Dr.St.topped(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o})), c, e, fs, t, o, w, x, env, r, n, ok, {==})
    case True{} Dr.St{Dr.Run.val{+y}, +fs, +t, +o}:
      on.ok(Dr.St{Dr.Run.val{y}, fs, t, o}, x, env, h)
    case True{} Dr.St{Dr.Run.app{+d, +f, +y}, +fs, +t, +o}:
      on.ok(Dr.St{Dr.Run.app{d, f, y}, fs, t, o}, x, env, h)
    case True{} Dr.St{Dr.Run.args{+k, +p}, +fs, +t, +o}:
      on.ok(Dr.St{Dr.Run.args{k, p}, fs, t, o}, x, env, h)

def W.recall.ok(limits, x, s, env, h, w, a, w2, e):
  %e : Acted.right(_, x, env)
  recall.of(~limits, Dr.World.has(w, Dr.St.hash(Dr.St.topped(~limits, s))), s, w, x, env, h)
