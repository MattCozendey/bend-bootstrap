# Drive, codes: going on in another block
# =======================================
#
# The state goes on in the block of its template, which gets its values from a jump, or
# from a frame when they are too many. The block starts with values that K held at the
# start of the code at hand.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./waits.bend as Wa
import ./tab_spec.bend as T
import ./tab_fuel.bend as Fu
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_st.bend as St
import ./code_act.bend as Ac
import ./code_tail.bend as Ta
import ./code_ret.bend as Re
# the laws of other packages that the proofs use are filled in these files
import ./tab_go.bend as Tg

# Jumps
# -----

# the end e on the frames gs, when the block goes on in the one of h
def Goes(-e: Dr.End, -h: Dr.Tpl, -as: List<&2, Fl.Atom>, -first: Bool, -x: R.Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>) -> Type:
  @q: Sigma<&2, &2, Fl.Val, vs => R.P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, R.Enters(h, x, T.First.of(first, vs), gs))> -> R.End.is(e, x, env, gs)

# ok: K held the values that the block needs. fu: the fuel; fs2: the frames that wait
def jump.if(~limits: Cfg.Limits, ok: Bool, +fu: Nat, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  +w: R.Went(Dr.Mode.goes(o), x, n), +s: Cd.State, +k: {R.Cx.at(x, n) == Cd.Step.next{s} : Cd.Step}, +l: Nat, +m: R.Held(x, n, 4n, l), +fs2: List<&2, Dr.Fr>, +gs: List<&2, Cd.Frame>, +a: St.Below(fs2, x, r, gs),
  +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +first: Bool, +en: Dr.End, j: T.Made.jumps(T.Kept.if(ok, Dr.Made.ok{g, as}), first, x, env, r, gs, Cd.Step.next{s}, l), z: Goes(en, g, as, first, x, env, gs), tp: Wa.Need(fs2, en, gs)) ->
  A.Maybe.right(Dr.Act.if(ok, u => Dr.St.end(Dr.Frs.pushes(~limits, fu, t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), fs2), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, en)), x, env):
  match ok:
    case True{}:
      Ta.push.ok(~limits, fu, Dr.Run.code{c, e}, fs, t, o, Dr.Mode.goes(o), fs2, en, x, env, r, n, h, gs, a, tp, q => z(Ta.enters.of(g, as, first, x, env, gs, Cd.Step.next{s}, l, j, n, Re.went.now(Dr.Mode.goes(o), x, n, w, q), k, m)))
    case False{}:
      Unit{}

# the same from what K held: ev, the environment that the code at hand started with
def jump.ev(~limits: Cfg.Limits, ev: Maybe<&2, List<&2, Dr.Sym>>, +fu: Nat, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  +w: R.Went(Dr.Mode.goes(o), x, n), +xs: Cd.Val, +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, hs}} : Cd.Step}, m: R.Kept(ev, fs, x, r, n), +fs2: List<&2, Dr.Fr>, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs2, x, r, gs), +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +first: Bool, +en: Dr.End,
  j: @+e0: List<&2, Dr.Sym> -> @+ys: Cd.Val -> @+d: R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys) -> T.Made.jumps(T.Made.kept(~limits, Dr.Made.ok{g, as}, t, e0), first, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs)),
  z: Goes(en, g, as, first, x, env, gs), tp: Wa.Need(fs2, en, gs)) ->
  A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(~limits, ev, t, Dr.Tpl.env(g, as)), u => Dr.St.end(Dr.Frs.pushes(~limits, fu, t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), fs2), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, en)), x, env):
  match ev:
    case Some{+e0}:
      (+ys, q) = m
      (+hs2, q2) = q
      (+d, q3) = q2
      (b2, l) = q3
      %Equal.sym(Bool, Dr.St.keeps.of(~limits, Some{e0}, t, Dr.Tpl.env(g, as)), Dr.Atoms.within(Dr.Tpl.env(g, as), Dr.Env.atoms(~limits, t, e0)), Fu.keeps.is(~limits, e0, t, Dr.Tpl.env(g, as))) :
        A.Maybe.right(Dr.Act.if(_, u => Dr.St.end(Dr.Frs.pushes(~limits, fu, t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), fs2), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, en)), x, env)
      jump.if(~limits, Dr.Atoms.within(Dr.Tpl.env(g, as), Dr.Env.atoms(~limits, t, e0)), fu, c, e, fs, t, o, x, env, r, n, h, w, Cd.State{c, xs, hs}, k, R.Gives(ys, hs),
        (%Ki.some.one(List<&2, Cd.Frame>, D.Frs.den(R.Cx.defs(x), r, fs, R.Cx.frames(x)), hs2, hs, b2, b) : R.Held(x, n, 4n, R.Gives(ys, _)); l), fs2, gs, a, g, as, first, en,
        (%Fu.kept.is(~limits, g, as, t, e0) : T.Made.jumps(_, first, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs)); j(e0, ys, d)), z, tp)
    case None{}:
      Unit{}

# Templates
# ---------

# the environment that K held, if the state knows it; else the empty one will do
def held.use(ev: Maybe<&2, List<&2, Dr.Sym>>, -fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -n: Nat, m: R.Kept(ev, fs, x, r, n)) -> Sigma<&2, &2, List<&2, Dr.Sym>, e0 => Sigma<&2, &2, Cd.Val, ys => R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)>>:
  match ev:
    case Some{+e0}:
      (+ys, q) = m
      (_, q2) = q
      (d, _) = q2
      (e0, (ys, d))
    case None{}:
      (Nil{}, (Cd.Val.nil{}, {==}))

# m, with the place of K that a jump to it gets to
def Leads(~limits: Cfg.Limits, -m: Dr.Made, -first: Bool, -t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -gs: List<&2, Cd.Frame>, -p: Cd.Step, -hs: List<&2, Cd.Frame>) -> Type:
  @+e0: List<&2, Dr.Sym> -> @+ys: Cd.Val -> @+d: R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys) -> T.Made.jumps(T.Made.kept(~limits, m, t, e0), first, x, env, r, gs, p, R.Gives(ys, hs))

# a template that misses the name i: it is a name of the state
def miss.of(~limits: Cfg.Limits, +i: Nat, +g: Dr.Tpl, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), -first: Bool, -gs: List<&2, Cd.Frame>, -p: Cd.Step, -hs: List<&2, Cd.Frame>,
  h: Sigma<&2, &2, List<&2, Dr.Sym>, e0 => Sigma<&2, &2, Cd.Val, ys => R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)>>, j: Leads(~limits, Dr.Made.miss{i, g}, first, t, x, env, r, gs, p, hs)) -> R.Named(r, i):
  (+e0, q) = h
  (+ys, d) = q
  j(e0, ys, d)

# the template of the code c with the environment e on the frames fs
def tpl.leads(~limits: Cfg.Limits, +w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +xs: Cd.Val, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs),
  +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +a: {D.Frs.den(R.Cx.defs(x), r, fs, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}) ->
  Leads(~limits, Dr.Go.tpl(~limits, t, w, T.Way.abs(w), c, e, fs, sl), T.Way.is_first(w), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs):
  e0 => ys => d => T.go.ok(~limits, t, x, env, r, tb, w, c, e, xs, b, sl, fs, gs, hs, a, e0, ys, d)

# The way of a template
# ---------------------

# the template of m, if it has one, has the way w
def Made.way(m: Dr.Made, -w: Fl.Way) -> Data:
  match m:
    case Dr.Made.ok{h, _}:
      {R.Tpl.way(h) == w : Fl.Way}
    case _:
      Unit

def abs.way(b: Dr.Abs, -w: Fl.Way, -d: Dr.Body, -sl: Bool) -> Made.way(Dr.Abs.made(b, w, d, sl), w):
  match b:
    case Dr.Abs{_, _, _, None{}, True{}}:
      {==}
    case Dr.Abs{_, _, _, Some{_}, True{}}:
      Unit{}
    case Dr.Abs{_, _, _, None{}, False{}}:
      Unit{}
    case Dr.Abs{_, _, _, Some{_}, False{}}:
      Unit{}

def go.way(r: Dr.AbsFrs, -w: Fl.Way, -c: Cd.Code, -e: List<&2, Dr.Sym>, -n: Nat, -sl: Bool) -> Made.way(Dr.Go.made(r, w, c, e, n, sl), w):
  match r:
    case Dr.AbsFrs{fs, b}:
      abs.way(b, w, Dr.Body.go{c, e, fs, n}, sl)

def env.way(~limits: Cfg.Limits, r: Dr.AbsSyms, +t: Dr.Tab, -w: Fl.Way, -c: Cd.Code, +fs: List<&2, Dr.Fr>, -sl: Bool) -> Made.way(Dr.Go.made.env(~limits, r, t, w, c, fs, sl), w):
  match r:
    case Dr.AbsSyms{ss, b}:
      go.way(Dr.Abs.frs(~limits, t, fs, Dr.Mark.some{}, b), w, c, ss, Dr.Abs.count(b), sl)

# Dr.St.tpl of a state gives a template of the way that it is asked for
def tpl.way(~limits: Cfg.Limits, +t: Dr.Tab, +w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool) -> Made.way(Dr.Go.tpl(~limits, t, w, b, c, e, fs, sl), w):
  %Equal.sym(Dr.Made, Dr.Go.tpl(~limits, t, w, b, c, e, fs, sl), Dr.Go.made.env(~limits, Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e, b), t, w, c, fs, sl), Fu.go.is(~limits, t, w, b, c, e, fs, sl)) : Made.way(_, w)
  env.way(~limits, Dr.Abs.syms(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, False{}, e, b), t, w, c, fs, sl)

# By a frame
# ----------

# a jump to the block of g as a frame that ignores its value
def box.is(-g: Dr.Tpl, -as: List<&2, Fl.Atom>, -x: R.Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>, y: {R.Tpl.way(g) == Fl.Way.frame{} : Fl.Way},
  q: Sigma<&2, &2, Fl.Val, vs => R.P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, R.Enters(g, x, T.First.of(True{}, vs), gs))>) -> R.End.is(Dr.End.box{g, as}, x, env, gs):
  (vs, p) = q
  (e, k) = p
  (vs, (e, (y, k)))

# m: the template, for a frame, of the state with its first frames; fs2: the other ones
def box.made(~limits: Cfg.Limits, m: Dr.Made, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  +w: R.Went(Dr.Mode.goes(o), x, n), +xs: Cd.Val, +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, hs}} : Cd.Step}, +l: R.Kept(Dr.Mode.start(o), fs, x, r, n),
  +i: Nat, +gs: List<&2, Cd.Frame>, +a: St.Below(List.drop(&2, Dr.Fr, fs, i), x, r, gs), ff: R.True(Wa.First.fine(List.drop(&2, Dr.Fr, fs, i))), y: Made.way(m, Fl.Way.frame{}), j: Leads(~limits, m, True{}, t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs)) ->
  A.Maybe.right(Dr.St.box.made(~limits, m, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), x, env):
  match m:
    case Dr.Made.ok{+g, +as}:
      jump.ev(~limits, Dr.Mode.start(o), Cfg.limit(~Dr.Abs.fuel(limits)), c, e, fs, t, o, x, env, r, n, h, w, xs, hs, b, k, l, List.drop(&2, Dr.Fr, fs, i), gs, a, g, as, True{}, Dr.End.box{g, as}, e0 => ys => d => j(e0, ys, d), q => box.is(g, as, x, env, gs, y, q), Wa.need.fine(List.drop(&2, Dr.Fr, fs, i), Dr.End.box{g, as}, R.Cx.defs(x), r, R.Cx.frames(x), gs, a, ff))
    case Dr.Made.miss{+i0, +g}:
      Ac.task.act(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n, h, i0, miss.of(~limits, i0, g, t, x, env, r, True{}, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs, held.use(Dr.Mode.start(o), fs, x, r, n, l), j))
    case Dr.Made.no{}:
      Unit{}

def frame.first() -> {T.Way.is_first(Fl.Way.frame{}) == True{} : Bool}:
  {==}

def box.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +tb: R.TabOk(t, x, env, r),
  +w: R.Went(Dr.Mode.goes(o), x, n), +xs: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, hs}} : Cd.Step},
  +l: R.Kept(Dr.Mode.start(o), fs, x, r, n), +i: Nat, ff: R.True(Wa.First.fine(List.drop(&2, Dr.Fr, fs, i)))) ->
  A.Maybe.right(Dr.St.box.made(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), x, env):
  Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, List.drop(&2, Dr.Fr, fs, i), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
    {D.Frs.den(R.Cx.defs(x), r, List.take(&2, Dr.Fr, fs, i), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}),
    A.Maybe.right(Dr.St.box.made(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), x, env),
    Ta.frs.part(fs, i, R.Cx.defs(x), r, R.Cx.frames(x), hs, b),
    gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, List.drop(&2, Dr.Fr, fs, i), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
      {D.Frs.den(R.Cx.defs(x), r, List.take(&2, Dr.Fr, fs, i), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>},
      A.Maybe.right(Dr.St.box.made(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), x, env), q,
      a => a2 => box.made(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), c, e, fs, t, o, x, env, r, n, h, w, xs, hs, b, k, l, i, gs, a, ff,
        tpl.way(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)),
        (%frame.first() : Leads(~limits, Dr.Go.tpl(~limits, t, Fl.Way.frame{}, T.Way.abs(Fl.Way.frame{}), c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o)), _, t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs); tpl.leads(~limits, Fl.Way.frame{}, c, e, List.take(&2, Dr.Fr, fs, i), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d, gs, hs, a2)))))

# By a jump
# ---------

def goto.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n), +tb: R.TabOk(t, x, env, r),
  +w: R.Went(Dr.Mode.goes(o), x, n), +xs: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs), +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +k: {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, xs, hs}} : Cd.Step},
  +l: R.Kept(Dr.Mode.start(o), fs, x, r, n), +g: Dr.Tpl, +as: List<&2, Fl.Atom>,
  +m: {Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)) == Dr.Made.ok{g, as} : Dr.Made}) ->
  A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(~limits, Dr.Mode.start(o), t, Dr.Tpl.env(g, as)),
    u => Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.older(~limits, fs)), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.End.goto{g, as})), x, env):
  Ki.sig.use(List<&2, Cd.Frame>, gs => R.P2({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
    {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}),
    A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(~limits, Dr.Mode.start(o), t, Dr.Tpl.env(g, as)),
      u => Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.older(~limits, fs)), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.End.goto{g, as})), x, env),
    Ta.frs.part(fs, Dr.Frs.count(fs, True{}, Cfg.limit(~Dr.Frs.room(limits))), R.Cx.defs(x), r, R.Cx.frames(x), hs, b),
    gs => q => Ki.p2.use({D.Frs.den(R.Cx.defs(x), r, Dr.Frs.older(~limits, fs), R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
      {D.Frs.den(R.Cx.defs(x), r, Dr.Frs.top(~limits, fs), gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>},
      A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(~limits, Dr.Mode.start(o), t, Dr.Tpl.env(g, as)),
        u => Dr.St.end(Dr.Frs.pushes(~limits, Cfg.limit(~Dr.Abs.fuel(limits)), t, Dr.St.is_slow(Dr.St{Dr.Run.code{c, e}, fs, t, o}), Dr.Frs.older(~limits, fs)), Dr.Mode.goes(o), Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.End.goto{g, as})), x, env), q,
      a => a2 => jump.ev(~limits, Dr.Mode.start(o), Cfg.limit(~Dr.Abs.fuel(limits)), c, e, fs, t, o, x, env, r, n, h, w, xs, hs, b, k, l, Dr.Frs.older(~limits, fs), gs, a, g, as, T.Way.is_first(Fl.Way.run{}), Dr.End.goto{g, as},
        e0 => ys => j0 => (%m : T.Made.jumps(T.Made.kept(~limits, _, t, e0), T.Way.is_first(Fl.Way.run{}), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs)); (tpl.leads(~limits, Fl.Way.run{}, c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o), t, x, env, r, tb, xs, d, gs, hs, a2) : Leads(~limits, Dr.Go.tpl(~limits, t, Fl.Way.run{}, T.Way.abs(Fl.Way.run{}), c, e, Dr.Frs.top(~limits, fs), Dr.Mode.is_slow(o)), T.Way.is_first(Fl.Way.run{}), t, x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, hs))(e0, ys, j0)), q => q, Wa.need.fine(Dr.Frs.older(~limits, fs), Dr.End.goto{g, as}, R.Cx.defs(x), r, R.Cx.frames(x), gs, a, Wa.drop.fine(fs, True{}, Cfg.limit(~Dr.Frs.room(limits)))))))
