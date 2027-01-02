# Drive, codes: going on in another block
# =======================================
#
# The state goes on in the block of its template, which gets its values from a jump, or
# from a frame when they are too many. The block starts with values that K held at the
# start of the code at hand.

import Base
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# Jumps
# -----

# the end e on the frames gs, when the block goes on in the one of h
def Goes(-e: Dr.End, -h: Dr.Tpl, -as: List<&2, Fl.Atom>, -first: Bool, -x: R.Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>) -> Type:
  @q: Sigma<&2, &2, Fl.Val, vs => K1.P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, R.Enters(h, x, T.First.of(first, vs), gs))> -> R.End.is(e, x, env, gs)

# the same from what K held: ev, the environment that the code at hand started with
def jump.ev(ev: Maybe<&2, List<&2, Dr.Sym>>, +fu: Nat, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +w: R.Went(Dr.Mode.goes(o), x, n), +xs: Cd.Val, +hs: List<&2, Cd.Frame>, +b: St.Below(fs, x, r, hs), +k: {R.Cx.at(x, n) == Te.next.State(c, xs, hs) : Cd.Step}, m: R.Kept(ev, fs, x, r, n), +fs2: List<&2, Dr.Fr>, +gs: List<&2, Cd.Frame>,
  +a: St.Below(fs2, x, r, gs), +g: Dr.Tpl, +as: List<&2, Fl.Atom>, +first: Bool, +en: Dr.End,
  j: @+e0: List<&2, Dr.Sym> -> @+ys: Cd.Val -> @+d: R.is.defs2(x, r, e0, ys) -> T.Made.jumps(T.Made.kept(Dr.Made.ok{g, as}, t, e0), first, x, env, r, gs, Te.next.State(c, xs, hs), R.Gives(ys, hs)),
  z: Goes(en, g, as, first, x, env, gs)) ->
  A.Maybe.right(Dr.Act.if(Dr.St.keeps.of(ev, t, Dr.Tpl.env(g, as)), u => Dr.St.end(Dr.Frs.pushes(fu, t, Dr.St.is_slow(Te.st.code(c, e, fs, t, o)), fs2), Dr.Mode.goes(o), Te.st.code(c, e, fs, t, o), en)), x, env):
  match ev:
    case Some{+e0}:
      (+ys, q) = m
      (+hs2, q2) = q
      (+d, q3) = q2
      (b2, l) = q3
      +t3 = Te.next.State(c, xs, hs)
      +t2 = Dr.Atoms.within(Dr.Tpl.env(g, as), Dr.Env.atoms(t, e0))
      -t1 = Dr.St.end(Dr.Frs.pushes(fu, t, Dr.St.is_slow(Te.st.code(c, e, fs, t, o)), fs2), Dr.Mode.goes(o), Te.st.code(c, e, fs, t, o), en)
      %Equal.sym(Bool, Dr.St.keeps.of(ev, t, Dr.Tpl.env(g, as)), t2, {==}) :
        A.Maybe.right(Dr.Act.if(_, u => t1), x, env)
      By.bool(t2, ok => @j2: T.Made.jumps(T.Kept.if(ok, Dr.Made.ok{g, as}), first, x, env, r, gs, t3, R.Gives(ys, hs)) -> A.Maybe.right(Dr.Act.if(ok, u2 => t1), x, env), j2 => Ta.push.ok(fu, Dr.Run.code{c, e}, fs, t, o, Dr.Mode.goes(o), fs2, en, x, env, r, n, h, gs, a, q4 => z(Ta.enters.of(g, as, first, x, env, gs, t3, R.Gives(ys, hs), j2, n, Re.went.now(Dr.Mode.goes(o), x, n, w, q4), k, (%K1.some.one(List<&2, Cd.Frame>, R.den.frames(x, r, fs), hs2, hs, b2, b) : R.Held(x, n, 4n, R.Gives(ys, _)); l)))), j2 => Unit{})((%Fu.kept.is(g, as, t, e0) : T.Made.jumps(_, first, x, env, r, gs, t3, R.Gives(ys, hs)); j(e0, ys, d)))
    case None{}:
      Unit{}

# Templates
# ---------

# the environment that K held, if the state knows it; else the empty one will do
def held.use(ev: Maybe<&2, List<&2, Dr.Sym>>, -fs: List<&2, Dr.Fr>, -x: R.Cx, -r: D.Rho(), -n: Nat, m: R.Kept(ev, fs, x, r, n)) -> Sigma<&2, &2, List<&2, Dr.Sym>, e0 => Sigma<&2, &2, Cd.Val, ys => R.is.defs2(x, r, e0, ys)>>:
  match ev:
    case Some{+e0}:
      (+ys, q) = m
      (_, q2) = q
      (d, _) = q2
      (e0, (ys, d))
    case None{}:
      (Nil{}, (Cd.Val.nil{}, {==}))

# m, with the place of K that a jump to it gets to
def Leads(-m: Dr.Made, -first: Bool, -t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -gs: List<&2, Cd.Frame>, -p: Cd.Step, -hs: List<&2, Cd.Frame>) -> Type:
  @+e0: List<&2, Dr.Sym> -> @+ys: Cd.Val -> @+d: R.is.defs2(x, r, e0, ys) -> T.Made.jumps(T.Made.kept(m, t, e0), first, x, env, r, gs, p, R.Gives(ys, hs))

# a template that misses the name i: it is a name of the state
def miss.of(+i: Nat, +g: Dr.Tpl, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), -first: Bool, -gs: List<&2, Cd.Frame>, -p: Cd.Step, -hs: List<&2, Cd.Frame>,
  h: Sigma<&2, &2, List<&2, Dr.Sym>, e0 => Sigma<&2, &2, Cd.Val, ys => R.is.defs2(x, r, e0, ys)>>, j: Leads(Dr.Made.miss{i, g}, first, t, x, env, r, gs, p, hs)) -> R.Named(r, i):
  (+e0, q) = h
  (+ys, d) = q
  j(e0, ys, d)

# the template of the code c with the environment e on the frames fs
def tpl.leads(+w: Fl.Way, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +xs: Cd.Val, +b: R.Is(R.den.defs(x, r, e), xs),
  +gs: List<&2, Cd.Frame>, +hs: List<&2, Cd.Frame>, +a: {D.Frs.den(R.Cx.defs(x), r, fs, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}) ->
  Leads(Dr.Go.tpl(t, w, T.Way.abs(w), c, e, fs, sl), T.Way.is_first(w), t, x, env, r, gs, Te.next.State(c, xs, hs), hs):
  e0 => ys => d => T.go.ok(t, x, env, r, tb, w, c, e, xs, b, sl, fs, gs, hs, a, e0, ys, d)

# The way of a template
# ---------------------

# the template of m, if it has one, has the way w
def Made.way(m: Dr.Made, -w: Fl.Way) -> Data:
  match m:
    case Dr.Made.ok{h, _}:
      {R.Tpl.way(h) == w : Fl.Way}
    case _:
      Unit

# Dr.St.tpl of a state gives a template of the way that it is asked for
def tpl.way(+t: Dr.Tab, +w: Fl.Way, +b: Dr.Abs, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +sl: Bool) -> Made.way(Dr.Go.tpl(t, w, b, c, e, fs, sl), w):
  +t1 = Dr.Abs.syms(Dr.Abs.fuel(), t, False{}, e, b)
  %Equal.sym(Dr.Made, Dr.Go.tpl(t, w, b, c, e, fs, sl), Dr.Go.made.env(t1, t, w, c, fs, sl), Fu.go.is(t, w, b, c, e, fs, sl)) : Made.way(_, w)
  {\{Dr.AbsSyms: ss => b2 => {\{Dr.AbsFrs: fs2 => \{Dr.Abs: _ => _ => _ => \{None: \{True: {==}; \{False: Unit{}; \{}}}; \{Some: _ => \{True: Unit{}; \{False: Unit{}; \{}}}; \{}}}; \{}}; \{}} : @r2: Dr.AbsFrs -> Made.way(Dr.Go.made(r2, w, c, ss, Dr.Abs.count(b2), sl), w)}(Dr.Abs.frs(t, fs, Dr.Mark.some{}, b2)); \{}} : @r3: Dr.AbsSyms -> Made.way(Dr.Go.made.env(r3, t, w, c, fs, sl), w)}(t1)
