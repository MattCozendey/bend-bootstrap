# Drive: tables of names, templates, and starts of blocks
# =======================================================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R

# Symbols
# -------

# the code has bound more values
def Longer(-env: Fl.Val, -env2: Fl.Val) -> Data:
  Sigma<&2, &2, Fl.Val, vs => {env2 == Fl.Val.append(env, vs) : Fl.Val}>

law sym.grow:
  for +kd: List<&2, Cd.Def>
  for +r: D.Rho()
  for +p: D.Rho()
  for g: R.Grown(r, p)
  for +s: Dr.Sym
  for +v: Cd.Val
  for h: R.Is(D.Sym.den(kd, r, s), v)
  R.Is(D.Sym.den(kd, p, s), v)

law syms.grow:
  for +kd: List<&2, Cd.Def>
  for +r: D.Rho()
  for +p: D.Rho()
  for +g: R.Grown(r, p)
  for +ss: List<&2, Dr.Sym>
  for +xs: Cd.Val
  for h: R.Is(D.Syms.den(kd, r, ss), xs)
  R.Is(D.Syms.den(kd, p, ss), xs)

law frs.grow:
  for +kd: List<&2, Cd.Def>
  for +r: D.Rho()
  for +p: D.Rho()
  for +g: R.Grown(r, p)
  for +fs: List<&2, Dr.Fr>
  for +kf: List<&2, Cd.Frame>
  for +gs: List<&2, Cd.Frame>
  for h: {D.Frs.den(kd, r, fs, kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}
  {D.Frs.den(kd, p, fs, kf) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}

# an entry stays right when there are more names and more values
law ent.grow:
  for +e: Dr.Ent
  for +x: R.Cx
  for +i: Nat
  for +env: Fl.Val
  for +env2: Fl.Val
  for l: Longer(env, env2)
  for +r: D.Rho()
  for +p: D.Rho()
  for g: R.Grown(r, p)
  for +v: Cd.Val
  for h: R.EntOk(e, x, i, env, r, v)
  R.EntOk(e, x, i, env2, p, v)

# Tables
# ------

law tab.at:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +i: Nat
  for +v: Cd.Val
  for e: R.Is(D.Rho.at(r, i), v)
  R.EntOk(Dr.Tab.at(t, i), x, i, env, r, v)

# what the optimizer sees of a symbol
def Look.is(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match l:
    case Dr.Look.imm{u}:
      R.Is(D.Imm.den(R.Cx.defs(x), u), v)
    case Dr.Look.nam{i, e}:
      R.P3({s == Dr.Sym.nam{i} : Dr.Sym}, R.Is(D.Rho.at(r, i), v), R.EntOk(e, x, i, env, r, v))
    case Dr.Look.con{a, b}:
      Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z =>
        R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(D.Sym.den(R.Cx.defs(x), r, a), y), R.Is(D.Sym.den(R.Cx.defs(x), r, b), z))>>

law look.ok:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +s: Dr.Sym
  for +v: Cd.Val
  for e: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v)
  Look.is(Dr.Tab.look(t, s), s, x, env, r, v)

# a new name for the value v
law tab.add:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +e: Dr.Ent
  for +v: Cd.Val
  for k: R.EntOk(e, x, D.Rho.length(r), env, D.Rho.snoc(r, Some{v}), v)
  R.TabOk(Dr.Tab.add(t, e), x, env, D.Rho.snoc(r, Some{v}))

# another entry for the name i
law tab.set:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +i: Nat
  for +e: Dr.Ent
  for +v: Cd.Val
  for g: R.Is(D.Rho.at(r, i), v)
  for k: R.EntOk(e, x, i, env, r, v)
  R.TabOk(Dr.Tab.set(t, i, e), x, env, r)

# the code binds one value more
law tab.bind:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +u: Fl.Val
  R.TabOk(Dr.Tab.bind(t), x, Fl.Val.snoc(env, u), r)

# States
# ------

# another table for the same place of the run
law st.names:
  for +s: Dr.St
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(s, x, env, r, n)
  for +t: Dr.Tab
  for +env2: Fl.Val
  for +p: D.Rho()
  for g: R.Grown(r, p)
  for k: R.TabOk(t, x, env2, p)
  R.StOk(Dr.St.names(s, t), x, env2, p, n)

law st.task:
  for +s: Dr.St
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for +n: Nat
  for h: R.StOk(s, x, env, r, n)
  for +i: Nat
  for k: R.Named(r, i)
  R.StOk(Dr.St.task(s, i), x, env, r, n)

# Atoms
# -----

# the values xs of the symbols ss are at the atoms, and no one is a list; or a name must
# be built first
def Got.is(g: Dr.Got, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -xs: Cd.Val) -> Data:
  match g:
    case Dr.Got.ok{as}:
      R.P2(Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(R.Cx.env(x), env, as, vs, xs)>, R.True(Ks.Val.are_terms(xs)))
    case Dr.Got.miss{i}:
      R.Named(r, i)
    case Dr.Got.no{}:
      Unit

law atoms.ok:
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +ss: List<&2, Dr.Sym>
  for +xs: Cd.Val
  for e: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs)
  Got.is(Dr.Tab.atoms(t, ss), x, env, r, xs)

# Templates
# ---------

# the template h with the values as is the function or the thunk v
def Closes(-h: Dr.Tpl, -as: List<&2, Fl.Atom>, -x: R.Cx, -env: Fl.Val, -v: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, us => Sigma<&2, &2, Cd.Val, ys =>
    R.P2(R.Atoms.are(R.Cx.env(x), env, as, us, ys), R.Is(R.Clo.den(h, R.Cx.defs(x), us, ys), v))>>

# m makes the function or the thunk v, or a name must be built first
def Made.closes(m: Dr.Made, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Dr.Made.ok{h, as}:
      Closes(h, as, x, env, v)
    case Dr.Made.miss{i, _}:
      R.Named(r, i)
    case Dr.Made.no{}:
      Unit

law fun.tpl:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +d: Bool
  for +f: Cd.Code
  for +vs: List<&2, Dr.Sym>
  for +xs: Cd.Val
  for e: R.Is(D.Syms.den(R.Cx.defs(x), r, vs), xs)
  Made.closes(Dr.Fun.tpl(~limits, t, d, f, vs), x, env, r, Cd.Val.fun{d, f, xs})

law pap.tpl:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +k: List<&2, Word(8n)>
  for +d: Bool
  for +p: Dr.Sym
  for +xs: Cd.Val
  for e: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)
  Made.closes(Dr.Pap.tpl(~limits, t, k, d, p), x, env, r, Cd.Val.pap{k, d, xs})

law exp.tpl:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +f: Cd.Code
  for +vs: List<&2, Dr.Sym>
  for +xs: Cd.Val
  for e: R.Is(D.Syms.den(R.Cx.defs(x), r, vs), xs)
  Made.closes(Dr.Exp.tpl(~limits, t, f, vs), x, env, r, Cd.Val.exp{f, xs})

# the pushes make the frames hs on the frames gs, and no list goes from one of them to the next one
def Pushes.make(ps: Dr.Pushes, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +gs: List<&2, Cd.Frame>, -hs: List<&2, Cd.Frame>) -> Data:
  match ps:
    case Dr.Pushes.ok{+ps0}:
      R.P2({R.Pushes.den(ps0, R.Cx.env(x), env, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}, R.True(R.Tails(ps0, R.Cx.env(x), env, gs)))
    case Dr.Pushes.miss{i}:
      R.Named(r, i)
    case Dr.Pushes.no{}:
      Unit

law pushes.ok:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +n: Nat
  for +sl: Bool
  for +fs: List<&2, Dr.Fr>
  for +gs: List<&2, Cd.Frame>
  for +hs: List<&2, Cd.Frame>
  for e: {D.Frs.den(R.Cx.defs(x), r, fs, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}
  Pushes.make(Dr.Frs.pushes(~limits, n, t, sl, fs), x, env, r, gs, hs)

# Jumps
# -----

# w words are enough for a block of the template t with the values env: for what it
# needs, and for what it gets, but for one word of the value that a frame's block ignores
def Fits(-t: Dr.Tpl, -E: D.Env, -env: Fl.Val, -kf: List<&2, Cd.Frame>, -w: Nat) -> Data:
  R.P2(R.True(Nat.is_le(D.Tpl.words(t, E, env, kf), w)),
    Sigma<&2, &2, Cd.Val, ys => R.P2(R.Is(D.Val.den(E, env), ys), R.True(Nat.is_le(R.Gives(ys, kf), 1n+w)))>)

def First.of(first: Bool, vs: Fl.Val) -> Fl.Val:
  match first:
    case True{}:
      Fl.Val.con{Fl.Val.rfl{}, vs}
    case False{}:
      vs

def Kept.if(ok: Bool, m: Dr.Made) -> Dr.Made:
  match ok:
    case True{}:
      m
    case False{}:
      Dr.Made.no{}

# a jump to the block of the template h with the values as gets to the place p of K,
# on the frames gs; w words are enough for it. first: the block gets a value before
# them
def Jumps(-h: Dr.Tpl, -as: List<&2, Fl.Atom>, -first: Bool, -x: R.Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>, -p: Cd.Step, -w: Nat) -> Data:
  Sigma<&2, &2, Fl.Val, us =>
    R.P3({Fl.Atom.vals(env, as) == Some{us} : Maybe<&2, Fl.Val>}, {D.Tpl.pos(h, R.Cx.env(x), First.of(first, us), gs) == Some{p} : Maybe<&2, Cd.Step>},
      Fits(h, R.Cx.env(x), First.of(first, us), gs, w))>

def Made.jumps(m: Dr.Made, -first: Bool, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -gs: List<&2, Cd.Frame>, -p: Cd.Step, -w: Nat) -> Data:
  match m:
    case Dr.Made.ok{h, as}:
      Jumps(h, as, first, x, env, gs, p, w)
    case Dr.Made.miss{i, _}:
      R.Named(r, i)
    case Dr.Made.no{}:
      Unit

# m, when its block also gets the value at a before the values that it captures
def Made.first(m: Dr.Made, a: Fl.Atom) -> Dr.Made:
  match m:
    case Dr.Made.ok{h, as}:
      Dr.Made.ok{h, Con{a, as}}
    case m0:
      m0

# a jump that gives the value v at a to the frames f, fs
law join.ok:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +sl: Bool
  for +f: Dr.Fr
  for +fs: List<&2, Dr.Fr>
  for +gs: List<&2, Cd.Frame>
  for +hs: List<&2, Cd.Frame>
  for e: {D.Frs.den(R.Cx.defs(x), r, Con{f, fs}, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}
  for +a: Fl.Atom
  for +v: Cd.Val
  for k: R.Atom.is(R.Cx.env(x), env, a, v)
  for w: R.True(Ks.Val.is_term(v))
  Made.jumps(Made.first(Dr.Frs.tpl(~limits, t, Fl.Way.run{}, Con{f, fs}, sl), a), False{}, x, env, r, gs, Cd.Step.ret(v, hs), R.Hands(v, hs))

# what a block of the way w gets before the values that it captures
def Way.is_first(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.frame{}:
      True{}
    case _:
      False{}

def Way.abs(w: Fl.Way) -> Dr.Abs:
  match w:
    case Fl.Way.frame{}:
      Dr.Abs.hole()
    case _:
      Dr.Abs.start()

# the same as m, when the values of its environment are among those of e0
def Made.kept(~limits: Cfg.Limits, m: Dr.Made, t: Dr.Tab, e0: List<&2, Dr.Sym>) -> Dr.Made:
  match m:
    case Dr.Made.ok{+h, +as}:
      Kept.if(Dr.Atoms.within(Dr.Tpl.env(h, as), Dr.Env.atoms(~limits, t, e0)), Dr.Made.ok{h, as})
    case m0:
      m0

# a jump to the code c with the environment e, for the frames fs. e0: the
# environment that K held, with the values that the jump needs (Dr.St.keeps)
law go.ok:
  for ~limits: Cfg.Limits
  for +t: Dr.Tab
  for +x: R.Cx
  for +env: Fl.Val
  for +r: D.Rho()
  for h: R.TabOk(t, x, env, r)
  for +w: Fl.Way
  for +c: Cd.Code
  for +e: List<&2, Dr.Sym>
  for +xs: Cd.Val
  for he: R.Is(D.Syms.den(R.Cx.defs(x), r, e), xs)
  for +sl: Bool
  for +fs: List<&2, Dr.Fr>
  for +gs: List<&2, Cd.Frame>
  for +hs: List<&2, Cd.Frame>
  for hf: {D.Frs.den(R.Cx.defs(x), r, fs, gs) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}
  for +e0: List<&2, Dr.Sym>
  for +ys: Cd.Val
  for h0: R.Is(D.Syms.den(R.Cx.defs(x), r, e0), ys)
  Made.jumps(Made.kept(~limits, Dr.Go.tpl(~limits, t, w, Way.abs(w), c, e, fs, sl), t, e0), Way.is_first(w), x, env, r, gs, Cd.Step.next{Cd.State{c, xs, hs}}, R.Gives(ys, hs))

# Starts
# ------

# where a call of the function u goes, whose block f has the template t
law app.starts:
  for +E: D.Env
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +u: Cd.Val
  for h: R.Is(D.Val.den(E, Fl.Val.fun{f, vs}), u)
  for +a: Fl.Val
  for +v: Cd.Val
  for k: R.Is(D.Val.den(E, a), v)
  for w: R.True(Ks.Val.is_term(v))
  for +kf: List<&2, Cd.Frame>
  exs t: Dr.Tpl
  exs d: Bool
  R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way},
    R.P4({Fl.Val.length(Fl.Val.con{a, vs}) == Dr.Tpl.count(t) : Nat},
      {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, Fl.Val.con{a, vs}, kf) == Some{Cd.Step.app(D.Env.defs(E), d, u, v, kf)} : Maybe<&2, Cd.Step>},
      {Cd.Step.app(D.Env.defs(E), Bool.not(d), u, v, kf) == Cd.Step.stuck{} : Cd.Step},
      Fits(t, E, Fl.Val.con{a, vs}, kf, 4n+Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))))

# where the thunk u goes
law eval.starts:
  for +E: D.Env
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +u: Cd.Val
  for h: R.Is(D.Val.den(E, Fl.Val.exp{f, vs}), u)
  for +kf: List<&2, Cd.Frame>
  exs t: Dr.Tpl
  R.P5({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.exp{} : Fl.Way},
    {Fl.Val.length(vs) == Dr.Tpl.count(t) : Nat}, {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, vs, kf) == Some{Cd.Step.eval(u, kf)} : Maybe<&2, Cd.Step>}, Fits(t, E, vs, kf, R.Hands(u, kf)))

# where the first frame of Flow goes, which gets the value a
law ret.starts:
  for +E: D.Env
  for +f: Nt.Fn
  for +vs: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for +hs: List<&2, Cd.Frame>
  for h: {D.Stack.den(E, Con{Fl.Frame{f, vs}, fs}) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}
  for +a: Fl.Val
  for +v: Cd.Val
  for k: R.Is(D.Val.den(E, a), v)
  for w: R.True(D.Val.fits(D.Fit.sort(D.Fit.waits(D.Fn.gets(E, f))), v))
  exs t: Dr.Tpl
  exs kf: List<&2, Cd.Frame>
  R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.frame{} : Fl.Way},
    R.P4({Fl.Val.length(Fl.Val.con{a, vs}) == Dr.Tpl.count(t) : Nat}, {D.Stack.den(E, fs) == Some{kf} : Maybe<&2, List<&2, Cd.Frame>>},
      {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, Fl.Val.con{a, vs}, kf) == Some{Cd.Step.ret(v, hs)} : Maybe<&2, Cd.Step>}, Fits(t, E, Fl.Val.con{a, vs}, kf, R.Hands(v, hs))))

# whether the block of the template t has a plain version (Dr.Tpl.start)
def Tpl.has_plain(~limits: Cfg.Limits, t: Dr.Tpl) -> Bool:
  match t:
    case Dr.Tpl{_, _, t2, sl}:
      Dr.Plain.fits(~limits, sl, Dr.Tab.vals(t2))

# the state that a block starts with is right
law start.ok:
  for ~limits: Cfg.Limits
  for +t: Dr.Tpl
  for +x: R.Cx
  for p: {R.Cx.plain(x) == Tpl.has_plain(~limits, t) : Bool}
  for +env: Fl.Val
  for +fs: List<&2, Fl.Frame>
  for h: R.Starts(t, x, env, fs)
  for +cx: Dr.Ctx
  for hc: R.Ctx.fits(~limits, cx, R.Cx.env(x))
  for +s: Dr.St
  for e: {Dr.Tpl.start(~limits, t, cx) == Some{s} : Maybe<&2, Dr.St>}
  R.Right(s, x, env)
