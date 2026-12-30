# Drive: the first block of a def that is arithmetic
# ==================================================
#
# It tests whether its values are numbers of the kinds that the arithmetic asks for. When
# they are, it computes the value that K gives; else it goes to the block of the def's own
# code, which starts at the same place of K.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as V
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./val_num.bend as Vn
import ./call_defs.bend as Df
import ./call_num.bend as Nu
import ./call_take.bend as Ta
import ./call_held.bend as Ch
import ./call_goes.bend as Cg
import ./call_arith.bend as Ar
import ./step_place.bend as Pl
import ./made_size.bend as Ms
import ./made_vals.bend as Mv
import ./made_does.bend as Md
# the laws of other packages that the proofs use are filled in these files
import ./val_den.bend as Vd

# the block of the calls of the def d, of which i is known
def entry(+i: Fc.Info, +d: Cd.Def) -> Dr.Tpl:
  Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))

# Guards
# ------

def pick(b: Bool, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  match b:
    case True{}:
      h
    case False{}:
      m

def pick.step(b: Bool, -h: Fl.Code, -m: Fl.Code, -e: Fl.Val, -fs: List<&2, Fl.Frame>) -> {Fl.Step.pick(b, h, m, e, fs) == Fl.Step.next{Fl.State{pick(b, h, m), e, fs}} : Fl.Step}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def num.next(+p: Fs.Prog, +t: Nt.Num, +i: Nat, +h: Fl.Code, +m: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +e: {Fl.Atom.val(env, Fl.Atom.loc{i}) == Some{v} : Maybe<&2, Fl.Val>}, ft: R.True(Fl.Val.is_term(v))) ->
  {Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}) == Fl.Step.next{Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}} : Fl.Step}:
  %Equal.sym(Bool, Fl.Atom.is_term(env, Fl.Atom.loc{i}), True{}, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : R.True(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); ft)) :
    {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}) == Fl.Step.next{Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}} : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : {Fl.Step.with(_, w => Fl.Step.pick(Fl.Val.is_num(t, w), h, m, env, fs)) == Fl.Step.next{Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}} : Fl.Step}
  pick.step(Fl.Val.is_num(t, v), h, m, env, fs)

# the value v at the level i is a number of the kind t, or not
def num.runs(+t: Nt.Num, +i: Nat, +h: Fl.Code, +m: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +e: {Fl.Atom.val(env, Fl.Atom.loc{i}) == Some{v} : Maybe<&2, Fl.Val>}, ft: R.True(Fl.Val.is_term(v)),
  r: N.Runs(p, x, n, q, Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}):
  Rk.step(p, x, n, q, Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}, Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}, num.next(p, t, i, h, m, env, fs, v, e, ft), Rk.ever.zero(x), r)

def num.of(+t: Nt.Num, +v: Fl.Val, +y: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +dv: R.Is(D.Val.den(E, v), y), h: Sigma<&2, &2, Nt.Number, z => R.P2({v == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, t))>,
  f: @+z: Nt.Number -> @+o: Vn.Of(z, t) -> G(Fl.Number.val(z), D.K.num(z))) -> G(v, y):
  (+z, q) = h
  (+e, o) = q
  %Equal.sym(Fl.Val, v, Fl.Number.val(z), e) : G(_, y)
  %Ki.some.inj(Cd.Val, D.K.num(z), y, Equal.trans(Maybe<&2, Cd.Val>, Some{D.K.num(z)}, D.Val.den(E, Fl.Number.val(z)), Some{y}, Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, Fl.Number.val(z)), Some{D.K.num(z)}, V.val.number(E, z)),
    (%e : {D.Val.den(E, _) == Some{y} : Maybe<&2, Cd.Val>}; dv))) : G(Fl.Number.val(z), _)
  f(z, o)

# v is the number z, and so is what it stands for
def num.use(+t: Nt.Num, +v: Fl.Val, +y: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +dv: R.Is(D.Val.den(E, v), y), h: R.True(Fl.Val.is_num(t, v)), f: @+z: Nt.Number -> @+o: Vn.Of(z, t) -> G(Fl.Number.val(z), D.K.num(z))) -> G(v, y):
  num.of(t, v, y, E, G, dv, Vn.is_num.val(t, v, h), f)

# The def's own code
# ------------------

def later.if(a: Bool, b: Bool, c: Bool, h: R.True(b), g: R.True(c)) -> R.True(Bool.or(a, Bool.and(b, c))):
  match a:
    case False{}:
      %Equal.sym(Bool, b, True{}, h) :
        {Bool.and(_, c) == True{} : Bool}
      g
    case True{}:
      {==}

# at the same place of K, a block of a smaller rank comes later
def later.same(+n: Nat, +q: Nat, +r: Nat, h: R.True(Nat.is_lt(r, q))) -> R.True(N.Later(n, n, q, r)):
  later.if(Nat.is_lt(n, n), Nat.is_eq(n, n), Nat.is_lt(r, q), Vn.nat.same(n), h)

# the first block of the calls of k, and the one of its own code
def f0(k: List<&2, Word(8n)>) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 0n}

def f1(k: List<&2, Word(8n)>) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 1n}

# the block goes on with the def's own code, which gets the same values
def own.runs(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry(ds, c)), be: N.Below(R.Cx.env(x), False{}, fs, kf),
  pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf), +as: List<&2, Fl.Atom>, a: {Fl.Atom.vals(env, as) == Some{env} : Maybe<&2, Fl.Val>}) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry(ds, c)), Fl.State{Fl.Code.jump{f1(k), as}, env, fs}):
  (spec, q) = own
  (gets, q1) = q
  (_, gives) = q1
  Rk.end(p, x, n, N.Rank.of(f0(k), Dr.Def.entry(ds, c)), Fl.State{Fl.Code.jump{f1(k), as}, env, fs}, (env, (a, (Dr.Def.entry(ds, c), (n, (kf, ({==}, (later.same(n, N.Rank.of(f0(k), Dr.Def.entry(ds, c)), N.Rank.of(f1(k), Dr.Def.entry(ds, c)), {==}),
    (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f1(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); be),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), f1(k)), D.Fit.terms{}, gets) : N.Place(_, Dr.Def.entry(ds, c), x, n, env, kf); pl), Unit{})))))))))))

# What the block starts with
# --------------------------

# its values env, which are ys in K
def Open(-ds: List<&2, Bool>, -c: Cd.Code, -x: R.Cx, -n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P5(R.Is(D.Val.den(R.Cx.env(x), env), ys), R.True(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tpl.count(Dr.Def.entry(ds, c)) : Nat}, {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>},
    R.P2(N.Below(R.Cx.env(x), False{}, fs, kf), N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf)))>

def open.fits(-ds: List<&2, Bool>, -c: Cd.Code, -x: R.Cx, -n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, +ys: Cd.Val, dy: R.Is(D.Val.den(R.Cx.env(x), env), ys), at: {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>},
  be: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf),
  h: R.P2(R.True(D.Vals.fit(D.Fit.start(D.Fit.terms{}, R.Tpl.way(Dr.Def.entry(ds, c))), ys)), {Fl.Val.length(env) == Dr.Tpl.count(Dr.Def.entry(ds, c)) : Nat})) -> Open(ds, c, x, n, env, fs, kf):
  (ta, l) = h
  (ys, (dy, (ta, (l, (at, (be, pl))))))

def open.of(+ds: List<&2, Bool>, +c: Cd.Code, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, be: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf), h: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf)) ->
  Open(ds, c, x, n, env, fs, kf):
  (+at, h1) = h
  (_, h2) = h1
  (+ys, h3) = h2
  (+dy, _) = h3
  open.fits(ds, c, x, n, env, fs, kf, ys, dy, at, be, pl, Pl.fits(Dr.Def.entry(ds, c), D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), dy, at))

def open.with(+ds: List<&2, Bool>, +c: Cd.Code, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, be: N.Below(R.Cx.env(x), False{}, fs, kf), +pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf)) -> Open(ds, c, x, n, env, fs, kf):
  open.of(ds, c, x, n, env, fs, kf, be, pl, pl)

def open(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(ds, c)), b: N.Begins(f0(k), Dr.Def.entry(ds, c), x, n, env, fs, kf)) -> Open(ds, c, x, n, env, fs, kf):
  (_, m1) = mine
  (gets, m2) = m1
  (_, gives) = m2
  (_, b1) = b
  (bl, b2) = b1
  (pl, _) = b2
  open.with(ds, c, x, n, env, fs, kf, (%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), (%gets : N.Place(_, Dr.Def.entry(ds, c), x, n, env, kf); pl))

# K's call
# --------

def is_nil(ds: List<&2, Bool>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# K's call of a def with an argument starts its code
def def.call(~limits: Cfg.Limits, d: Cd.Def, +E: D.Env, +k: List<&2, Word(8n)>, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>}, -e: Bool, -r: List<&2, Bool>, na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)) == Con{e, r} : List<&2, Bool>}) ->
  {Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(xs), kf}} : Cd.Step}:
  match d:
    case Cd.Def.fun{+j, +e2, +c}:
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{Cd.Def.fun{j, e2, c}}, hd) : {Cd.Step.call(_, xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}
      {==}
    case Cd.Def.run{+j, +c}:
      K.ft({Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}, Equal.cong(List<&2, Bool>, Bool, z => is_nil(z), Nil{}, Con{e, r},
        Equal.trans(List<&2, Bool>, Nil{}, Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)), Con{e, r}, Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)), Nil{}, Df.run.flags(D.Env.book(E), k, j, c, hd)), na)))

# the block starts where K's call does
def call.at(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, -n: Nat, +env: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, pos: {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, dy: R.Is(D.Val.den(R.Cx.env(x), env), ys),
  s: Ta.Same(ds, ys), t: R.True(Ks.Val.are_terms(ys)), g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}} : Cd.Step}) -> {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) : Cd.Step}:
  Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf),
    Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}},
      Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{R.Cx.at(x, n)}, pos), Cg.pos.ok(ds, c, R.Cx.env(x), env, ys, kf, dy, s, t))),
    Equal.sym(Cd.Step, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, g))

def ends.of(-x: R.Cx, -n: Nat, +v: Cd.Val, +kf: List<&2, Cd.Frame>, h: Ch.Gave(x, n, v, kf)) -> Md.Ends(x, n, v, kf):
  (+m, h1) = h
  (l, h2) = h1
  (e, g) = h2
  (m, (l, (e, Rk.held.more(x, m, 0n, 4n, R.Hands(v, kf), {==}, g))))

# the values are the numbers xs: the code gives what K's call of k gives
def yes.runs(+z: Fc.Does, +ts: List<&2, Nt.Num>, +xs: List<&2, Nt.Number>, +n0: Nat, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number,
  ok: Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{ts, z}, xs), ev: {Nu.Does.args(z, xs) == Nu.Does.val(z, a, b) : Maybe<&2, Cd.Val>}, +at: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(xs), kf) : Cd.Step}, see: Md.Sees(env, n0, a, b),
  old: @+w: Fl.Val -> Md.Sees(Fl.Val.snoc(env, w), n0, a, b), new: @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(env, w), Fl.Atom.loc{n0}) == Some{w} : Maybe<&2, Fl.Val>},
  new2: @+w: Fl.Val -> @+u: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, w), u), Fl.Atom.loc{1n+n0}) == Some{u} : Maybe<&2, Fl.Val>},
  new3: @+z: Fl.Val -> @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(env, z), w), Fl.Atom.loc{n0}) == Some{z} : Maybe<&2, Fl.Val>},
  new4: @+z: Fl.Val -> @+w: Fl.Val -> @+t: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(env, z), w), t), Fl.Atom.loc{2n+n0}) == Some{t} : Maybe<&2, Fl.Val>}, be: N.Below(R.Cx.env(x), False{}, fs, kf)) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(z, n0), env, fs}):
  (+v, ok1) = ok
  (hv, g) = ok1
  Md.does.runs(z, n0, p, x, n, q, env, fs, kf, a, b, v, Equal.trans(Maybe<&2, Cd.Val>, Nu.Does.val(z, a, b), Nu.Does.args(z, xs), Some{v}, Equal.sym(Maybe<&2, Cd.Val>, Nu.Does.args(z, xs), Nu.Does.val(z, a, b), ev), hv), see, old, new, new2, new3, new4, be,
    ends.of(x, n, v, kf, Ch.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(xs), kf), v, kf, at, g)))

# One argument
# ------------

def one.if(b: Bool, +t: Nt.Num, +z: Fc.Does, +v: Fl.Val, +y: Cd.Val, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, q: {Fl.Val.is_num(t, v) == b : Bool}, +dv: R.Is(D.Val.den(R.Cx.env(x), v), y), +pos: {D.Tpl.pos(Dr.Def.entry([False{}], c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, +g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}], Cd.Val.con{y, Cd.Val.nil{}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}], Cd.Val.con{y, Cd.Val.nil{}})), kf}} : Cd.Step},
  own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry([False{}], c)), +be: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}], c), x, n, Fl.Val.con{v, Fl.Val.nil{}}, kf), ok: @+xs: List<&2, Nt.Number> -> @hx: {Nu.Kinds([t], xs) == True{} : Bool} -> Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{[t], z}, xs)) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.State{pick(b, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}]}), Fl.Val.con{v, Fl.Val.nil{}}, fs}):
  match b:
    case True{}:
      num.use(t, v, y, R.Cx.env(x), v1 => y1 => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}], c), R.Cx.env(x), Fl.Val.con{v1, Fl.Val.nil{}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}], Cd.Val.con{y1, Cd.Val.nil{}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}], Cd.Val.con{y1, Cd.Val.nil{}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.State{Dr.Does.code(z, 1n), Fl.Val.con{v1, Fl.Val.nil{}}, fs}), dv, q,
        a => o => pos => g => yes.runs(z, [t], [a], 1n, k, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.Val.con{Fl.Number.val(a), Fl.Val.nil{}}, fs, kf, a, a, ok([a], K.and.i(Nt.Num.is_eq(Nt.Num.of(a), t), True{}, o, {==})), {==},
          call.at([False{}], c, k, x, n, Fl.Val.con{Fl.Number.val(a), Fl.Val.nil{}}, Cd.Val.con{D.K.num(a), Cd.Val.nil{}}, kf, pos, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(a), Cd.Val.nil{}, V.val.number(R.Cx.env(x), a), {==}), Unit{}, K.and.i(Ks.Val.is_term(D.K.num(a)), True{}, Md.num.term(R.Cx.env(x), a), {==}), g), ({==}, {==}), w => ({==}, {==}), w => {==}, w => u => {==}, w => u => {==}, w => u => t => {==}, be))(pos, g)
    case False{}:
      own.runs([False{}], c, k, p, x, n, Fl.Val.con{v, Fl.Val.nil{}}, fs, kf, own, be, pl, [Fl.Atom.loc{0n}], {==})

def one.right(+t: Nt.Num, +z: Fc.Does, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +env: Fl.Val, o: Open([False{}], c, x, n, env, fs, kf), g: @+xs: Cd.Val -> {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step},
  own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry([False{}], c)), ok: @+xs: List<&2, Nt.Number> -> @hx: {Nu.Kinds([t], xs) == True{} : Bool} -> Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{[t], z}, xs)) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], c)))), env, fs}):
  (+ys, o1) = o
  (dy, o2) = o1
  (ta, o3) = o2
  (l, o4) = o3
  (pos, o5) = o4
  (be, pl) = o5
  Mv.more.use(env, ys, R.Cx.env(x), 0n, e => w => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}], c), R.Cx.env(x), e, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}], c), x, n, e, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], c)))), e, fs}), dy, ta, l,
    v => rest => y => zs => dv => dr => ty => tr => lr => Mv.none.use(rest, zs, R.Cx.env(x), r => w => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}], c), R.Cx.env(x), Fl.Val.con{v, r}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}], c), x, n, Fl.Val.con{v, r}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], c)))), Fl.Val.con{v, r}, fs}), dr, tr, lr,
      pos => pl => num.runs(t, 0n, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], c)), Fl.Val.con{v, Fl.Val.nil{}}, fs, v, {==}, Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(R.Cx.env(x), v, y, dv), ty),
        one.if(Fl.Val.is_num(t, v), t, z, v, y, c, k, p, x, n, fs, kf, {==}, dv, pos, g(Ta.zip([False{}], Cd.Val.con{y, Cd.Val.nil{}})), own, be, pl, ok))))(pos, pl)

# Two arguments
# -------------

def two.last(b: Bool, +t: Nt.Num, +u: Nt.Num, +z: Fc.Does, +v: Fl.Val, +w: Fl.Val, +y: Cd.Val, +s: Cd.Val, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, q1: {Fl.Val.is_num(t, v) == True{} : Bool}, q2: {Fl.Val.is_num(u, w) == b : Bool}, +dv: R.Is(D.Val.den(R.Cx.env(x), v), y), +dw: R.Is(D.Val.den(R.Cx.env(x), w), s), +pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, +g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{y, Cd.Val.con{s, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{y, Cd.Val.con{s, Cd.Val.nil{}}})), kf}} : Cd.Step},
  own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry([False{}, False{}], c)), +be: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], c), x, n, Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, kf), ok: @+xs: List<&2, Nt.Number> -> @hx: {Nu.Kinds([t, u], xs) == True{} : Bool} -> Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{[t, u], z}, xs)) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{pick(b, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs}):
  match b:
    case True{}:
      num.use(t, v, y, R.Cx.env(x), v1 => y1 => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{v1, Fl.Val.con{w, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{y1, Cd.Val.con{s, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{y1, Cd.Val.con{s, Cd.Val.nil{}}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Does.code(z, 2n), Fl.Val.con{v1, Fl.Val.con{w, Fl.Val.nil{}}}, fs}), dv, q1,
        a => o1 => pos => g => num.use(u, w, s, R.Cx.env(x), w1 => s1 => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{Fl.Number.val(a), Fl.Val.con{w1, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{D.K.num(a), Cd.Val.con{s1, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{D.K.num(a), Cd.Val.con{s1, Cd.Val.nil{}}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Does.code(z, 2n), Fl.Val.con{Fl.Number.val(a), Fl.Val.con{w1, Fl.Val.nil{}}}, fs}), dw, q2,
          b => o2 => pos => g => yes.runs(z, [t, u], [a, b], 2n, k, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.Val.con{Fl.Number.val(a), Fl.Val.con{Fl.Number.val(b), Fl.Val.nil{}}}, fs, kf, a, b,
            ok([a, b], K.and.i(Nt.Num.is_eq(Nt.Num.of(a), t), Bool.and(Nt.Num.is_eq(Nt.Num.of(b), u), True{}), o1, K.and.i(Nt.Num.is_eq(Nt.Num.of(b), u), True{}, o2, {==}))), {==},
            call.at([False{}, False{}], c, k, x, n, Fl.Val.con{Fl.Number.val(a), Fl.Val.con{Fl.Number.val(b), Fl.Val.nil{}}}, Cd.Val.con{D.K.num(a), Cd.Val.con{D.K.num(b), Cd.Val.nil{}}}, kf, pos, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a)), D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Number.val(b), Fl.Val.nil{}}), D.K.num(a), Cd.Val.con{D.K.num(b), Cd.Val.nil{}}, V.val.number(R.Cx.env(x), a), Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(b)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(b), Cd.Val.nil{}, V.val.number(R.Cx.env(x), b), {==})), Unit{}, K.and.i(Ks.Val.is_term(D.K.num(a)), Ks.Val.are_terms(Cd.Val.con{D.K.num(b), Cd.Val.nil{}}), Md.num.term(R.Cx.env(x), a), K.and.i(Ks.Val.is_term(D.K.num(b)), True{}, Md.num.term(R.Cx.env(x), b), {==})), g), ({==}, {==}), w => ({==}, {==}), w => {==}, w => u => {==}, w => u => {==}, w => u => t => {==}, be))(pos, g))(pos, g)
    case False{}:
      own.runs([False{}, False{}], c, k, p, x, n, Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs, kf, own, be, pl, [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}], {==})

def two.first(b: Bool, +t: Nt.Num, +u: Nt.Num, +z: Fc.Does, +v: Fl.Val, +w: Fl.Val, +y: Cd.Val, +s: Cd.Val, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, q1: {Fl.Val.is_num(t, v) == b : Bool}, +dv: R.Is(D.Val.den(R.Cx.env(x), v), y), +dw: R.Is(D.Val.den(R.Cx.env(x), w), s), ts: R.True(Ks.Val.is_term(s)), +pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, +g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{y, Cd.Val.con{s, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{y, Cd.Val.con{s, Cd.Val.nil{}}})), kf}} : Cd.Step},
  own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry([False{}, False{}], c)), +be: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], c), x, n, Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, kf), ok: @+xs: List<&2, Nt.Number> -> @hx: {Nu.Kinds([t, u], xs) == True{} : Bool} -> Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{[t, u], z}, xs)) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{pick(b, Fl.Code.num{u, Fl.Atom.loc{1n}, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}}, Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs}):
  match b:
    case True{}:
      num.runs(u, 1n, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs, w, {==}, Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(s), True{}, V.val.term(R.Cx.env(x), w, s, dw), ts),
        two.last(Fl.Val.is_num(u, w), t, u, z, v, w, y, s, c, k, p, x, n, fs, kf, q1, {==}, dv, dw, pos, g, own, be, pl, ok))
    case False{}:
      own.runs([False{}, False{}], c, k, p, x, n, Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs, kf, own, be, pl, [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}], {==})

def two.right(+t: Nt.Num, +u: Nt.Num, +z: Fc.Does, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +env: Fl.Val, o: Open([False{}, False{}], c, x, n, env, fs, kf), g: @+xs: Cd.Val -> {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step},
  own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry([False{}, False{}], c)), ok: @+xs: List<&2, Nt.Number> -> @hx: {Nu.Kinds([t, u], xs) == True{} : Bool} -> Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{[t, u], z}, xs)) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)))), env, fs}):
  (+ys, o1) = o
  (dy, o2) = o1
  (ta, o3) = o2
  (l, o4) = o3
  (pos, o5) = o4
  (be, pl) = o5
  Mv.more.use(env, ys, R.Cx.env(x), 1n, e => j => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), e, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], c), x, n, e, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)))), e, fs}), dy, ta, l,
    v => r1 => y => z1 => dv => dr => ty => tr => lr => Mv.more.use(r1, z1, R.Cx.env(x), 0n, e => j => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{v, e}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], c), x, n, Fl.Val.con{v, e}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)))), Fl.Val.con{v, e}, fs}), dr, tr, lr,
      w => r2 => s => z2 => dw => dq => ts => tq => lq => Mv.none.use(r2, z2, R.Cx.env(x), e => j => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.con{w, e}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], c), x, n, Fl.Val.con{v, Fl.Val.con{w, e}}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], c)))), Fl.Val.con{v, Fl.Val.con{w, e}}, fs}), dq, tq, lq,
        pos => pl => num.runs(t, 0n, Fl.Code.num{u, Fl.Atom.loc{1n}, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}}, Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], c)), Fl.Val.con{v, Fl.Val.con{w, Fl.Val.nil{}}}, fs, v, {==}, Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(R.Cx.env(x), v, y, dv), ty),
          two.first(Fl.Val.is_num(t, v), t, u, z, v, w, y, s, c, k, p, x, n, fs, kf, {==}, dv, dw, ts, pos, g(Ta.zip([False{}, False{}], Cd.Val.con{y, Cd.Val.con{s, Cd.Val.nil{}}})), own, be, pl, ok)))))(pos, pl)

# The block
# ---------

# the code: u is the block of the def's own code
def code(+k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, ts: List<&2, Nt.Num>, z: Fc.Does, u: Nat) -> Fl.Code:
  Dr.Guards.code(ts, 0n, Fl.Code.jump{Nt.Fn.def{Nt.Side.call{}, k, u}, Dr.Levels.of(Dr.Tpl.count(entry(i, d)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(entry(i, d))))

def ds.args(i: Fc.Info) -> {Fc.Info.args(Some{i}) == Dr.Info.ds(i) : List<&2, Bool>}:
  match i:
    case Fc.Info{_, _, _, _, _}:
      {==}

def block.at(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +ts: List<&2, Nt.Num>, +z: Fc.Does, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +hi: {D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k) == Some{i} : Maybe<&2, Fc.Info>},
  +hd: {Cd.Def.find(R.Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>}, +ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, mine: W.Own(R.Cx.env(x), f0(k), entry(i, d)), own: W.Own(R.Cx.env(x), f1(k), entry(i, d)), b: N.Begins(f0(k), entry(i, d), x, n, env, fs, kf)) ->
  N.Runs(p, x, n, N.Rank.of(f0(k), entry(i, d)), Fl.State{code(k, i, d, ts, z, 1n), env, fs}):
  Ms.size.use(Dr.Info.ds(i), ts, as => js => @+mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(as, Dr.Def.code(d))) -> @+own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry(as, Dr.Def.code(d))) -> @+b: N.Begins(f0(k), Dr.Def.entry(as, Dr.Def.code(d)), x, n, env, fs, kf) -> @+na: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == as : List<&2, Bool>} ->
      @+ha: {Ar.Info.arith(i) == Some{Fc.Arith{js, z}} : Maybe<&2, Fc.Arith>} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry(as, Dr.Def.code(d))), Fl.State{Dr.Guards.code(js, 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry(as, Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry(as, Dr.Def.code(d))))), env, fs}),
    (%ds.args(i) : {Ms.Size.fits(_, ts) == True{} : Bool}; Ms.size(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, Fc.Arith{ts, z}, ha)),
    t => mine => own => b => na => ha => one.right(t, z, Dr.Def.code(d), k, p, x, n, fs, kf, env, open([False{}], Dr.Def.code(d), k, x, n, env, fs, kf, mine, b), xs => def.call(~limits, d, R.Cx.env(x), k, xs, kf, hd, False{}, Nil{}, na), own,
      xs => hx => Ar.arith(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, Fc.Arith{[t], z}, ha, xs, hx, kf)),
    t => u => mine => own => b => na => ha => two.right(t, u, z, Dr.Def.code(d), k, p, x, n, fs, kf, env, open([False{}, False{}], Dr.Def.code(d), k, x, n, env, fs, kf, mine, b), xs => def.call(~limits, d, R.Cx.env(x), k, xs, kf, hd, False{}, [False{}], na), own,
      xs => hx => Ar.arith(~limits, D.Env.book(R.Cx.env(x)), k, i, hi, Fc.Arith{[t, u], z}, ha, xs, hx, kf)))(mine, own, b,
    Equal.trans(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)), Fc.Info.args(Some{i}), Dr.Info.ds(i), Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k), Some{i}, hi), ds.args(i)), ha)

def block.of(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +ts: List<&2, Nt.Num>, +z: Fc.Does, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +e: {R.Cx.env(x) == E : D.Env},
  hi: {D.Info.of(~limits, D.Env.book(E), k) == Some{i} : Maybe<&2, Fc.Info>}, hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>}, ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, mine: W.Own(E, f0(k), entry(i, d)), own: W.Own(E, f1(k), entry(i, d)),
  b: N.Begins(f0(k), entry(i, d), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(f0(k), entry(i, d)), Fl.State{code(k, i, d, ts, z, 1n), env, fs}):
  +g = Equal.sym(D.Env, R.Cx.env(x), E, e)
  block.at(~limits, k, i, d, ts, z, p, x, n, env, fs, kf, (%g : {D.Info.of(~limits, D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), (%g : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), ha,
    (%g : W.Own(_, f0(k), entry(i, d)); mine), (%g : W.Own(_, f1(k), entry(i, d)); own), b)

# LEMMA: it does what K does
def block.right(~limits: Cfg.Limits, +E: D.Env, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +ts: List<&2, Nt.Num>, +z: Fc.Does, +p: Fs.Prog, +hi: {D.Info.of(~limits, D.Env.book(E), k) == Some{i} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>},
  +ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d)), +own: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 1n}, entry(i, d))) ->
  N.Block.right(p, E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d), code(k, i, d, ts, z, 1n)):
  x => n => env => fs => kf => e => b => r => block.of(~limits, E, k, i, d, ts, z, p, x, n, env, fs, kf, e, hi, hd, ha, mine, own, b)
