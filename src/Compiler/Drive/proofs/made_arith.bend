# Drive: the first block of a def that is arithmetic
# ==================================================
#
# It tests whether its values are numbers of the kinds that the arithmetic asks for. When
# they are, it computes the value that K gives; else it goes to the block of the def's own
# code, which starts at the same place of K.

import Base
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
import ../../../Shared/proofs/split.bend as By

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

# the value v at the level i is a number of the kind t, or not
def num.runs(+t: Nt.Num, +i: Nat, +h: Fl.Code, +m: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +e: {Fl.Atom.val(env, Fl.Atom.loc{i}) == Some{v} : Maybe<&2, Fl.Val>}, ft: R.True(Fl.Val.is_term(v)),
  r: N.Runs(p, x, n, q, Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}):
  Rk.step(p, x, n, q, Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}, Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}, (%Equal.sym(Bool, Fl.Atom.is_term(env, Fl.Atom.loc{i}), True{}, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : R.True(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); ft)) : {Fl.State.step.if(_, Fs.Prog.blocks(p), Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}) == Fl.Step.next{Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}} : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : {Fl.Step.with(_, w => Fl.Step.pick(Fl.Val.is_num(t, w), h, m, env, fs)) == Fl.Step.next{Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}} : Fl.Step}; By.bool(Fl.Val.is_num(t, v), b => {Fl.Step.pick(b, h, m, env, fs) == Fl.Step.next{Fl.State{pick(b, h, m), env, fs}} : Fl.Step}, {==}, {==})), Rk.ever.zero(x), r)

# v is the number z, and so is what it stands for
def num.use(+t: Nt.Num, +v: Fl.Val, +y: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +dv: R.Is(D.Val.den(E, v), y), h: R.True(Fl.Val.is_num(t, v)), f: @+z: Nt.Number -> @+o: Vn.Of(z, t) -> G(Fl.Number.val(z), D.K.num(z))) -> G(v, y):
  {\{Tuple: +z2 => \{Tuple: +e => o2 => (%Equal.sym(Fl.Val, v, Fl.Number.val(z2), e) : G(_, y); %Ki.some.inj(Cd.Val, D.K.num(z2), y, Equal.trans(Maybe<&2, Cd.Val>, Some{D.K.num(z2)}, D.Val.den(E, Fl.Number.val(z2)), Some{y}, Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, Fl.Number.val(z2)), Some{D.K.num(z2)}, V.val.number(E, z2)), (%e : {D.Val.den(E, _) == Some{y} : Maybe<&2, Cd.Val>}; dv))) : G(Fl.Number.val(z2), _); f(z2, o2)); \{}}; \{}} : @h2: Sigma<&2, &2, Nt.Number, z3 => R.P2({v == Fl.Number.val(z3) : Fl.Val}, Vn.Of(z3, t))> -> G(v, y)}(Vn.is_num.val(t, v, h))

# at the same place of K, a block of a smaller rank comes later
def later.same(+n: Nat, +q: Nat, +r: Nat, h: R.True(Nat.is_lt(r, q))) -> R.True(N.Later(n, n, q, r)):
  By.bool(Nat.is_lt(n, n), a => R.True(Bool.or(a, Bool.and(Nat.is_eq(n, n), Nat.is_lt(r, q)))), {==}, (%Equal.sym(Bool, Nat.is_eq(n, n), True{}, Vn.nat.same(n)) : {Bool.and(_, Nat.is_lt(r, q)) == True{} : Bool}; h))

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

def open(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(ds, c)), b: N.Begins(f0(k), Dr.Def.entry(ds, c), x, n, env, fs, kf)) -> Open(ds, c, x, n, env, fs, kf):
  (_, m1) = mine
  (+gets, m2) = m1
  (_, gives) = m2
  (_, b1) = b
  (bl, b2) = b1
  (+pl, +_) = b2
  {\{Tuple: +at => \{Tuple: _ => \{Tuple: +ys => \{Tuple: +dy => _ => {\{Tuple: ta => l => (ys, (dy, (ta, (l, (at, ((%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), (%gets : N.Place(_, Dr.Def.entry(ds, c), x, n, env, kf); pl))))))); \{}} : @h4: R.P2(R.True(D.Vals.fit(D.Fit.start(D.Fit.terms{}, R.Tpl.way(Dr.Def.entry(ds, c))), ys)), {Fl.Val.length(env) == Dr.Tpl.count(Dr.Def.entry(ds, c)) : Nat}) -> Open(ds, c, x, n, env, fs, kf)}(Pl.fits(Dr.Def.entry(ds, c), D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), dy, at)); \{}}; \{}}; \{}}; \{}} : @h5: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf) -> Open(ds, c, x, n, env, fs, kf)}((%gets : N.Place(_, Dr.Def.entry(ds, c), x, n, env, kf); pl))

# K's call of a def with an argument starts its code
def def.call(d: Cd.Def, +E: D.Env, +k: List<&2, Word(8n)>, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>}, -e: Bool, -r: List<&2, Bool>, na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == Con{e, r} : List<&2, Bool>}) ->
  {Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(xs), kf}} : Cd.Step}:
  match d:
    case Cd.Def.fun{+j, +e2, +c}:
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{d}, hd) : {Cd.Step.call(_, xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}
      {==}
    case Cd.Def.run{+j, +c}:
      K.ft({Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}, Equal.cong(List<&2, Bool>, Bool, z => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @ds2: List<&2, Bool> -> Bool}(z), Nil{}, Con{e, r},
        Equal.trans(List<&2, Bool>, Nil{}, Fc.Info.args(D.Info.of(D.Env.book(E), k)), Con{e, r}, Equal.sym(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(E), k)), Nil{}, Df.run.flags(D.Env.book(E), k, j, c, hd)), na)))

# the block starts where K's call does
def call.at(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, -n: Nat, +env: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, pos: {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, dy: R.Is(D.Val.den(R.Cx.env(x), env), ys),
  s: Ta.Same(ds, ys), t: R.True(Ks.Val.are_terms(ys)), g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}} : Cd.Step}) -> {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) : Cd.Step}:
  Equal.trans(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf),
    Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}},
      Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf), Some{R.Cx.at(x, n)}, pos), Cg.pos.ok(ds, c, R.Cx.env(x), env, ys, kf, dy, s, t))),
    Equal.sym(Cd.Step, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf), Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}, g))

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
    {\{Tuple: +m => \{Tuple: l => \{Tuple: e => g2 => (m, (l, (e, Rk.held.more(x, m, 0n, 4n, R.Hands(v, kf), {==}, g2)))); \{}}; \{}}; \{}} : @h3: Ch.Gave(x, n, v, kf) -> Md.Ends(x, n, v, kf)}(Ch.gave(x, n, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(xs), kf), v, kf, at, g)))

# The block
# ---------

# the code: u is the block of the def's own code
def code(+k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, ts: List<&2, Nt.Num>, z: Fc.Does, u: Nat) -> Fl.Code:
  Dr.Guards.code(ts, 0n, Fl.Code.jump{Nt.Fn.def{Nt.Side.call{}, k, u}, Dr.Levels.of(Dr.Tpl.count(entry(i, d)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(entry(i, d))))

def ds.args(i: Fc.Info) -> {Fc.Info.args(Some{i}) == Dr.Info.ds(i) : List<&2, Bool>}:
  match i:
    case Fc.Info{_, _, _, _, _}:
      {==}

# LEMMA: it does what K does
def block.right(+E: D.Env, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +ts: List<&2, Nt.Num>, +z: Fc.Does, +p: Fs.Prog, +hi: {D.Info.of(D.Env.book(E), k) == Some{i} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>},
  +ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d)), +own: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 1n}, entry(i, d))) ->
  N.Block.right(p, E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, entry(i, d), code(k, i, d, ts, z, 1n)):
  +x => +n => +env => +fs => +kf => e => b => r => (+g = Equal.sym(D.Env, R.Cx.env(x), E, e); Ms.size.use(Dr.Info.ds(i), ts, as => js => @+mine2: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(as, Dr.Def.code(d))) -> @+own2: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry(as, Dr.Def.code(d))) -> @+b5: N.Begins(f0(k), Dr.Def.entry(as, Dr.Def.code(d)), x, n, env, fs, kf) -> @+na: {Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)) == as : List<&2, Bool>} -> @+ha2: {Ar.Info.arith(i) == Some{Fc.Arith{js, z}} : Maybe<&2, Fc.Arith>} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry(as, Dr.Def.code(d))), Fl.State{Dr.Guards.code(js, 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry(as, Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry(as, Dr.Def.code(d))))), env, fs}), (%ds.args(i) : {Ms.Size.fits(_, ts) == True{} : Bool}; Ms.size(D.Env.book(R.Cx.env(x)), k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{ts, z}, ha)), +t => mine2 => own2 => b5 => na => ha2 => {\{Tuple: +ys => \{Tuple: dy => \{Tuple: ta => \{Tuple: l => \{Tuple: pos => \{Tuple: +be => pl => Mv.more.use(env, ys, R.Cx.env(x), 0n, e3 => w => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}], Dr.Def.code(d)), R.Cx.env(x), e3, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}], Dr.Def.code(d)), x, n, e3, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))))), e3, fs}), dy, ta, l, +v => rest => +y => zs => dv => dr => ty => tr => lr => Mv.none.use(rest, zs, R.Cx.env(x), r3 => w => @+pos: {D.Tpl.pos(Dr.Def.entry([False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{v, r3}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}], Dr.Def.code(d)), x, n, Fl.Val.con{v, r3}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))))), Fl.Val.con{v, r3}, fs}), dr, tr, lr, +pos => pl => num.runs(t, 0n, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.Val.con{v, Fl.Val.nil{}}, fs, v, {==}, Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(y), True{}, V.val.term(R.Cx.env(x), v, y, dv), ty), {\{True: q2 => num.use(t, v, y, R.Cx.env(x), v1 => y1 => @+pos2: {D.Tpl.pos(Dr.Def.entry([False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{v1, Fl.Val.nil{}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g2: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}], Cd.Val.con{y1, Cd.Val.nil{}}), kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(Ta.zip([False{}], Cd.Val.con{y1, Cd.Val.nil{}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.State{Dr.Does.code(z, 1n), Fl.Val.con{v1, Fl.Val.nil{}}, fs}), dv, q2, a => o6 => pos2 => g2 => yes.runs(z, [t], [a], 1n, k, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.Val.con{Fl.Number.val(a), Fl.Val.nil{}}, fs, kf, a, a, Ar.arith(D.Env.book(R.Cx.env(x)), k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{[t], z}, ha2, [a], K.and.i(Nt.Num.is_eq(Nt.Num.of(a), t), True{}, o6, {==}), kf), {==}, call.at([False{}], Dr.Def.code(d), k, x, n, Fl.Val.con{Fl.Number.val(a), Fl.Val.nil{}}, Cd.Val.con{D.K.num(a), Cd.Val.nil{}}, kf, pos2, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(a), Cd.Val.nil{}, V.val.number(R.Cx.env(x), a), {==}), Unit{}, K.and.i(Ks.Val.is_term(D.K.num(a)), True{}, Md.num.term(R.Cx.env(x), a), {==}), g2), ({==}, {==}), w2 => ({==}, {==}), w2 => {==}, w2 => u2 => {==}, w2 => u2 => {==}, w2 => u2 => t2 => {==}, be))(pos, def.call(d, R.Cx.env(x), k, Ta.zip([False{}], Cd.Val.con{y, Cd.Val.nil{}}), kf, (%g : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), False{}, Nil{}, na)); \{False: q2 => own.runs([False{}], Dr.Def.code(d), k, p, x, n, Fl.Val.con{v, Fl.Val.nil{}}, fs, kf, own2, be, pl, [Fl.Atom.loc{0n}], {==}); \{}}} : @b2: Bool -> @q2: {Fl.Val.is_num(t, v) == b2 : Bool} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.State{pick(b2, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}]}), Fl.Val.con{v, Fl.Val.nil{}}, fs})}(Fl.Val.is_num(t, v), {==}))))(pos, pl); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @o7: Open([False{}], Dr.Def.code(d), x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}], Dr.Def.code(d))))), env, fs})}(open([False{}], Dr.Def.code(d), k, x, n, env, fs, kf, mine2, b5)), +t => +u => mine2 => +own2 => b5 => na => ha2 => {\{Tuple: +ys2 => \{Tuple: dy2 => \{Tuple: ta2 => \{Tuple: l2 => \{Tuple: pos3 => \{Tuple: +be2 => +pl2 => Mv.more.use(env, ys2, R.Cx.env(x), 1n, e2 => j => @+pos3: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), R.Cx.env(x), e2, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), x, n, e2, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))))), e2, fs}), dy2, ta2, l2, +v2 => r1 => +y2 => z1 => dv2 => dr2 => ty2 => tr2 => lr2 => Mv.more.use(r1, z1, R.Cx.env(x), 0n, e2 => j => @+pos3: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{v2, e2}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), x, n, Fl.Val.con{v2, e2}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))))), Fl.Val.con{v2, e2}, fs}), dr2, tr2, lr2, +w3 => r2 => +s => z2 => dw => dq => ts2 => tq => lq => Mv.none.use(r2, z2, R.Cx.env(x), e2 => j => @+pos3: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{v2, Fl.Val.con{w3, e2}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), x, n, Fl.Val.con{v2, Fl.Val.con{w3, e2}}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))))), Fl.Val.con{v2, Fl.Val.con{w3, e2}}, fs}), dq, tq, lq, +pos3 => pl2 => num.runs(t, 0n, Fl.Code.num{u, Fl.Atom.loc{1n}, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}}, Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs, v2, {==}, Equal.trans(Bool, Fl.Val.is_term(v2), Ks.Val.is_term(y2), True{}, V.val.term(R.Cx.env(x), v2, y2, dv2), ty2), By.bool.of(Fl.Val.is_num(t, v2), b4 => N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{pick(b4, Fl.Code.num{u, Fl.Atom.loc{1n}, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}}, Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}), Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs}), q1 => num.runs(u, 1n, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs, w3, {==}, Equal.trans(Bool, Fl.Val.is_term(w3), Ks.Val.is_term(s), True{}, V.val.term(R.Cx.env(x), w3, s, dw), ts2), {\{True: q22 => num.use(t, v2, y2, R.Cx.env(x), v12 => y12 => @+pos22: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{v12, Fl.Val.con{w3, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g22: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{y12, Cd.Val.con{s, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{y12, Cd.Val.con{s, Cd.Val.nil{}}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Does.code(z, 2n), Fl.Val.con{v12, Fl.Val.con{w3, Fl.Val.nil{}}}, fs}), dv2, q1, a2 => o12 => pos22 => g22 => num.use(u, w3, s, R.Cx.env(x), w1 => s1 => @+pos22: {D.Tpl.pos(Dr.Def.entry([False{}, False{}], Dr.Def.code(d)), R.Cx.env(x), Fl.Val.con{Fl.Number.val(a2), Fl.Val.con{w1, Fl.Val.nil{}}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g22: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip([False{}, False{}], Cd.Val.con{D.K.num(a2), Cd.Val.con{s1, Cd.Val.nil{}}}), kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(Ta.zip([False{}, False{}], Cd.Val.con{D.K.num(a2), Cd.Val.con{s1, Cd.Val.nil{}}})), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Does.code(z, 2n), Fl.Val.con{Fl.Number.val(a2), Fl.Val.con{w1, Fl.Val.nil{}}}, fs}), dw, q22, b22 => o22 => pos22 => g22 => yes.runs(z, [t, u], [a2, b22], 2n, k, p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.Val.con{Fl.Number.val(a2), Fl.Val.con{Fl.Number.val(b22), Fl.Val.nil{}}}, fs, kf, a2, b22, Ar.arith(D.Env.book(R.Cx.env(x)), k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{[t, u], z}, ha2, [a2, b22], K.and.i(Nt.Num.is_eq(Nt.Num.of(a2), t), Bool.and(Nt.Num.is_eq(Nt.Num.of(b22), u), True{}), o12, K.and.i(Nt.Num.is_eq(Nt.Num.of(b22), u), True{}, o22, {==})), kf), {==}, call.at([False{}, False{}], Dr.Def.code(d), k, x, n, Fl.Val.con{Fl.Number.val(a2), Fl.Val.con{Fl.Number.val(b22), Fl.Val.nil{}}}, Cd.Val.con{D.K.num(a2), Cd.Val.con{D.K.num(b22), Cd.Val.nil{}}}, kf, pos22, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a2)), D.Val.den(R.Cx.env(x), Fl.Val.con{Fl.Number.val(b22), Fl.Val.nil{}}), D.K.num(a2), Cd.Val.con{D.K.num(b22), Cd.Val.nil{}}, V.val.number(R.Cx.env(x), a2), Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(b22)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(b22), Cd.Val.nil{}, V.val.number(R.Cx.env(x), b22), {==})), Unit{}, K.and.i(Ks.Val.is_term(D.K.num(a2)), Ks.Val.are_terms(Cd.Val.con{D.K.num(b22), Cd.Val.nil{}}), Md.num.term(R.Cx.env(x), a2), K.and.i(Ks.Val.is_term(D.K.num(b22)), True{}, Md.num.term(R.Cx.env(x), b22), {==})), g22), ({==}, {==}), w22 => ({==}, {==}), w22 => {==}, w22 => u22 => {==}, w22 => u22 => {==}, w22 => u22 => t22 => {==}, be2))(pos22, g22))(pos3, def.call(d, R.Cx.env(x), k, Ta.zip([False{}, False{}], Cd.Val.con{y2, Cd.Val.con{s, Cd.Val.nil{}}}), kf, (%g : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), False{}, [False{}], na)); \{False: q22 => own.runs([False{}, False{}], Dr.Def.code(d), k, p, x, n, Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs, kf, own2, be2, pl2, [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}], {==}); \{}}} : @b3: Bool -> @q22: {Fl.Val.is_num(u, w3) == b3 : Bool} -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{pick(b3, Dr.Does.code(z, 2n), Fl.Code.jump{f1(k), [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}]}), Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs})}(Fl.Val.is_num(u, w3), {==})), q1 => own.runs([False{}, False{}], Dr.Def.code(d), k, p, x, n, Fl.Val.con{v2, Fl.Val.con{w3, Fl.Val.nil{}}}, fs, kf, own2, be2, pl2, [Fl.Atom.loc{0n}, Fl.Atom.loc{1n}], {==}))))))(pos3, pl2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @o8: Open([False{}, False{}], Dr.Def.code(d), x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), Fl.State{Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))), 0n)}, Dr.Does.code(z, Dr.Tpl.count(Dr.Def.entry([False{}, False{}], Dr.Def.code(d))))), env, fs})}(open([False{}, False{}], Dr.Def.code(d), k, x, n, env, fs, kf, mine2, b5)))((%g : W.Own(_, f0(k), entry(i, d)); mine), (%g : W.Own(_, f1(k), entry(i, d)); own), b, Equal.trans(List<&2, Bool>, Fc.Info.args(D.Info.of(D.Env.book(R.Cx.env(x)), k)), Fc.Info.args(Some{i}), Dr.Info.ds(i), Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), D.Info.of(D.Env.book(R.Cx.env(x)), k), Some{i}, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi)), ds.args(i)), ha))
