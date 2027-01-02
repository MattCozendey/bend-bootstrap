# Drive: the first block of a def that is arithmetic
# ==================================================
#
# It tests whether its values are numbers of the kinds that the arithmetic asks for. When
# they are, it computes the value that K gives; else it goes to the block of the def's own
# code, which starts at the same place of K.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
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
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2
import ../../Naive/impl.bend as Imp
import ../../Prims/impl.bend as Imp2
import ../../Build/impl.bend as Imp3
import ../../Prims/proofs/good.bend as Goo
import ../../Naive/proofs/fwd.bend as Fwd
import ../../../Book/impl.bend as Imp4
import ./call_prim.bend as Cal
import ../../../Shared/f32.bend as F322
import ./call_flo.bend as Cal2

# the block of the calls of the def d, of which i is known

def entry.code(d: Cd.Def) -> Dr.Tpl:
  Dr.Def.entry([False{}, False{}], Dr.Def.code(d))

def entry(+i: Fc.Info, +d: Cd.Def) -> Dr.Tpl:
  Te2.entry.ds(i, d)

# Guards
# ------

def pick(b: Bool, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  match b:
    case True{}:
      h
    case False{}:
      m

# the value v at the level i is a number of the kind t, or not
def num.runs(+t: Nt.Num, +i: Nat, +h: Fl.Code, +m: Fl.Code, +p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +e: {Fl.Atom.val(env, Fl.Atom.loc{i}) == Some{v} : Maybe<&2, Fl.Val>}, ft: K1.Yes(Fl.Val.is_term(v)),
  r: N.Runs(p, x, n, q, Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}):
  +t2: Fl.State = Fl.State{Fl.Code.num{t, Fl.Atom.loc{i}, h, m}, env, fs}
  +t1: Fl.State = Fl.State{pick(Fl.Val.is_num(t, v), h, m), env, fs}
  Rk.step(p, x, n, q, t2, t1, (%Equal.sym(Bool, Fl.Atom.is_term(env, Fl.Atom.loc{i}), True{}, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : K1.Yes(Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{}))); ft)) : {Fl.State.step.if(_, Fs.Prog.blocks(p), t2) == Fl.Step.next{t1} : Fl.Step}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, Fl.Atom.loc{i}), Some{v}, e) : {Fl.Step.with(_, w => Fl.Step.pick(Fl.Val.is_num(t, w), h, m, env, fs)) == Fl.Step.next{t1} : Fl.Step}; By.bool(Fl.Val.is_num(t, v), b => {Fl.Step.pick(b, h, m, env, fs) == Fl.Step.next{Fl.State{pick(b, h, m), env, fs}} : Fl.Step}, {==}, {==})), Rk.ever.zero(x), r)

# v is the number z, and so is what it stands for
def num.use(+t: Nt.Num, +v: Fl.Val, +y: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, +dv: R.Is(D.Val.den(E, v), y), h: K1.Yes(Fl.Val.is_num(t, v)), f: @+z: Nt.Number -> @+o: Vn.Of(z, t) -> G(Fl.Number.val(z), D.K.num(z))) -> G(v, y):
  {\{Tuple: +z2 => \{Tuple: +e => o2 => (%Equal.sym(Fl.Val, v, Fl.Number.val(z2), e) : G(_, y); %K1.some.inj(Cd.Val, D.K.num(z2), y, (%V.val.number(E, z2) : {_ == Some{y} : Maybe<&2, Cd.Val>}; (%e : {D.Val.den(E, _) == Some{y} : Maybe<&2, Cd.Val>}; dv))) : G(Fl.Number.val(z2), _); f(z2, o2)); \{}}; \{}} : @h2: Sigma<&2, &2, Nt.Number, z3 => K1.P2({v == Fl.Number.val(z3) : Fl.Val}, Vn.Of(z3, t))> -> G(v, y)}(Vn.is_num.val(t, v, h))

# at the same place of K, a block of a smaller rank comes later
def later.same(+n: Nat, +q: Nat, +r: Nat, h: K1.Yes(Nat.is_lt(r, q))) -> K1.Yes(N.Later(n, n, q, r)):
  By.bool(Nat.is_lt(n, n), a => K1.Yes(Bool.or(a, Bool.and(Nat.is_eq(n, n), Nat.is_lt(r, q)))), {==}, (%Equal.sym(Bool, Nat.is_eq(n, n), True{}, K1.eq.refl(n)) : K1.Yes(Bool.and(_, Nat.is_lt(r, q))); h))

# the first block of the calls of k, and the one of its own code
def f0(k: List<&2, Word(8n)>) -> Nt.Fn:
  Te2.def.call(k)

def f1(k: List<&2, Word(8n)>) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, k, 1n}

# the block goes on with the def's own code, which gets the same values
def own.runs(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, own: W.Own(R.Cx.env(x), f1(k), Dr.Def.entry(ds, c)), be: N.Below.env(x, fs, kf),
  pl: N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf), +as: List<&2, Fl.Atom>, a: {Fl.Atom.vals(env, as) == Some{env} : Maybe<&2, Fl.Val>}) -> N.Runs(p, x, n, N.Rank.of(f0(k), Dr.Def.entry(ds, c)), Fl.State{Fl.Code.jump{f1(k), as}, env, fs}):
  (spec, q) = own
  (gets, q1) = q
  (_, gives) = q1
  +t1 = Dr.Def.entry(ds, c)
  Rk.end(p, x, n, N.Rank.of(f0(k), t1), Fl.State{Fl.Code.jump{f1(k), as}, env, fs}, (env, (a, (t1, (n, (kf, ({==}, (later.same(n, N.Rank.of(f0(k), t1), N.Rank.of(f1(k), t1), {==}),
    (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f1(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); be),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), f1(k)), D.Fit.terms{}, gets) : N.Place(_, t1, x, n, env, kf); pl), Unit{})))))))))))

# What the block starts with
# --------------------------

# its values env, which are ys in K
def Open(-ds: List<&2, Bool>, -c: Cd.Code, -x: R.Cx, -n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P5(R.is.den(x, env, ys), K1.Yes(Ks.Val.are_terms(ys)), {Fl.Val.length(env) == Dr.Tpl.count(Dr.Def.entry(ds, c)) : Nat}, {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>},
    K1.P2(N.Below.env(x, fs, kf), N.Place(D.Fit.terms{}, Dr.Def.entry(ds, c), x, n, env, kf)))>

def open(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, mine: W.Own(R.Cx.env(x), f0(k), Dr.Def.entry(ds, c)), b: N.Begins(f0(k), Dr.Def.entry(ds, c), x, n, env, fs, kf)) -> Open(ds, c, x, n, env, fs, kf):
  (_, m1) = mine
  (+gets, m2) = m1
  (_, gives) = m2
  (_, b1) = b
  (bl, b2) = b1
  (+pl, __c) = b2
  +t1 = Dr.Def.entry(ds, c)
  +_ = {__c : Sigma<&2, &2, Bool, first => Sigma<&2, &2, Nat, u => Sigma<&2, &2, R.Held.at(first, x, n, u), _ => {Cmp.is_le(Nat.cmp(R.Step.size(R.Cx.at(x, n)), 4n+u)) == True{} : Bool}>>>}
  {\{Tuple: +at => \{Tuple: _ => \{Tuple: +ys => \{Tuple: +dy => _ => {\{Tuple: ta => l => (ys, (dy, (ta, (l, (at, ((%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), (%gets : N.Place(_, t1, x, n, env, kf); pl))))))); \{}} : @h4: K1.P2(K1.Yes(D.Vals.fit(D.Fit.start(D.Fit.terms{}, R.Tpl.way(t1)), ys)), {Fl.Val.length(env) == Dr.Tpl.count(t1) : Nat}) -> Open(ds, c, x, n, env, fs, kf)}(Pl.fits(t1, D.Fit.terms{}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), dy, at)); \{}}; \{}}; \{}}; \{}} : @h5: N.Place(D.Fit.terms{}, t1, x, n, env, kf) -> Open(ds, c, x, n, env, fs, kf)}((%gets : N.Place(_, t1, x, n, env, kf); pl))

# K's call of a def with an argument starts its code
def def.call(d: Cd.Def, +E: D.Env, +k: List<&2, Word(8n)>, -xs: Cd.Val, -kf: List<&2, Cd.Frame>, +hd: {Cd.Def.find(D.Env.defs(E), k) == Some{d} : Maybe<&2, Cd.Def>}, -e: Bool, -r: List<&2, Bool>, na: {Fc.Info.args(D.Info.of(D.Env.book(E), k)) == Con{e, r} : List<&2, Bool>}) ->
  {Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{Dr.Def.code(d), Sy.one(xs), kf}} : Cd.Step}:
  match d:
    case Cd.Def.fun{+j, +e2, +c}:
      %Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{d}, hd) : {Cd.Step.call(_, xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}
      {==}
    case Cd.Def.run{+j, +c}:
      K1.ft({Cd.Step.call(Cd.Def.find(D.Env.defs(E), k), xs, kf) == Cd.Step.next{Cd.State{c, Sy.one(xs), kf}} : Cd.Step}, Equal.cong(List<&2, Bool>, Bool, z => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @ds2: List<&2, Bool> -> Bool}(z), Nil{}, Con{e, r},
        (%Df.run.flags(D.Env.book(E), k, j, c, hd) : {_ == Con{e, r} : List<&2, Bool>}; na)))

# the block starts where K's call does
def call.at(+ds: List<&2, Bool>, +c: Cd.Code, +k: List<&2, Word(8n)>, +x: R.Cx, -n: Nat, +env: Fl.Val, +ys: Cd.Val, +kf: List<&2, Cd.Frame>, pos: {D.Tpl.pos(Dr.Def.entry(ds, c), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, dy: R.is.den(x, env, ys),
  s: Ta.Same(ds, ys), t: K1.Yes(Ks.Val.are_terms(ys)), g: {Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) == Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}} : Cd.Step}) -> {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf) : Cd.Step}:
  -t1: Cd.Step = Cd.Step.next{Cd.State{c, Sy.one(Ta.zip(ds, ys)), kf}}
  %Equal.sym(Cd.Step, Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ta.zip(ds, ys), kf), t1, g) : {R.Cx.at(x, n) == _ : Cd.Step}
  K1.some.inj(Cd.Step, R.Cx.at(x, n), t1, (%pos : {_ == Some{t1} : Maybe<&2, Cd.Step>}; Cg.pos.ok(ds, c, R.Cx.env(x), env, ys, kf, dy, s, t)))

# the values are the numbers xs: the code gives what K's call of k gives
def yes.runs(+z: Fc.Does, +ts: List<&2, Nt.Num>, +xs: List<&2, Nt.Number>, +n0: Nat, +k: List<&2, Word(8n)>, +p: Fs.Prog, +x: R.Cx, +n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +a: Nt.Number, +b: Nt.Number,
  ok: Ar.Ok(D.Env.book(R.Cx.env(x)), k, kf, Fc.Arith{ts, z}, xs), ev: {Nu.Does.args(z, xs) == Nu.Does.val(z, a, b) : Maybe<&2, Cd.Val>}, +at: {R.Cx.at(x, n) == Cd.Step.call(Cd.Def.find(R.Cx.defs(x), k), Ar.lives(xs), kf) : Cd.Step}, see: Md.Sees(env, n0, a, b),
  old: @+w: Fl.Val -> Md.Sees(Fl.Val.snoc(env, w), n0, a, b), new: @+w: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(env, w), Fl.Atom.loc{n0}) == Some{w} : Maybe<&2, Fl.Val>},
  new2: @+w: Fl.Val -> @+u: Fl.Val -> {Fl.Atom.val(Te.snoc.snoc(env, w, u), Fl.Atom.loc{1n+n0}) == Some{u} : Maybe<&2, Fl.Val>},
  new3: @+z: Fl.Val -> @+w: Fl.Val -> {Fl.Atom.val(Te.snoc.snoc(env, z, w), Fl.Atom.loc{n0}) == Some{z} : Maybe<&2, Fl.Val>},
  new4: @+z: Fl.Val -> @+w: Fl.Val -> @+t: Fl.Val -> {Fl.Atom.val(Fl.Val.snoc(Te.snoc.snoc(env, z, w), t), Fl.Atom.loc{2n+n0}) == Some{t} : Maybe<&2, Fl.Val>}, be: N.Below.env(x, fs, kf)) -> N.Runs(p, x, n, q, Fl.State{Dr.Does.code(z, n0), env, fs}):
  (+v, ok1) = ok
  (hv, g) = ok1
  Md.does.runs(z, n0, p, x, n, q, env, fs, kf, a, b, v, (%ev : {_ == Some{v} : Maybe<&2, Cd.Val>}; hv), see, old, new, new2, new3, new4, be,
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
  +ha: {Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, +mine: W.Own(E, Te2.def.call(k), entry(i, d)), +own: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 1n}, entry(i, d))) ->
  N.Block.right(p, E, Te2.def.call(k), entry(i, d), code(k, i, d, ts, z, 1n)):
  +t18: Fl.Atom = Fl.Atom.loc{0n}
  +t9 = Dr.Does.code(z, 2n)
  -t6 = Dr.Def.entry([False{}], Dr.Def.code(d))
  +t5 = Dr.Def.code(d)
  +t4: Fl.Code = Fl.Code.jump{f1(k), [t18, Fl.Atom.loc{1n}]}
  +x => +n => +env => +fs => +kf => e => b => r => (+t16 = D.Env.book(R.Cx.env(x)); (-t12 = Cd.Def.find(R.Cx.defs(x), k); (+g = Equal.sym(D.Env, R.Cx.env(x), E, e); Ms.size.use(Dr.Info.ds(i), ts, as => js => (-t8 = Dr.Def.entry(as, t5); @+mine2: W.Own(R.Cx.env(x), f0(k), t8) -> @+own2: W.Own(R.Cx.env(x), f1(k), t8) -> @+b5: N.Begins(f0(k), t8, x, n, env, fs, kf) -> @+na: {Fc.Info.args(R.of.book(x, k)) == as : List<&2, Bool>} -> @+ha2: {Ar.Info.arith(i) == Some{Fc.Arith{js, z}} : Maybe<&2, Fc.Arith>} -> N.Runs(p, x, n, N.Rank.of(f0(k), t8), Fl.State{Dr.Guards.code(js, 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(t8), 0n)}, Dr.Does.code(z, Dr.Tpl.count(t8))), env, fs})), (%ds.args(i) : K1.Yes(Ms.Size.fits(_, ts)); Ms.size(t16, k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{ts, z}, ha)), +t => mine2 => own2 => b5 => na => ha2 => (-t3 = Dr.Guards.code([t], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(t6), 0n)}, Dr.Does.code(z, Dr.Tpl.count(t6))); {\{Tuple: ys => \{Tuple: dy => \{Tuple: ta => \{Tuple: l => \{Tuple: pos => \{Tuple: +be => pl => Mv.more.use(env, ys, R.Cx.env(x), 0n, e3 => w => @+pos: {D.Tpl.pos(t6, R.Cx.env(x), e3, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, t6, x, n, e3, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), t6), Fl.State{t3, e3, fs}), dy, ta, l, +v => rest => +y => zs => dv => dr => ty => tr => lr => (+t19: Fl.Val = Fl.Val.con{v, Fl.Val.nil{}}; Mv.none.use(rest, zs, R.Cx.env(x), r3 => w => @+pos: {D.Tpl.pos(t6, R.Cx.env(x), Fl.Val.con{v, r3}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl: N.Place(D.Fit.terms{}, t6, x, n, Fl.Val.con{v, r3}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), t6), Fl.State{t3, Fl.Val.con{v, r3}, fs}), dr, tr, lr, pos => pl => num.runs(t, 0n, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [t18]}, p, x, n, N.Rank.of(f0(k), t6), t19, fs, v, {==}, (%ty : {Fl.Val.is_term(v) == _ : Bool}; V.val.term(R.Cx.env(x), v, y, dv)), {\{True: q2 => num.use(t, v, y, R.Cx.env(x), v1 => y1 => (-t14 = Ta.zip([False{}], Cd.Val.con{y1, Cd.Val.nil{}}); @+pos2: {D.Tpl.pos(t6, R.Cx.env(x), Fl.Val.con{v1, Fl.Val.nil{}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g2: {Cd.Step.call(t12, t14, kf) == Cd.Step.next{Cd.State{t5, Sy.one(t14), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), t6), Fl.State{Dr.Does.code(z, 1n), Fl.Val.con{v1, Fl.Val.nil{}}, fs})), dv, q2, a => o6 => pos2 => g2 => yes.runs(z, [t], [a], 1n, k, p, x, n, N.Rank.of(f0(k), t6), Te2.con.val(a), fs, kf, a, a, Ar.arith(t16, k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{[t], z}, ha2, [a], K1.and.i(Nt.Num.is_eq(Nt.Num.of(a), t), True{}, o6, {==}), kf), {==}, call.at([False{}], t5, k, x, n, Te2.con.val(a), Cd.Val.con{D.K.num(a), Cd.Val.nil{}}, kf, pos2, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(a), Cd.Val.nil{}, V.val.number(R.Cx.env(x), a), {==}), Unit{}, K1.and.i(Ks.Val.is_term(D.K.num(a)), True{}, Md.num.term(R.Cx.env(x), a), {==}), g2), ({==}, {==}), w2 => ({==}, {==}), w2 => {==}, w2 => u2 => {==}, w2 => u2 => {==}, w2 => u2 => t2 => {==}, be))(pos, def.call(d, R.Cx.env(x), k, Ta.zip([False{}], Cd.Val.con{y, Cd.Val.nil{}}), kf, (%g : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), False{}, Nil{}, na)); \{False: q2 => own.runs([False{}], t5, k, p, x, n, t19, fs, kf, own2, be, pl, [t18], {==}); \{}}} : @b2: Bool -> @q2: {Fl.Val.is_num(t, v) == b2 : Bool} -> N.Runs(p, x, n, N.Rank.of(f0(k), t6), Fl.State{pick(b2, Dr.Does.code(z, 1n), Fl.Code.jump{f1(k), [t18]}), t19, fs})}(Fl.Val.is_num(t, v), {==})))))(pos, pl); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @o7: Open([False{}], t5, x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), t6), Fl.State{t3, env, fs})}(open([False{}], t5, k, x, n, env, fs, kf, mine2, b5))), +t => +u => mine2 => +own2 => b5 => na => ha2 => (-t1 = Dr.Guards.code([t, u], 0n, Fl.Code.jump{f1(k), Dr.Levels.of(Dr.Tpl.count(entry.code(d)), 0n)}, Dr.Does.code(z, Dr.Tpl.count(entry.code(d)))); {\{Tuple: ys2 => \{Tuple: dy2 => \{Tuple: ta2 => \{Tuple: l2 => \{Tuple: pos3 => \{Tuple: +be2 => +pl2 => Mv.more.use(env, ys2, R.Cx.env(x), 1n, e2 => j => @+pos3: {D.Tpl.pos(entry.code(d), R.Cx.env(x), e2, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, entry.code(d), x, n, e2, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t1, e2, fs}), dy2, ta2, l2, +v2 => r1 => +y2 => z1 => dv2 => dr2 => ty2 => tr2 => lr2 => Mv.more.use(r1, z1, R.Cx.env(x), 0n, e2 => j => @+pos3: {D.Tpl.pos(entry.code(d), R.Cx.env(x), Fl.Val.con{v2, e2}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, entry.code(d), x, n, Fl.Val.con{v2, e2}, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t1, Fl.Val.con{v2, e2}, fs}), dr2, tr2, lr2, +w3 => r2 => +s => z2 => dw => dq => ts2 => tq => lq => (+t11 = Te.con.con(v2, w3); Mv.none.use(r2, z2, R.Cx.env(x), e2 => j => (-t17 = Te.con.con2(v2, w3, e2); @+pos3: {D.Tpl.pos(entry.code(d), R.Cx.env(x), t17, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+pl2: N.Place(D.Fit.terms{}, entry.code(d), x, n, t17, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t1, t17, fs})), dq, tq, lq, pos3 => pl2 => (+t7 = own.runs([False{}, False{}], t5, k, p, x, n, t11, fs, kf, own2, be2, pl2, [t18, Fl.Atom.loc{1n}], {==}); num.runs(t, 0n, Fl.Code.num{u, Fl.Atom.loc{1n}, t9, t4}, t4, p, x, n, N.Rank.of(f0(k), entry.code(d)), t11, fs, v2, {==}, (%ty2 : {Fl.Val.is_term(v2) == _ : Bool}; V.val.term(R.Cx.env(x), v2, y2, dv2)), By.bool.of(Fl.Val.is_num(t, v2), b4 => N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{pick(b4, Fl.Code.num{u, Fl.Atom.loc{1n}, t9, t4}, t4), t11, fs}), q1 => num.runs(u, 1n, t9, t4, p, x, n, N.Rank.of(f0(k), entry.code(d)), t11, fs, w3, {==}, (%ts2 : {Fl.Val.is_term(w3) == _ : Bool}; V.val.term(R.Cx.env(x), w3, s, dw)), {\{True: q22 => num.use(t, v2, y2, R.Cx.env(x), v12 => y12 => (-t15 = Ta.zip([False{}, False{}], Te2.con.con(y12, s)); @+pos22: {D.Tpl.pos(entry.code(d), R.Cx.env(x), Te.con.con(v12, w3), kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g22: {Cd.Step.call(t12, t15, kf) == Cd.Step.next{Cd.State{t5, Sy.one(t15), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t9, Te.con.con(v12, w3), fs})), dv2, q1, a2 => o12 => pos22 => g22 => num.use(u, w3, s, R.Cx.env(x), w1 => s1 => (-t13: Fl.Val = Fl.Val.con{Fl.Number.val(a2), Fl.Val.con{w1, Fl.Val.nil{}}}; (-t10 = Ta.zip([False{}, False{}], Cd.Val.con{D.K.num(a2), Cd.Val.con{s1, Cd.Val.nil{}}}); @+pos22: {D.Tpl.pos(entry.code(d), R.Cx.env(x), t13, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @+g22: {Cd.Step.call(t12, t10, kf) == Cd.Step.next{Cd.State{t5, Sy.one(t10), kf}} : Cd.Step} -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t9, t13, fs}))), dw, q22, b22 => o22 => pos22 => g22 => yes.runs(z, [t, u], [a2, b22], 2n, k, p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.Val.con{Fl.Number.val(a2), Te2.con.val(b22)}, fs, kf, a2, b22, Ar.arith(t16, k, i, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi), Fc.Arith{[t, u], z}, ha2, [a2, b22], K1.and.i(Nt.Num.is_eq(Nt.Num.of(a2), t), Bool.and(Nt.Num.is_eq(Nt.Num.of(b22), u), True{}), o12, K1.and.i(Nt.Num.is_eq(Nt.Num.of(b22), u), True{}, o22, {==})), kf), {==}, call.at([False{}, False{}], t5, k, x, n, Fl.Val.con{Fl.Number.val(a2), Te2.con.val(b22)}, D.con.num(a2, b22), kf, pos22, Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(a2)), D.Val.den(R.Cx.env(x), Te2.con.val(b22)), D.K.num(a2), Cd.Val.con{D.K.num(b22), Cd.Val.nil{}}, V.val.number(R.Cx.env(x), a2), Sy.con.mk(D.Val.den(R.Cx.env(x), Fl.Number.val(b22)), D.Val.den(R.Cx.env(x), Fl.Val.nil{}), D.K.num(b22), Cd.Val.nil{}, V.val.number(R.Cx.env(x), b22), {==})), Unit{}, K1.and.i(Ks.Val.is_term(D.K.num(a2)), Ks.Val.are_terms(Cd.Val.con{D.K.num(b22), Cd.Val.nil{}}), Md.num.term(R.Cx.env(x), a2), K1.and.i(Ks.Val.is_term(D.K.num(b22)), True{}, Md.num.term(R.Cx.env(x), b22), {==})), g22), ({==}, {==}), w22 => ({==}, {==}), w22 => {==}, w22 => u22 => {==}, w22 => u22 => {==}, w22 => u22 => t22 => {==}, be2))(pos22, g22))(pos3, def.call(d, R.Cx.env(x), k, Ta.zip([False{}, False{}], Te2.con.con(y2, s)), kf, (%g : {Cd.Def.find(D.Env.defs(_), k) == Some{d} : Maybe<&2, Cd.Def>}; hd), False{}, [False{}], na)); \{False: q22 => t7; \{}}} : @b3: Bool -> @q22: {Fl.Val.is_num(u, w3) == b3 : Bool} -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{pick(b3, t9, t4), t11, fs})}(Fl.Val.is_num(u, w3), {==})), q1 => t7)))))))(pos3, pl2); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @o8: Open([False{}, False{}], t5, x, n, env, fs, kf) -> N.Runs(p, x, n, N.Rank.of(f0(k), entry.code(d)), Fl.State{t1, env, fs})}(open([False{}, False{}], t5, k, x, n, env, fs, kf, mine2, b5))))((%g : W.Own(_, f0(k), entry(i, d)); mine), (%g : W.Own(_, f1(k), entry(i, d)); own), b, (%ds.args(i) : {Fc.Info.args(R.of.book(x, k)) == _ : List<&2, Bool>}; Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), R.of.book(x, k), Some{i}, (%g : {D.Info.of(D.Env.book(_), k) == Some{i} : Maybe<&2, Fc.Info>}; hi))), ha))))
