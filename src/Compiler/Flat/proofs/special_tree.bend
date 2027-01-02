# flat: the code of a function gets the list of all arguments
# ==========================================================
#
# The blocks that Flat writes itself end with a jump to tree(k,0), at the place of K where
# they started: K is at the code of k, with the list of all arguments. Law joined.right:
# tree(k,3) gets this list from Rt.unspill, and gives it on.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../../Shared/proofs/lin.bend as L
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Rk
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/call_words.bend as Wo
import ../../Drive/proofs/step_place.bend as Pl
import ../../Drive/proofs/made_vals.bend as Mv
import ../../Drive/proofs/made_arith.bend as Ma
import ./specs.bend as Ps
import ./run_special.bend as S
import ../../../Shared/proofs/kit.bend as K1
import ../../Select/proofs/terms.bend as Te
import ../../Drive/proofs/terms.bend as Te2
import ./terms.bend as Te3

# The values of a block, one by one
# ---------------------------------

# there is a first value v, which is y in K, and n more
def first.use(env: Fl.Val, +ys: Cd.Val, +E: D.Env, +n: Nat, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), l: {Fl.Val.length(env) == 1n+n : Nat},
  f: @+v: Fl.Val -> @+rest: Fl.Val -> @+y: Cd.Val -> @+zs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+dr: R.Is(D.Val.den(E, rest), zs) -> @+lr: {Fl.Val.length(rest) == n : Nat} -> G(Fl.Val.con{v, rest}, Cd.Val.con{y, zs})) -> G(env, ys):
  match env:
    case Fl.Val.con{+v, +rest}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, rest), z => G(env, z), ys, d, y => zs => dv => dr => f(v, rest, y, zs, dv, dr, (%l : {K1.pred(1n+Fl.Val.length(rest)) == K1.pred(_) : Nat}; {==})))
    case Fl.Val.lab{+r0}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.rfl{}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.opq{}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.tup{+r0, +r1, +r2}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.ctor{+r0, +r1}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.nat{+r0}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.u32{+r0}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.word{+r0, +r1}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.odd{+r0}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.fun{+r0, +r1}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.exp{+r0, +r1}:
      K1.zero.succ(G(env, ys), n, l)
    case Fl.Val.nil{}:
      K1.zero.succ(G(env, ys), n, l)

def fit.nil(zs: Cd.Val, h: K1.Yes(D.Vals.fit.of(Nil{}, zs))) -> {Cd.Val.nil{} == zs : Cd.Val}:
  match zs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.rfl{}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.opq{}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.tup{_, _, _}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.fun{_, _, _}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.exp{_, _}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.pap{_, _, _}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)
    case Cd.Val.con{_, _}:
      K1.ff({Cd.Val.nil{} == zs : Cd.Val}, h)

# there is one value v, and it is a list xs with a value
def one.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(D.Vals.fit.of([1n], ys)), l: {Fl.Val.length(env) == 1n : Nat},
  f: @+v: Fl.Val -> @+xs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), xs) -> @+lg: K1.Yes(D.Val.is_long(1n, xs)) -> G(Fl.Val.con{v, Fl.Val.nil{}}, Cd.Val.con{xs, Cd.Val.nil{}})) -> G(env, ys):
  first.use(env, ys, E, 0n, e => w => @+t: K1.Yes(D.Vals.fit.of([1n], w)) -> G(e, w), d, l, v => rest => xs => zs => dv => dr => lr => t =>
    Mv.none.use(rest, zs, E, e => w => G(Fl.Val.con{v, e}, Cd.Val.con{xs, w}), dr, (%fit.nil(zs, K1.and.r(D.Val.fits(1n, xs), D.Vals.fit.of(Nil{}, zs), t)) : K1.Yes(Ks.Val.are_terms(_)); {==}), lr, f(v, xs, dv, K1.and.l(D.Val.fits(1n, xs), D.Vals.fit.of(Nil{}, zs), t))))(t)

# there are two: v, the value y of a term, and a, a list xs with a value
def two.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), +t: K1.Yes(D.Vals.fit.of([0n, 1n], ys)), l: {Fl.Val.length(env) == 2n : Nat},
  f: @+v: Fl.Val -> @+a: Fl.Val -> @+y: Cd.Val -> @+xs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+da: R.Is(D.Val.den(E, a), xs) -> @+ty: K1.Yes(Ks.Val.is_term(y)) -> @+lg: K1.Yes(D.Val.is_long(1n, xs)) ->
    G(Te.con.con(v, a), Te2.con.con(y, xs))) -> G(env, ys):
  first.use(env, ys, E, 1n, e => w => @+t: K1.Yes(D.Vals.fit.of([0n, 1n], w)) -> G(e, w), d, l, v => rest => y => zs => dv => dr => lr => t =>
    one.use(rest, zs, E, e => w => G(Fl.Val.con{v, e}, Cd.Val.con{y, w}), dr, K1.and.r(D.Val.fits(0n, y), D.Vals.fit.of([1n], zs), t), lr,
      a => xs => da => lg => f(v, a, y, xs, dv, da, K1.and.l(D.Val.fits(0n, y), D.Vals.fit.of([1n], zs), t), lg)))(t)

# The block tree(k,0)
# -------------------

# what E says of one block
def One(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  K1.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == l : D.Fit}, {N.Fn.gives(E, f) == g : Bool})

def Zero.tpl(+c: Cd.Code) -> Dr.Tpl:
  Ps.Way.tpl(Fl.Way.run{}, c, [Ps.Lv.args()])

def Joined.tpl(+c: Cd.Code) -> Dr.Tpl:
  Ps.Way.tpl(Fl.Way.frame{}, c, Nil{})

def Zero(-E: D.Env, +k: List<&2, Word(8n)>, +c: Cd.Code) -> Data:
  One(E, Nt.Fn.tree(k), Zero.tpl(c), D.Fit.of{False{}, [1n]}, False{})

def zero.of(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: S.Fun.tree(E, k, dead, c)) -> Zero(E, k, c):
  (a, _) = h
  a

# one value, the list j of K
def list(+j: Cd.Val) -> Cd.Val:
  Cd.Val.con{j, Cd.Val.nil{}}

# where K has the list j of all arguments
def At.code(-x: R.Cx, -n: Nat, -c: Cd.Code, -j: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Cd.Val.con{j, Cd.Val.nil{}}, kf}} : Cd.Step}

def list.den(+E: D.Env, +v: Fl.Val, +j: Cd.Val, d: R.Is(D.Val.den(E, v), j)) -> R.Is(D.Val.den(E, Fl.Val.con{v, Fl.Val.nil{}}), list(j)):
  Sy.con.mk(D.Val.den(E, v), Some{Cd.Val.nil{}}, j, Cd.Val.nil{}, d, {==})

# it starts right with the value v, which is this list
def zero.place(+c: Cd.Code, +x: R.Cx, +n: Nat, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, +d: R.is.den(x, v, j), lg: K1.Yes(D.Val.is_long(1n, j)), e: At.code(x, n, c, j, kf), +h: R.Held(x, n, 4n, R.Gives(list(j), kf))) ->
  N.Place(D.Fit.of{False{}, [1n]}, Zero.tpl(c), x, n, Fl.Val.con{v, Fl.Val.nil{}}, kf):
  -t4 = Dr.Tab.args(1n)
  -t3: Cd.Step = Cd.Step.next{Cd.State{c, list(j), kf}}
  -t2 = D.Env.defs(R.Cx.env(x))
  -t1: Fl.Val = Fl.Val.con{v, Fl.Val.nil{}}
  ((%Equal.sym(Cd.Step, R.Cx.at(x, n), t3, e) : {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, Zero.tpl(c), R.Cx.env(x), t1, kf) == Some{_} : Maybe<&2, Cd.Step>}; (+b = {Dr.Body.go{c, [Dr.Sym.nam{0n}], Nil{}, 1n} : Dr.Body}; %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), v), Some{j}, d) : {D.Tpl.pos.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), D.Fit.of{False{}, [1n]}, b, t4, t2, t1, kf) == Some{t3} : Maybe<&2, Cd.Step>}; %Equal.sym(Bool, D.Val.is_long(1n, j), True{}, lg) : {D.Step.when(Bool.and(Bool.and(_, True{}), D.Tab.fits(False{}, t4, t1)), u => D.Body.pos(b, t2, D.Tab.eval(t2, t4, D.Rho.of(list(j))), kf)) == Some{t3} : Maybe<&2, Cd.Step>}; {==})),
    ((%Equal.sym(Nat, D.Tpl.words(Zero.tpl(c), R.Cx.env(x), t1, kf), R.Gives(list(j), kf), (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), v), Some{j}, d) : {D.Tpl.words.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), Fl.Way.run{}, Dr.Body.go{c, [Dr.Sym.nam{0n}], Nil{}, 1n}, t4, t2, kf) == R.Gives(list(j), kf) : Nat}; {==})) : R.Held(x, n, 4n, _); h),
      (list(j), (list.den(R.Cx.env(x), v, j, d), Rk.held.more(x, n, 4n, 5n, R.Gives(list(j), kf), {==}, h)))))

# LEMMA: a block of the rank q ends right with a jump to tree(k,0), if K is at this place
# since the start of the block. a: where the list is
def tree.end(+k: List<&2, Word(8n)>, +c: Cd.Code, -p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +v: Fl.Val, +j: Cd.Val, t: Zero(R.Cx.env(x), k, c), b: N.Below.env(x, fs, kf),
  +d: R.is.den(x, v, j), +lg: K1.Yes(D.Val.is_long(1n, j)), +e: At.code(x, n, c, j, kf), +h: R.Held(x, n, 4n, R.Gives(list(j), kf)), r: K1.Yes(Nat.is_lt(0n, q)), at: {Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}) ->
  N.Runs(p, x, n, q, Fl.State{Te3.jump.tree(k, a), env, fs}):
  (spec, t1) = t
  (gets, gives) = t1
  +t2: Fl.Val = Fl.Val.con{v, Fl.Val.nil{}}
  Rk.end(p, x, n, q, Fl.State{Te3.jump.tree(k, a), env, fs}, (t2, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, at) : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{t2} : Maybe<&2, Fl.Val>}; {==}),
    (Zero.tpl(c), (n, (kf, ({==}, (Ma.later.same(n, q, 0n, r), (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), Nt.Fn.tree(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); b),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Nt.Fn.tree(k)), D.Fit.of{False{}, [1n]}, gets) : N.Place(_, Zero.tpl(c), x, n, t2, kf); zero.place(c, x, n, v, j, kf, d, lg, e, h)), Unit{})))))))))))

def list.le(+j: Cd.Val, +kf: List<&2, Cd.Frame>) -> Ki.Le(R.Gives(list(j), kf), Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf))):
  L.le([Wo.all(list(j)), Wo.one(j), Sp.Frames.words(kf)], [L.f.V7()], L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.P{L.C{2n}, L.V{2n}}}, (Wo.all.one(j), {==}))

def joined.begins(+E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, e: {R.Cx.env(x) == E : D.Env}, tree: S.Fun.tree(E, k, dead, c), b: N.Begins(Te3.def.tree(k), Joined.tpl(c), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(Te3.def.tree(k), Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, env, fs}):
  (_, b1) = b
  (bl, b2) = b1
  (pl, _) = b2
  -t9 = Dr.Tab.args(1n)
  +t8 = Te3.def.tree(k)
  +t7: D.Fit = D.Fit.of{True{}, Nil{}}
  -t5 = D.Env.defs(R.Cx.env(x))
  -t3 = One(R.Cx.env(x), t8, Joined.tpl(c), t7, False{})
  -t1 = N.Runs(p, x, n, N.Rank.of(t8, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, env, fs})
  +t = {(%Equal.sym(D.Env, R.Cx.env(x), E, e) : S.Fun.tree(_, k, dead, c); tree) : S.Fun.tree(R.Cx.env(x), k, dead, c)}
  {\{Tuple: _ => \{Tuple: gets => gives => {\{Tuple: +at => \{Tuple: h => \{Tuple: +ys => (-t6 = K1.Yes(D.Vals.fit.of([1n], ys)); \{Tuple: +d => _ => (+f = {Pl.fits(Joined.tpl(c), t7, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at) : K1.P2(t6, {Fl.Val.length(env) == 1n : Nat})}; one.use(env, ys, R.Cx.env(x), e2 => w => @at: {D.Tpl.pos.if(t7, Joined.tpl(c), R.Cx.env(x), e2, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @h: R.Held(x, n, 4n, D.Tpl.words(Joined.tpl(c), R.Cx.env(x), e2, kf)) -> N.Runs(p, x, n, N.Rank.of(t8, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, e2, fs}), d, K1.p2.fst(t6, {Fl.Val.length(env) == 1n : Nat}, f), K1.p2.snd(t6, {Fl.Val.length(env) == 1n : Nat}, f), +v => +j => +dv => +lg => at => h => (+t4: Fl.Val = Fl.Val.con{v, Fl.Val.nil{}}; (-t2: Cd.Step = Cd.Step.next{Cd.State{c, list(j), kf}}; tree.end(k, c, p, x, n, N.Rank.of(t8, Joined.tpl(c)), t4, Fl.Atom.loc{0n}, fs, kf, v, j, zero.of(R.Cx.env(x), k, dead, c, t), (%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), dv, lg, K1.some.inj(Cd.Step, R.Cx.at(x, n), t2, (%at : {_ == Some{t2} : Maybe<&2, Cd.Step>}; (+b22 = {Dr.Body.frs{[Dr.Fr{c, Nil{}, Dr.Mark.one{}}]} : Dr.Body}; %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), v), Some{j}, dv) : {D.Tpl.pos.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), D.Fit.of{False{}, [1n]}, b22, t9, t5, t4, kf) == Some{t2} : Maybe<&2, Cd.Step>}; %Equal.sym(Bool, D.Val.is_long(1n, j), True{}, lg) : {D.Step.when(Bool.and(Bool.and(_, True{}), D.Tab.fits(False{}, t9, t4)), u => D.Body.pos(b22, t5, D.Tab.eval(t5, t9, D.Rho.of(list(j))), kf)) == Some{t2} : Maybe<&2, Cd.Step>}; {==}))), Rk.held.le(x, n, 4n, R.Gives(list(j), kf), Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)), list.le(j, kf), (%{(%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), v), Some{j}, dv) : {D.Tpl.words.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{c, Nil{}, Dr.Mark.one{}}]}, t9, t5, kf) == Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)) : Nat}; {==}) : {D.Tpl.words(Joined.tpl(c), R.Cx.env(x), t4, kf) == Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)) : Nat}} : R.Held(x, n, 4n, _); h)), {==}, {==}))))(at, h)); \{}}); \{}}; \{}}; \{}} : @pl2: N.Place(t7, Joined.tpl(c), x, n, env, kf) -> t1}((%gets : N.Place(_, Joined.tpl(c), x, n, env, kf); pl)); \{}}; \{}} : @o2: t3 -> t1}({\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: a => _ => a; \{}}; \{}}; \{}}; \{}} : @h4: S.Fun.tree(R.Cx.env(x), k, dead, c) -> t3}(t))

def S.joined.right(E, k, dead, c, fun, tree, p):
  x => n => env => fs => kf => e => b => real => joined.begins(E, k, dead, c, p, x, n, env, fs, kf, e, tree, b)
