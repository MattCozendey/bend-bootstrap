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
import ../../Naive/proofs/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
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
import ./run_spec.bend as Pr
import ./run_special.bend as S

# The values of a block, one by one
# ---------------------------------

# there is a first value v, which is y in K, and n more
def first.use(env: Fl.Val, +ys: Cd.Val, +E: D.Env, +n: Nat, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), l: {Fl.Val.length(env) == 1n+n : Nat},
  f: @+v: Fl.Val -> @+rest: Fl.Val -> @+y: Cd.Val -> @+zs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+dr: R.Is(D.Val.den(E, rest), zs) -> @+lr: {Fl.Val.length(rest) == n : Nat} -> G(Fl.Val.con{v, rest}, Cd.Val.con{y, zs})) -> G(env, ys):
  match env:
    case Fl.Val.con{+v, +rest}:
      Sy.con.use(D.Val.den(E, v), D.Val.den(E, rest), z => G(Fl.Val.con{v, rest}, z), ys, d, y => zs => dv => dr => f(v, rest, y, zs, dv, dr, Equal.cong(Nat, Nat, m => Mv.pred(m), 1n+Fl.Val.length(rest), 1n+n, l)))
    case Fl.Val.lab{+r0}:
      Mv.zero.no(G(Fl.Val.lab{r0}, ys), n, l)
    case Fl.Val.rfl{}:
      Mv.zero.no(G(Fl.Val.rfl{}, ys), n, l)
    case Fl.Val.opq{}:
      Mv.zero.no(G(Fl.Val.opq{}, ys), n, l)
    case Fl.Val.tup{+r0, +r1, +r2}:
      Mv.zero.no(G(Fl.Val.tup{r0, r1, r2}, ys), n, l)
    case Fl.Val.ctor{+r0, +r1}:
      Mv.zero.no(G(Fl.Val.ctor{r0, r1}, ys), n, l)
    case Fl.Val.nat{+r0}:
      Mv.zero.no(G(Fl.Val.nat{r0}, ys), n, l)
    case Fl.Val.u32{+r0}:
      Mv.zero.no(G(Fl.Val.u32{r0}, ys), n, l)
    case Fl.Val.word{+r0, +r1}:
      Mv.zero.no(G(Fl.Val.word{r0, r1}, ys), n, l)
    case Fl.Val.odd{+r0}:
      Mv.zero.no(G(Fl.Val.odd{r0}, ys), n, l)
    case Fl.Val.fun{+r0, +r1}:
      Mv.zero.no(G(Fl.Val.fun{r0, r1}, ys), n, l)
    case Fl.Val.exp{+r0, +r1}:
      Mv.zero.no(G(Fl.Val.exp{r0, r1}, ys), n, l)
    case Fl.Val.nil{}:
      Mv.zero.no(G(Fl.Val.nil{}, ys), n, l)

def fit.nil(zs: Cd.Val, h: R.True(D.Vals.fit.of(Nil{}, zs))) -> {Cd.Val.nil{} == zs : Cd.Val}:
  match zs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{+r0}:
      K.ff({Cd.Val.nil{} == Cd.Val.lab{r0} : Cd.Val}, h)
    case Cd.Val.rfl{}:
      K.ff({Cd.Val.nil{} == Cd.Val.rfl{} : Cd.Val}, h)
    case Cd.Val.opq{}:
      K.ff({Cd.Val.nil{} == Cd.Val.opq{} : Cd.Val}, h)
    case Cd.Val.tup{+r0, +r1, +r2}:
      K.ff({Cd.Val.nil{} == Cd.Val.tup{r0, r1, r2} : Cd.Val}, h)
    case Cd.Val.fun{+r0, +r1, +r2}:
      K.ff({Cd.Val.nil{} == Cd.Val.fun{r0, r1, r2} : Cd.Val}, h)
    case Cd.Val.exp{+r0, +r1}:
      K.ff({Cd.Val.nil{} == Cd.Val.exp{r0, r1} : Cd.Val}, h)
    case Cd.Val.pap{+r0, +r1, +r2}:
      K.ff({Cd.Val.nil{} == Cd.Val.pap{r0, r1, r2} : Cd.Val}, h)
    case Cd.Val.con{+r0, +r1}:
      K.ff({Cd.Val.nil{} == Cd.Val.con{r0, r1} : Cd.Val}, h)

# there is one value v, and it is a list xs with a value
def one.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), +t: R.True(D.Vals.fit.of([1n], ys)), l: {Fl.Val.length(env) == 1n : Nat},
  f: @+v: Fl.Val -> @+xs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), xs) -> @+lg: R.True(D.Val.is_long(1n, xs)) -> G(Fl.Val.con{v, Fl.Val.nil{}}, Cd.Val.con{xs, Cd.Val.nil{}})) -> G(env, ys):
  first.use(env, ys, E, 0n, e => w => @+t: R.True(D.Vals.fit.of([1n], w)) -> G(e, w), d, l, v => rest => xs => zs => dv => dr => lr => t =>
    Mv.none.use(rest, zs, E, e => w => G(Fl.Val.con{v, e}, Cd.Val.con{xs, w}), dr, (%fit.nil(zs, K.and.r(D.Val.fits(1n, xs), D.Vals.fit.of(Nil{}, zs), t)) : R.True(Ks.Val.are_terms(_)); {==}), lr, f(v, xs, dv, K.and.l(D.Val.fits(1n, xs), D.Vals.fit.of(Nil{}, zs), t))))(t)

# there are two: v, the value y of a term, and a, a list xs with a value
def two.use(+env: Fl.Val, +ys: Cd.Val, +E: D.Env, -G: Fl.Val -> Cd.Val -> Type, d: R.Is(D.Val.den(E, env), ys), +t: R.True(D.Vals.fit.of([0n, 1n], ys)), l: {Fl.Val.length(env) == 2n : Nat},
  f: @+v: Fl.Val -> @+a: Fl.Val -> @+y: Cd.Val -> @+xs: Cd.Val -> @+dv: R.Is(D.Val.den(E, v), y) -> @+da: R.Is(D.Val.den(E, a), xs) -> @+ty: R.True(Ks.Val.is_term(y)) -> @+lg: R.True(D.Val.is_long(1n, xs)) ->
    G(Fl.Val.con{v, Fl.Val.con{a, Fl.Val.nil{}}}, Cd.Val.con{y, Cd.Val.con{xs, Cd.Val.nil{}}})) -> G(env, ys):
  first.use(env, ys, E, 1n, e => w => @+t: R.True(D.Vals.fit.of([0n, 1n], w)) -> G(e, w), d, l, v => rest => y => zs => dv => dr => lr => t =>
    one.use(rest, zs, E, e => w => G(Fl.Val.con{v, e}, Cd.Val.con{y, w}), dr, K.and.r(D.Val.fits(0n, y), D.Vals.fit.of([1n], zs), t), lr,
      a => xs => da => lg => f(v, a, y, xs, dv, da, K.and.l(D.Val.fits(0n, y), D.Vals.fit.of([1n], zs), t), lg)))(t)

# The block tree(k,0)
# -------------------

# what E says of one block
def One(-E: D.Env, -f: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -g: Bool) -> Data:
  R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, f) == l : D.Fit}, {N.Fn.gives(E, f) == g : Bool})

def Zero.tpl(+c: Cd.Code) -> Dr.Tpl:
  Ps.Way.tpl(Fl.Way.run{}, c, [Ps.Lv.args()])

def Joined.tpl(+c: Cd.Code) -> Dr.Tpl:
  Ps.Way.tpl(Fl.Way.frame{}, c, Nil{})

def Zero(-E: D.Env, +k: List<&2, Word(8n)>, +c: Cd.Code) -> Data:
  One(E, Nt.Fn.tree(k), Zero.tpl(c), D.Fit.of{False{}, [1n]}, False{})

def zero.of(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: S.Fun.tree(E, k, dead, c)) -> Zero(E, k, c):
  (a, _) = h
  a

def joined.of(-E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, h: S.Fun.tree(E, k, dead, c)) -> One(E, Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c), D.Fit.of{True{}, Nil{}}, False{}):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (a, _) = h3
  a

# one value, the list j of K
def list(+j: Cd.Val) -> Cd.Val:
  Cd.Val.con{j, Cd.Val.nil{}}

# where K has the list j of all arguments
def At.code(-x: R.Cx, -n: Nat, -c: Cd.Code, -j: Cd.Val, -kf: List<&2, Cd.Frame>) -> Data:
  {R.Cx.at(x, n) == Cd.Step.next{Cd.State{c, Cd.Val.con{j, Cd.Val.nil{}}, kf}} : Cd.Step}

def zero.pos(+c: Cd.Code, +E: D.Env, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, v), j), lg: R.True(D.Val.is_long(1n, j))) ->
  {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, Zero.tpl(c), E, Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}:
  +b = {Dr.Body.go{c, [Dr.Sym.nam{0n}], Nil{}, 1n} : Dr.Body}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, v), Some{j}, d) :
    {D.Tpl.pos.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), D.Fit.of{False{}, [1n]}, b, Dr.Tab.args(1n), D.Env.defs(E), Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, D.Val.is_long(1n, j), True{}, lg) :
    {D.Step.when(Bool.and(Bool.and(_, True{}), D.Tab.fits(False{}, Dr.Tab.args(1n), Fl.Val.con{v, Fl.Val.nil{}})), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(1n), D.Rho.of(list(j))), kf)) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}
  {==}

def zero.words(+c: Cd.Code, +E: D.Env, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, v), j)) -> {D.Tpl.words(Zero.tpl(c), E, Fl.Val.con{v, Fl.Val.nil{}}, kf) == R.Gives(list(j), kf) : Nat}:
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, v), Some{j}, d) :
    {D.Tpl.words.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), Fl.Way.run{}, Dr.Body.go{c, [Dr.Sym.nam{0n}], Nil{}, 1n}, Dr.Tab.args(1n), D.Env.defs(E), kf) == R.Gives(list(j), kf) : Nat}
  {==}

def list.den(+E: D.Env, +v: Fl.Val, +j: Cd.Val, d: R.Is(D.Val.den(E, v), j)) -> R.Is(D.Val.den(E, Fl.Val.con{v, Fl.Val.nil{}}), list(j)):
  Sy.con.mk(D.Val.den(E, v), Some{Cd.Val.nil{}}, j, Cd.Val.nil{}, d, {==})

# it starts right with the value v, which is this list
def zero.place(+c: Cd.Code, +x: R.Cx, +n: Nat, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, +d: R.Is(D.Val.den(R.Cx.env(x), v), j), lg: R.True(D.Val.is_long(1n, j)), e: At.code(x, n, c, j, kf), +h: R.Held(x, n, 4n, R.Gives(list(j), kf))) ->
  N.Place(D.Fit.of{False{}, [1n]}, Zero.tpl(c), x, n, Fl.Val.con{v, Fl.Val.nil{}}, kf):
  ((%Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, list(j), kf}}, e) : {D.Tpl.pos.if(D.Fit.of{False{}, [1n]}, Zero.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{_} : Maybe<&2, Cd.Step>}; zero.pos(c, R.Cx.env(x), v, j, kf, d, lg)),
    ((%Equal.sym(Nat, D.Tpl.words(Zero.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf), R.Gives(list(j), kf), zero.words(c, R.Cx.env(x), v, j, kf, d)) : R.Held(x, n, 4n, _); h),
      (list(j), (list.den(R.Cx.env(x), v, j, d), Rk.held.more(x, n, 4n, 5n, R.Gives(list(j), kf), {==}, h)))))

# LEMMA: a block of the rank q ends right with a jump to tree(k,0), if K is at this place
# since the start of the block. a: where the list is
def tree.end(+k: List<&2, Word(8n)>, +c: Cd.Code, -p: Fs.Prog, +x: R.Cx, +n: Nat, +q: Nat, +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +v: Fl.Val, +j: Cd.Val, t: Zero(R.Cx.env(x), k, c), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  +d: R.Is(D.Val.den(R.Cx.env(x), v), j), +lg: R.True(D.Val.is_long(1n, j)), +e: At.code(x, n, c, j, kf), +h: R.Held(x, n, 4n, R.Gives(list(j), kf)), r: R.True(Nat.is_lt(0n, q)), at: {Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}) ->
  N.Runs(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [a]}, env, fs}):
  (spec, t1) = t
  (gets, gives) = t1
  Rk.end(p, x, n, q, Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [a]}, env, fs}, (Fl.Val.con{v, Fl.Val.nil{}}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, at) : {Fl.Atom.vals.con(_, Some{Fl.Val.nil{}}) == Some{Fl.Val.con{v, Fl.Val.nil{}}} : Maybe<&2, Fl.Val>}; {==}),
    (Zero.tpl(c), (n, (kf, ({==}, (Ma.later.same(n, q, 0n, r), (spec, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), Nt.Fn.tree(k)), False{}, gives) : N.Below(R.Cx.env(x), _, fs, kf); b),
      ((%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), Nt.Fn.tree(k)), D.Fit.of{False{}, [1n]}, gets) : N.Place(_, Zero.tpl(c), x, n, Fl.Val.con{v, Fl.Val.nil{}}, kf); zero.place(c, x, n, v, j, kf, d, lg, e, h)), Unit{})))))))))))

# The block tree(k,3)
# -------------------

def joined.pos(+c: Cd.Code, +E: D.Env, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, v), j), lg: R.True(D.Val.is_long(1n, j))) ->
  {D.Tpl.pos.if(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), E, Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}:
  +b = {Dr.Body.frs{[Dr.Fr{c, Nil{}, Dr.Mark.one{}}]} : Dr.Body}
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, v), Some{j}, d) :
    {D.Tpl.pos.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), D.Fit.of{False{}, [1n]}, b, Dr.Tab.args(1n), D.Env.defs(E), Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}
  %Equal.sym(Bool, D.Val.is_long(1n, j), True{}, lg) :
    {D.Step.when(Bool.and(Bool.and(_, True{}), D.Tab.fits(False{}, Dr.Tab.args(1n), Fl.Val.con{v, Fl.Val.nil{}})), u => D.Body.pos(b, D.Env.defs(E), D.Tab.eval(D.Env.defs(E), Dr.Tab.args(1n), D.Rho.of(list(j))), kf)) == Some{Cd.Step.next{Cd.State{c, list(j), kf}}} : Maybe<&2, Cd.Step>}
  {==}

def joined.words(+c: Cd.Code, +E: D.Env, +v: Fl.Val, +j: Cd.Val, +kf: List<&2, Cd.Frame>, d: R.Is(D.Val.den(E, v), j)) -> {D.Tpl.words(Joined.tpl(c), E, Fl.Val.con{v, Fl.Val.nil{}}, kf) == Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)) : Nat}:
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, v), Some{j}, d) :
    {D.Tpl.words.of(Cd.Atom.vals.con(_, Some{Cd.Val.nil{}}), Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{c, Nil{}, Dr.Mark.one{}}]}, Dr.Tab.args(1n), D.Env.defs(E), kf) == Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)) : Nat}
  {==}

def list.le(+j: Cd.Val, +kf: List<&2, Cd.Frame>) -> Ki.Le(R.Gives(list(j), kf), Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf))):
  Li.lin([Wo.all(list(j)), Wo.one(j), Sp.Frames.words(kf)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}}, {==}, (Wo.all.one(j), {==}))

# it gets the value v, which is the list j
def joined.run(+k: List<&2, Word(8n)>, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, t: Zero(R.Cx.env(x), k, c), b: N.Below(R.Cx.env(x), False{}, fs, kf), +v: Fl.Val, +j: Cd.Val, +d: R.Is(D.Val.den(R.Cx.env(x), v), j), +lg: R.True(D.Val.is_long(1n, j)),
  at: {D.Tpl.pos.if(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, h: R.Held(x, n, 4n, D.Tpl.words(Joined.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf))) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, Fl.Val.con{v, Fl.Val.nil{}}, fs}):
  tree.end(k, c, p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.Val.con{v, Fl.Val.nil{}}, Fl.Atom.loc{0n}, fs, kf, v, j, t, b, d, lg,
    Ki.some.inj(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{c, list(j), kf}}, Equal.trans(Maybe<&2, Cd.Step>, Some{R.Cx.at(x, n)}, D.Tpl.pos.if(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf), Some{Cd.Step.next{Cd.State{c, list(j), kf}}},
      Equal.sym(Maybe<&2, Cd.Step>, D.Tpl.pos.if(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), R.Cx.env(x), Fl.Val.con{v, Fl.Val.nil{}}, kf), Some{R.Cx.at(x, n)}, at), joined.pos(c, R.Cx.env(x), v, j, kf, d, lg))),
    Rk.held.le(x, n, 4n, R.Gives(list(j), kf), Nat.add(Wo.one(j), 2n+Sp.Frames.words(kf)), list.le(j, kf), (%joined.words(c, R.Cx.env(x), v, j, kf, d) : R.Held(x, n, 4n, _); h)), {==}, {==})

def joined.fits(+k: List<&2, Word(8n)>, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +t: Zero(R.Cx.env(x), k, c), +b: N.Below(R.Cx.env(x), False{}, fs, kf), pl: N.Place(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), x, n, env, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, env, fs}):
  (+at, p1) = pl
  (h, p2) = p1
  (+ys, p3) = p2
  (+d, _) = p3
  +f = {Pl.fits(Joined.tpl(c), D.Fit.of{True{}, Nil{}}, R.Cx.env(x), env, kf, ys, R.Cx.at(x, n), d, at) : R.P2(R.True(D.Vals.fit.of([1n], ys)), {Fl.Val.length(env) == 1n : Nat})}
  one.use(env, ys, R.Cx.env(x), e => w => @at: {D.Tpl.pos.if(D.Fit.of{True{}, Nil{}}, Joined.tpl(c), R.Cx.env(x), e, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>} -> @h: R.Held(x, n, 4n, D.Tpl.words(Joined.tpl(c), R.Cx.env(x), e, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, e, fs}), d, Ki.fst(R.True(D.Vals.fit.of([1n], ys)), {Fl.Val.length(env) == 1n : Nat}, f), Ki.snd(R.True(D.Vals.fit.of([1n], ys)), {Fl.Val.length(env) == 1n : Nat}, f),
    v => j => dv => lg => at => h => joined.run(k, c, p, x, n, fs, kf, t, b, v, j, dv, lg, at, h))(at, h)

def joined.open(+k: List<&2, Word(8n)>, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, t: Zero(R.Cx.env(x), k, c), o: One(R.Cx.env(x), Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c), D.Fit.of{True{}, Nil{}}, False{}),
  bl: N.Below(R.Cx.env(x), N.Fn.gives(R.Cx.env(x), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), fs, kf), pl: N.Place(D.Fn.gets(R.Cx.env(x), Nt.Fn.def{Nt.Side.tree{}, k, 3n}), Joined.tpl(c), x, n, env, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, env, fs}):
  (_, o1) = o
  (gets, gives) = o1
  joined.fits(k, c, p, x, n, env, fs, kf, t, (%gives : N.Below(R.Cx.env(x), _, fs, kf); bl), (%gets : N.Place(_, Joined.tpl(c), x, n, env, kf); pl))

def joined.begins(+E: D.Env, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd.Code, +p: Fs.Prog, +x: R.Cx, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, e: {R.Cx.env(x) == E : D.Env}, tree: S.Fun.tree(E, k, dead, c), b: N.Begins(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c), x, n, env, fs, kf)) -> N.Runs(p, x, n, N.Rank.of(Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Joined.tpl(c)), Fl.State{Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}, env, fs}):
  (_, b1) = b
  (bl, b2) = b1
  (pl, _) = b2
  +t = {(%Equal.sym(D.Env, R.Cx.env(x), E, e) : S.Fun.tree(_, k, dead, c); tree) : S.Fun.tree(R.Cx.env(x), k, dead, c)}
  joined.open(k, c, p, x, n, env, fs, kf, zero.of(R.Cx.env(x), k, dead, c, t), joined.of(R.Cx.env(x), k, dead, c, t), bl, pl)

def S.joined.right(E, k, dead, c, fun, tree, p):
  x => n => env => fs => kf => e => b => real => joined.begins(E, k, dead, c, p, x, n, env, fs, kf, e, tree, b)
