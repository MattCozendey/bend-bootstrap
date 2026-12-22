# flat: the atoms of K in a plain block
# =====================================
#
# The block knows what each atom of K is (specs.bend: Atom.lv), and has its value: as one of
# its own values, or as a constant.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/val_spec.bend as V
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as E

# Environments
# ------------

# an environment for some levels has a value for the first one, and some for the others
def con.use(xs: Cd.Val, -l: Ps.Lv, -rest: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: E.Lvs.are(Con{l, rest}, E, env, xs),
  f: @+x: Cd.Val -> @+ys: Cd.Val -> @+a: E.Lv.is(l, E, env, x) -> @+b: E.Lvs.are(rest, E, env, ys) -> G(Cd.Val.con{x, ys})) -> G(xs):
  match xs h:
    case Cd.Val.con{+x, +ys} Tuple{a, b}:
      f(x)(ys)(a)(b)
    case Cd.Val.lab{+k} +h0:
      Empty.absurd(G(Cd.Val.lab{k}), h0)
    case Cd.Val.rfl{} +h0:
      Empty.absurd(G(Cd.Val.rfl{}), h0)
    case Cd.Val.opq{} +h0:
      Empty.absurd(G(Cd.Val.opq{}), h0)
    case Cd.Val.tup{+q, +a, +b} +h0:
      Empty.absurd(G(Cd.Val.tup{q, a, b}), h0)
    case Cd.Val.fun{+d, +f, +vs} +h0:
      Empty.absurd(G(Cd.Val.fun{d, f, vs}), h0)
    case Cd.Val.exp{+f, +vs} +h0:
      Empty.absurd(G(Cd.Val.exp{f, vs}), h0)
    case Cd.Val.pap{+k, +d, +vs} +h0:
      Empty.absurd(G(Cd.Val.pap{k, d, vs}), h0)
    case Cd.Val.nil{} +h0:
      Empty.absurd(G(Cd.Val.nil{}), h0)

def nil.use(xs: Cd.Val, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: E.Lvs.are(Nil{}, E, env, xs), f: G(Cd.Val.nil{})) -> G(xs):
  match xs:
    case Cd.Val.nil{}:
      f
    case Cd.Val.lab{+k}:
      Empty.absurd(G(Cd.Val.lab{k}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(G(Cd.Val.rfl{}), h)
    case Cd.Val.opq{}:
      Empty.absurd(G(Cd.Val.opq{}), h)
    case Cd.Val.tup{+q, +a, +b}:
      Empty.absurd(G(Cd.Val.tup{q, a, b}), h)
    case Cd.Val.fun{+d, +f, +vs}:
      Empty.absurd(G(Cd.Val.fun{d, f, vs}), h)
    case Cd.Val.exp{+f, +vs}:
      Empty.absurd(G(Cd.Val.exp{f, vs}), h)
    case Cd.Val.pap{+k, +d, +vs}:
      Empty.absurd(G(Cd.Val.pap{k, d, vs}), h)
    case Cd.Val.con{+x, +ys}:
      Empty.absurd(G(Cd.Val.con{x, ys}), h)

# Atoms
# -----

# the level l of the block has the shape s, and stands for the value v of K
def Known(-l: Ps.Lv, -s: K.Sh, -v: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, x => R.P3({v == Some{x} : Maybe<&2, Cd.Val>}, {E.Lv.sh(l) == s : K.Sh}, E.Lv.is(l, E, env, x))>

def none.sh(-G: Type, -s: K.Sh, h: {None{} == Some{s} : Maybe<&2, K.Sh>}) -> G:
  Ki.none.some(K.Sh, G, s, h)

def level.known(ls: List<&2, Ps.Lv>, i: Nat, +xs: Cd.Val, -E: D.Env, -env: Fl.Val, +s: K.Sh, h: E.Lvs.are(ls, E, env, xs), +e: {K.Shs.at(E.Lvs.shs(ls), i) == Some{s} : Maybe<&2, K.Sh>}) -> Known(Ps.Lvs.at(ls, i), s, Cd.Val.at(xs, i), E, env):
  match ls i:
    case Nil{} +i0:
      none.sh(Known(Ps.Lvs.at(Nil{}, i0), s, Cd.Val.at(xs, i0), E, env), s, e)
    case Con{+l, +rest} 0n:
      con.use(xs, l, rest, E, env, z => Known(l, s, Cd.Val.at(z, 0n), E, env), h, x => ys => a => b => (x, ({==}, (Ki.some.inj(K.Sh, E.Lv.sh(l), s, e), a))))
    case Con{+l, +rest} 1n+(+p):
      con.use(xs, l, rest, E, env, z => Known(Ps.Lvs.at(rest, p), s, Cd.Val.at(z, 1n+p), E, env), h, x => ys => a => b => level.known(rest, p, ys, E, env, s, b, e))

# a function that the book has
def glo.known(d: Maybe<&2, Cd.Def>, -k: List<&2, Word(8n)>, -s: K.Sh, -E: D.Env, -env: Fl.Val, q: {Cd.Def.find(D.Env.defs(E), k) == d : Maybe<&2, Cd.Def>}, e: {K.Sh.when(K.Def.is_fun(d)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(d), E, env):
  match d:
    case Some{Cd.Def.fun{+j, +dead, +c}}:
      (Cd.Val.pap{j, dead, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ((%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{Cd.Def.fun{j, dead, c}}, q) : R.Is(Cd.Val.glo(_), Cd.Val.pap{j, dead, Cd.Val.nil{}}); {==}), {==}))))
    case Some{Cd.Def.run{+j, +c}}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(Some{Cd.Def.run{j, c}}), E, env), s, e)
    case None{}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(None{}), E, env), s, e)

# what K has for the atom a, the block has too
def atom.known(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, +s: K.Sh, h: E.Lvs.are(ls, E, env, xs), +e: {K.Atom.sh(a, D.Env.defs(E), E.Lvs.shs(ls)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Atom.lv(ls, a), s, Cd.Atom.val(D.Env.defs(E), xs, a), E, env):
  match a:
    case Cd.Atom.loc{+i}:
      level.known(ls, i, xs, E, env, s, h, e)
    case Cd.Atom.lab{+k}:
      (Cd.Val.lab{k}, ({==}, (Ki.some.inj(K.Sh, K.Sh.lab{k}, s, e), ({==}, {==}))))
    case Cd.Atom.rfl{}:
      (Cd.Val.rfl{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ({==}, {==}))))
    case Cd.Atom.opq{}:
      (Cd.Val.opq{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), ({==}, {==}))))
    case Cd.Atom.nil{}:
      (Cd.Val.nil{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.nil{}, s, e), ({==}, {==}))))
    case Cd.Atom.glo{+k}:
      glo.known(Cd.Def.find(D.Env.defs(E), k), k, s, E, env, {==}, e)
    case Cd.Atom.bad{}:
      (Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.bad{}, s, e), ({==}, {==}))))

# Lists of atoms
# --------------

# the levels ms of the block have the shapes ss, and stand for the values vs of K
def Knowns(-ms: List<&2, Ps.Lv>, -ss: List<&2, K.Sh>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P3({vs == Some{ys} : Maybe<&2, Cd.Val>}, {E.Lvs.shs(ms) == ss : List<&2, K.Sh>}, E.Lvs.are(ms, E, env, ys))>

def none.shs(-G: Type, -ss: List<&2, K.Sh>, h: {None{} == Some{ss} : Maybe<&2, List<&2, K.Sh>>}) -> G:
  Ki.none.some(List<&2, K.Sh>, G, ss, h)

# a list of shapes has a first one and other ones
def shs.use(m: Maybe<&2, K.Sh>, n: Maybe<&2, List<&2, K.Sh>>, -G: List<&2, K.Sh> -> Type, -ss: List<&2, K.Sh>, h: {K.Shs.con(m, n) == Some{ss} : Maybe<&2, List<&2, K.Sh>>},
  f: @+s: K.Sh -> @+rest: List<&2, K.Sh> -> @+a: {m == Some{s} : Maybe<&2, K.Sh>} -> @+b: {n == Some{rest} : Maybe<&2, List<&2, K.Sh>>} -> G(Con{s, rest})) -> G(ss):
  match m n:
    case Some{+s} Some{+rest}:
      %(Ki.some.inj(List<&2, K.Sh>, Con{s, rest}, ss, h)) : G(_)
      f(s)(rest)({==})({==})
    case Some{_} None{}:
      none.shs(G(ss), ss, h)
    case None{} _:
      none.shs(G(ss), ss, h)

# a known atom before known ones
def knowns.con(+l: Ps.Lv, +ms: List<&2, Ps.Lv>, +s: K.Sh, +ss: List<&2, K.Sh>, -v: Maybe<&2, Cd.Val>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val, h: Known(l, s, v, E, env), g: Knowns(ms, ss, vs, E, env)) ->
  Knowns(Con{l, ms}, Con{s, ss}, Cd.Atom.vals.con(v, vs), E, env):
  match h g:
    case Tuple{+x, Tuple{a, Tuple{b, c}}} Tuple{+ys, Tuple{d, Tuple{e, f}}}:
      (Cd.Val.con{x, ys}, ((%Equal.sym(Maybe<&2, Cd.Val>, v, Some{x}, a) : {Cd.Atom.vals.con(_, vs) == Some{Cd.Val.con{x, ys}} : Maybe<&2, Cd.Val>}; %Equal.sym(Maybe<&2, Cd.Val>, vs, Some{ys}, d) : {Cd.Atom.vals.con(Some{x}, _) == Some{Cd.Val.con{x, ys}} : Maybe<&2, Cd.Val>}; {==}),
        ((%Equal.sym(K.Sh, E.Lv.sh(l), s, b) : {Con{_, E.Lvs.shs(ms)} == Con{s, ss} : List<&2, K.Sh>}; Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, z => Con{s, z}, E.Lvs.shs(ms), ss, e)), (c, f))))

def atoms.known(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, -ss: List<&2, K.Sh>, +h: E.Lvs.are(ls, E, env, xs), e: {K.Atoms.shs(as, D.Env.defs(E), E.Lvs.shs(ls)) == Some{ss} : Maybe<&2, List<&2, K.Sh>>}) ->
  Knowns(Ps.Atoms.lvs(ls, as), ss, Cd.Atom.vals(D.Env.defs(E), xs, as), E, env):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, ({==}, (Ki.some.inj(List<&2, K.Sh>, Nil{}, ss, e), Unit{})))
    case Con{+a, +rest}:
      shs.use(K.Atom.sh(a, D.Env.defs(E), E.Lvs.shs(ls)), K.Atoms.shs(rest, D.Env.defs(E), E.Lvs.shs(ls)), z => Knowns(Ps.Atoms.lvs(ls, Con{a, rest}), z, Cd.Atom.vals(D.Env.defs(E), xs, Con{a, rest}), E, env), ss, e,
        s => zs => p => q => knowns.con(Ps.Atom.lv(ls, a), Ps.Atoms.lvs(ls, rest), s, zs, Cd.Atom.val(D.Env.defs(E), xs, a), Cd.Atom.vals(D.Env.defs(E), xs, rest), E, env, atom.known(a, ls, xs, E, env, s, h, p), atoms.known(rest, ls, xs, E, env, zs, h, q)))

# More values
# -----------

# the levels ls, then the levels ms
def append.shs(ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>) -> {E.Lvs.shs(Ps.Lvs.append(ls, ms)) == K.Shs.append(E.Lvs.shs(ls), E.Lvs.shs(ms)) : List<&2, K.Sh>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, z => Con{E.Lv.sh(l), z}, E.Lvs.shs(Ps.Lvs.append(rest, ms)), K.Shs.append(E.Lvs.shs(rest), E.Lvs.shs(ms)), append.shs(rest, ms))

def append.are(ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>, xs: Cd.Val, +ys: Cd.Val, -E: D.Env, -env: Fl.Val, h: E.Lvs.are(ls, E, env, xs), g: E.Lvs.are(ms, E, env, ys)) -> E.Lvs.are(Ps.Lvs.append(ls, ms), E, env, Cd.Val.append(xs, ys)):
  match ls:
    case Nil{}:
      nil.use(xs, E, env, z => E.Lvs.are(ms, E, env, Cd.Val.append(z, ys)), h, g)
    case Con{+l, +rest}:
      con.use(xs, l, rest, E, env, z => E.Lvs.are(Con{l, Ps.Lvs.append(rest, ms)}, E, env, Cd.Val.append(z, ys)), h, x => zs => a => b => (a, append.are(rest, ms, zs, ys, E, env, b, g)))

def vals.use(m: Maybe<&2, Fl.Val>, -E: D.Env, -x: Cd.Val, -G: Type, h: R.Is(D.Vals.den(m, E), x), f: @+u: Fl.Val -> @+e: {m == Some{u} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, u), x) -> G) -> G:
  match m:
    case Some{+u}:
      f(u)({==})(h)
    case None{}:
      Ki.none.some(Cd.Val, G, x, h)

# the value of the atom a stands for x
def at.val(a: Fl.Atom, +E: D.Env, +env: Fl.Val, +x: Cd.Val, h: E.At.is(a, E, env, x)) -> Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x))>:
  match a:
    case Fl.Atom.loc{+i}:
      vals.use(Fl.Val.at(env, i), E, x, Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Val.at(env, i) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x))>, h, u => e => d => (u, (e, d)))
    case Fl.Atom.imm{+v}:
      (v, ({==}, V.val.imm(E, v, x, h)))

# a block with more values has the old ones at their places
def at.more(a: Fl.Atom, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, -x: Cd.Val, m: Tk.More(env, env2), h: E.At.is(a, E, env, x)) -> E.At.is(a, E, env2, x):
  match a:
    case Fl.Atom.loc{+i}:
      vals.use(Fl.Val.at(env, i), E, x, R.Is(D.Vals.den(Fl.Val.at(env2, i), E), x), h,
        u => e => d => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env2, i), Some{u}, Tk.at.grow(env, env2, i, u, m, e)) : R.Is(D.Vals.den(_, E), x); d))
    case Fl.Atom.imm{_}:
      h

def level.more(l: Ps.Lv, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, -x: Cd.Val, +m: Tk.More(env, env2), h: E.Lv.is(l, E, env, x)) -> E.Lv.is(l, E, env2, x):
  match l h:
    case Ps.Lv.term{+a} Tuple{p, t}:
      (at.more(a, E, env, env2, x, m, p), t)
    case Ps.Lv.list{+a, _} Tuple{p, t}:
      (at.more(a, E, env, env2, x, m, p), t)
    case Ps.Lv.con{+i, +a, +b} Tuple{p, Tuple{+y, Tuple{+ys, Tuple{e, Tuple{q, r}}}}}:
      (at.more(Fl.Atom.loc{i}, E, env, env2, x, m, p), (y, (ys, (e, (level.more(a, E, env, env2, y, m, q), level.more(b, E, env, env2, ys, m, r))))))

def levels.more(ls: List<&2, Ps.Lv>, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, +xs: Cd.Val, +m: Tk.More(env, env2), h: E.Lvs.are(ls, E, env, xs)) -> E.Lvs.are(ls, E, env2, xs):
  match ls:
    case Nil{}:
      nil.use(xs, E, env, z => E.Lvs.are(Nil{}, E, env2, z), h, Unit{})
    case Con{+l, +rest}:
      con.use(xs, l, rest, E, env, z => E.Lvs.are(Con{l, rest}, E, env2, z), h, x => ys => a => b => (level.more(l, E, env, env2, x, m, a), levels.more(rest, E, env, env2, ys, m, b)))
