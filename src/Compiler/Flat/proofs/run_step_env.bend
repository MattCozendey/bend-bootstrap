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
import ./run_env.bend as Re
# the law val.imm is filled in this file
import ../../Drive/proofs/val_imm.bend as Vi

# Environments
# ------------

# an environment for some levels has a value for the first one, and some for the others
def con.use(xs: Cd.Val, -l: Ps.Lv, -rest: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: Re.Lvs.are(Con{l, rest}, E, env, xs),
  f: @+x: Cd.Val -> @+ys: Cd.Val -> @+a: Re.Lv.is(l, E, env, x) -> @+b: Re.Lvs.are(rest, E, env, ys) -> G(Cd.Val.con{x, ys})) -> G(xs):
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

def nil.use(xs: Cd.Val, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: Re.Lvs.are(Nil{}, E, env, xs), f: G(Cd.Val.nil{})) -> G(xs):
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
  Sigma<&2, &2, Cd.Val, x => R.P3({v == Some{x} : Maybe<&2, Cd.Val>}, {Re.Lv.sh(l) == s : K.Sh}, Re.Lv.is(l, E, env, x))>

def none.sh(-G: Type, -s: K.Sh, h: {None{} == Some{s} : Maybe<&2, K.Sh>}) -> G:
  Ki.none.some(K.Sh, G, s, h)

def level.known(ls: List<&2, Ps.Lv>, i: Nat, +xs: Cd.Val, -E: D.Env, -env: Fl.Val, +s: K.Sh, h: Re.Lvs.are(ls, E, env, xs), +e: {K.Shs.at(Re.Lvs.shs(ls), i) == Some{s} : Maybe<&2, K.Sh>}) -> Known(Ps.Lvs.at(ls, i), s, Cd.Val.at(xs, i), E, env):
  match ls i:
    case Nil{} +i0:
      none.sh(Known(Ps.Lvs.at(Nil{}, i0), s, Cd.Val.at(xs, i0), E, env), s, e)
    case Con{+l, +rest} 0n:
      con.use(xs, l, rest, E, env, z => Known(l, s, Cd.Val.at(z, 0n), E, env), h, x => ys => a => b => (x, ({==}, (Ki.some.inj(K.Sh, Re.Lv.sh(l), s, e), a))))
    case Con{+l, +rest} 1n+(+p):
      con.use(xs, l, rest, E, env, z => Known(Ps.Lvs.at(rest, p), s, Cd.Val.at(z, 1n+p), E, env), h, x => ys => a => b => level.known(rest, p, ys, E, env, s, b, e))

# a function that the book has
def glo.known(d: Maybe<&2, Cd.Def>, -k: List<&2, Word(8n)>, -s: K.Sh, -E: D.Env, -env: Fl.Val, q: {Cd.Def.find(D.Env.defs(E), k) == d : Maybe<&2, Cd.Def>}, e: {K.Sh.when(K.Def.is_fun(d)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(d), E, env):
  match d:
    case Some{Cd.Def.fun{+j, +dead, +c}}:
      (Cd.Val.pap{j, dead, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), (((%Equal.sym(Maybe<&2, Cd.Def>, Cd.Def.find(D.Env.defs(E), k), Some{Cd.Def.fun{j, dead, c}}, q) : R.Is(Cd.Val.glo(_), Cd.Val.pap{j, dead, Cd.Val.nil{}}); {==}), {==}), {==}))))
    case Some{Cd.Def.run{+j, +c}}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(Some{Cd.Def.run{j, c}}), E, env), s, e)
    case None{}:
      none.sh(Known(Ps.Lv.term{Fl.Atom.imm{Fl.Val.fun{Nt.Fn.value(k, 0n), Fl.Val.nil{}}}}, s, Cd.Val.glo(None{}), E, env), s, e)

# what K has for the atom a, the block has too
def atom.known(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, +s: K.Sh, h: Re.Lvs.are(ls, E, env, xs), +e: {K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{s} : Maybe<&2, K.Sh>}) ->
  Known(Ps.Atom.lv(ls, a), s, Cd.Atom.val(D.Env.defs(E), xs, a), E, env):
  match a:
    case Cd.Atom.loc{+i}:
      level.known(ls, i, xs, E, env, s, h, e)
    case Cd.Atom.lab{+k}:
      (Cd.Val.lab{k}, ({==}, (Ki.some.inj(K.Sh, K.Sh.lab{k}, s, e), (({==}, {==}), {==}))))
    case Cd.Atom.rfl{}:
      (Cd.Val.rfl{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), (({==}, {==}), {==}))))
    case Cd.Atom.opq{}:
      (Cd.Val.opq{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.term{}, s, e), (({==}, {==}), {==}))))
    case Cd.Atom.nil{}:
      (Cd.Val.nil{}, ({==}, (Ki.some.inj(K.Sh, K.Sh.nil{}, s, e), (({==}, {==}), {==}))))
    case Cd.Atom.glo{+k}:
      glo.known(Cd.Def.find(D.Env.defs(E), k), k, s, E, env, {==}, e)
    case Cd.Atom.bad{}:
      (Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, ({==}, (Ki.some.inj(K.Sh, K.Sh.bad{}, s, e), (({==}, {==}), {==}))))

# Lists of atoms
# --------------

# the levels ms of the block have the shapes ss, and stand for the values vs of K
def Knowns(-ms: List<&2, Ps.Lv>, -ss: List<&2, K.Sh>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, ys => R.P3({vs == Some{ys} : Maybe<&2, Cd.Val>}, {Re.Lvs.shs(ms) == ss : List<&2, K.Sh>}, Re.Lvs.are(ms, E, env, ys))>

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
        ((%Equal.sym(K.Sh, Re.Lv.sh(l), s, b) : {Con{_, Re.Lvs.shs(ms)} == Con{s, ss} : List<&2, K.Sh>}; Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, z => Con{s, z}, Re.Lvs.shs(ms), ss, e)), (c, f))))

def atoms.known(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, -ss: List<&2, K.Sh>, +h: Re.Lvs.are(ls, E, env, xs), e: {K.Atoms.shs(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{ss} : Maybe<&2, List<&2, K.Sh>>}) ->
  Knowns(Ps.Atoms.lvs(ls, as), ss, Cd.Atom.vals(D.Env.defs(E), xs, as), E, env):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, ({==}, (Ki.some.inj(List<&2, K.Sh>, Nil{}, ss, e), Unit{})))
    case Con{+a, +rest}:
      shs.use(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), K.Atoms.shs(rest, D.Env.defs(E), Re.Lvs.shs(ls)), z => Knowns(Ps.Atoms.lvs(ls, Con{a, rest}), z, Cd.Atom.vals(D.Env.defs(E), xs, Con{a, rest}), E, env), ss, e,
        s => zs => p => q => knowns.con(Ps.Atom.lv(ls, a), Ps.Atoms.lvs(ls, rest), s, zs, Cd.Atom.val(D.Env.defs(E), xs, a), Cd.Atom.vals(D.Env.defs(E), xs, rest), E, env, atom.known(a, ls, xs, E, env, s, h, p), atoms.known(rest, ls, xs, E, env, zs, h, q)))

# More values
# -----------

# the levels ls, then the levels ms
def append.shs(ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>) -> {Re.Lvs.shs(Ps.Lvs.append(ls, ms)) == K.Shs.append(Re.Lvs.shs(ls), Re.Lvs.shs(ms)) : List<&2, K.Sh>}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      Equal.cong(List<&2, K.Sh>, List<&2, K.Sh>, z => Con{Re.Lv.sh(l), z}, Re.Lvs.shs(Ps.Lvs.append(rest, ms)), K.Shs.append(Re.Lvs.shs(rest), Re.Lvs.shs(ms)), append.shs(rest, ms))

def append.are(ls: List<&2, Ps.Lv>, +ms: List<&2, Ps.Lv>, xs: Cd.Val, +ys: Cd.Val, -E: D.Env, -env: Fl.Val, h: Re.Lvs.are(ls, E, env, xs), g: Re.Lvs.are(ms, E, env, ys)) -> Re.Lvs.are(Ps.Lvs.append(ls, ms), E, env, Cd.Val.append(xs, ys)):
  match ls:
    case Nil{}:
      nil.use(xs, E, env, z => Re.Lvs.are(ms, E, env, Cd.Val.append(z, ys)), h, g)
    case Con{+l, +rest}:
      con.use(xs, l, rest, E, env, z => Re.Lvs.are(Con{l, Ps.Lvs.append(rest, ms)}, E, env, Cd.Val.append(z, ys)), h, x => zs => a => b => (a, append.are(rest, ms, zs, ys, E, env, b, g)))

def vals.use(m: Maybe<&2, Fl.Val>, -E: D.Env, -x: Cd.Val, -G: Type, h: R.Is(D.Vals.den(m, E), x), f: @+u: Fl.Val -> @+e: {m == Some{u} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, u), x) -> G) -> G:
  match m:
    case Some{+u}:
      f(u)({==})(h)
    case None{}:
      Ki.none.some(Cd.Val, G, x, h)

# the value of the atom a stands for x
def at.val(a: Fl.Atom, +E: D.Env, +env: Fl.Val, +x: Cd.Val, h: Re.At.is(a, E, env, x)) -> Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x))>:
  match a:
    case Fl.Atom.loc{+i}:
      vals.use(Fl.Val.at(env, i), E, x, Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Val.at(env, i) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x))>, h, u => e => d => (u, (e, d)))
    case Fl.Atom.imm{+v}:
      (v, ({==}, V.val.imm(E, v, x, Tk.fst(R.Is(D.Imm.den(D.Env.defs(E), v), x), R.True(Re.Imm.is_plain(v)), h))))

# a block with more values has the old ones at their places
def at.more(a: Fl.Atom, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, -x: Cd.Val, m: Tk.More(env, env2), h: Re.At.is(a, E, env, x)) -> Re.At.is(a, E, env2, x):
  match a:
    case Fl.Atom.loc{+i}:
      vals.use(Fl.Val.at(env, i), E, x, R.Is(D.Vals.den(Fl.Val.at(env2, i), E), x), h,
        u => e => d => (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env2, i), Some{u}, Tk.at.grow(env, env2, i, u, m, e)) : R.Is(D.Vals.den(_, E), x); d))
    case Fl.Atom.imm{_}:
      h

def level.more(l: Ps.Lv, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, -x: Cd.Val, +m: Tk.More(env, env2), h: Re.Lv.is(l, E, env, x)) -> Re.Lv.is(l, E, env2, x):
  match l h:
    case Ps.Lv.term{+a} Tuple{p, t}:
      (at.more(a, E, env, env2, x, m, p), t)
    case Ps.Lv.list{+a, _} Tuple{p, t}:
      (at.more(a, E, env, env2, x, m, p), t)
    case Ps.Lv.con{+i, +a, +b} Tuple{p, Tuple{t, Tuple{+y, Tuple{+ys, Tuple{e, Tuple{q, r}}}}}}:
      (at.more(Fl.Atom.loc{i}, E, env, env2, x, m, p), (t, (y, (ys, (e, (level.more(a, E, env, env2, y, m, q), level.more(b, E, env, env2, ys, m, r)))))))

def levels.more(ls: List<&2, Ps.Lv>, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, +xs: Cd.Val, +m: Tk.More(env, env2), h: Re.Lvs.are(ls, E, env, xs)) -> Re.Lvs.are(ls, E, env2, xs):
  match ls:
    case Nil{}:
      nil.use(xs, E, env, z => Re.Lvs.are(Nil{}, E, env2, z), h, Unit{})
    case Con{+l, +rest}:
      con.use(xs, l, rest, E, env, z => Re.Lvs.are(Con{l, rest}, E, env2, z), h, x => ys => a => b => (level.more(l, E, env, env2, x, m, a), levels.more(rest, E, env, env2, ys, m, b)))

# Terms and lists
# ---------------

# the atom of a level has its value
def level.at(l: Ps.Lv, -E: D.Env, -env: Fl.Val, -x: Cd.Val, h: Re.Lv.is(l, E, env, x)) -> Re.At.is(Ps.Lv.at(l), E, env, x):
  match l h:
    case Ps.Lv.term{_} Tuple{p, _}:
      p
    case Ps.Lv.list{_, _} Tuple{p, _}:
      p
    case Ps.Lv.con{_, _, _} Tuple{p, _}:
      p

def long.terms(n: Nat, v: Cd.Val, +h: R.True(D.Val.is_long(n, v))) -> R.True(Ks.Val.are_terms(v)):
  match n v:
    case 0n _:
      h
    case 1n+p Cd.Val.con{+a, +b}:
      Tk.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(b), Tk.and.l(Ks.Val.is_term(a), D.Val.is_long(p, b), h), long.terms(p, b, Tk.and.r(Ks.Val.is_term(a), D.Val.is_long(p, b), h)))
    case 1n+_ Cd.Val.lab{+k}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.lab{k})), h)
    case 1n+_ Cd.Val.rfl{}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.rfl{})), h)
    case 1n+_ Cd.Val.opq{}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.opq{})), h)
    case 1n+_ Cd.Val.tup{+q, +a, +b}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.tup{q, a, b})), h)
    case 1n+_ Cd.Val.fun{+d, +f, +vs}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.fun{d, f, vs})), h)
    case 1n+_ Cd.Val.exp{+f, +vs}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.exp{f, vs})), h)
    case 1n+_ Cd.Val.pap{+k, +d, +vs}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.pap{k, d, vs})), h)
    case 1n+_ Cd.Val.nil{}:
      Tk.ff(R.True(Ks.Val.are_terms(Cd.Val.nil{})), h)

# a list of 1 + n values or more has one or more
def long.one(+n: Nat, v: Cd.Val, +h: R.True(D.Val.is_long(1n+n, v))) -> R.True(D.Val.is_long(1n, v)):
  match v:
    case Cd.Val.con{+a, +b}:
      Tk.and.i(Ks.Val.is_term(a), Ks.Val.are_terms(b), Tk.and.l(Ks.Val.is_term(a), D.Val.is_long(n, b), h), long.terms(n, b, Tk.and.r(Ks.Val.is_term(a), D.Val.is_long(n, b), h)))
    case Cd.Val.lab{_}:
      h
    case Cd.Val.rfl{}:
      h
    case Cd.Val.opq{}:
      h
    case Cd.Val.tup{_, _, _}:
      h
    case Cd.Val.fun{_, _, _}:
      h
    case Cd.Val.exp{_, _}:
      h
    case Cd.Val.pap{_, _, _}:
      h
    case Cd.Val.nil{}:
      h

# a value of a term is of one of these shapes
def level.term(l: Ps.Lv, -E: D.Env, -env: Fl.Val, -x: Cd.Val, -s: K.Sh, q: {Re.Lv.sh(l) == s : K.Sh}, e: R.True(K.Sh.is_term(Some{s})), h: Re.Lv.is(l, E, env, x)) -> R.True(Ks.Val.is_term(x)):
  match l h:
    case Ps.Lv.term{_} Tuple{_, t}:
      t
    case Ps.Lv.list{Fl.Atom.imm{_}, _} _:
      Tk.ff(R.True(Ks.Val.is_term(x)), (%Equal.sym(K.Sh, K.Sh.nil{}, s, q) : R.True(K.Sh.is_term(Some{_})); e))
    case Ps.Lv.list{Fl.Atom.loc{_}, +n} _:
      Tk.ff(R.True(Ks.Val.is_term(x)), (%Equal.sym(K.Sh, K.Sh.list{n}, s, q) : R.True(K.Sh.is_term(Some{_})); e))
    case Ps.Lv.con{_, +a, +b} _:
      Tk.ff(R.True(Ks.Val.is_term(x)), (%Equal.sym(K.Sh, K.Sh.con{Re.Lv.sh(a), Re.Lv.sh(b)}, s, q) : R.True(K.Sh.is_term(Some{_})); e))

# a constant is no list
def imm.sh(v: Fl.Val, -G: Type, h: R.True(K.Sh.is_list(Some{Re.Imm.sh(v)}))) -> G:
  match v:
    case Fl.Val.lab{_}:
      Tk.ff(G, h)
    case Fl.Val.rfl{}:
      Tk.ff(G, h)
    case Fl.Val.opq{}:
      Tk.ff(G, h)
    case Fl.Val.tup{_, _, _}:
      Tk.ff(G, h)
    case Fl.Val.ctor{_, _}:
      Tk.ff(G, h)
    case Fl.Val.nat{_}:
      Tk.ff(G, h)
    case Fl.Val.u32{_}:
      Tk.ff(G, h)
    case Fl.Val.word{_, _}:
      Tk.ff(G, h)
    case Fl.Val.odd{_}:
      Tk.ff(G, h)
    case Fl.Val.fun{_, _}:
      Tk.ff(G, h)
    case Fl.Val.exp{_, _}:
      Tk.ff(G, h)
    case Fl.Val.nil{}:
      Tk.ff(G, h)
    case Fl.Val.con{_, _}:
      Tk.ff(G, h)

def level.list(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, -s: K.Sh, q: {Re.Lv.sh(l) == s : K.Sh}, e: R.True(K.Sh.is_list(Some{s})), h: Re.Lv.is(l, E, env, x)) -> R.True(Ks.Val.are_terms(x)):
  match l h:
    case Ps.Lv.list{_, +n} Tuple{_, t}:
      long.terms(n, x, t)
    case Ps.Lv.con{_, _, +b} Tuple{_, Tuple{t, _}}:
      long.terms(1n+Ps.Lv.size(b), x, t)
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Tk.ff(R.True(Ks.Val.are_terms(x)), (%Equal.sym(K.Sh, K.Sh.term{}, s, q) : R.True(K.Sh.is_list(Some{_})); e))
    case Ps.Lv.term{Fl.Atom.imm{+v}} _:
      imm.sh(v, R.True(Ks.Val.are_terms(x)), (%Equal.sym(K.Sh, Re.Imm.sh(v), s, q) : R.True(K.Sh.is_list(Some{_})); e))

# a list with a value is a list
def full.list(s: K.Sh, h: R.True(K.Sh.is_full(Some{s}))) -> R.True(K.Sh.is_list(Some{s})):
  match s:
    case K.Sh.list{_}:
      {==}
    case K.Sh.con{_, _}:
      {==}
    case K.Sh.term{}:
      h
    case K.Sh.lab{_}:
      h
    case K.Sh.bad{}:
      h
    case K.Sh.nil{}:
      {==}

def level.full(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, -s: K.Sh, q: {Re.Lv.sh(l) == s : K.Sh}, e: R.True(K.Sh.is_full(Some{s})), h: Re.Lv.is(l, E, env, x)) -> R.True(D.Val.is_long(1n, x)):
  match l h:
    case Ps.Lv.list{Fl.Atom.loc{_}, 1n+(+n)} Tuple{_, t}:
      long.one(n, x, t)
    case Ps.Lv.con{_, _, +b} Tuple{_, Tuple{t, _}}:
      long.one(Ps.Lv.size(b), x, t)
    case Ps.Lv.list{Fl.Atom.loc{_}, 0n} _:
      Tk.ff(R.True(D.Val.is_long(1n, x)), (%Equal.sym(K.Sh, K.Sh.list{0n}, s, q) : R.True(K.Sh.is_full(Some{_})); e))
    case Ps.Lv.list{Fl.Atom.imm{_}, _} _:
      Tk.ff(R.True(D.Val.is_long(1n, x)), (%Equal.sym(K.Sh, K.Sh.nil{}, s, q) : R.True(K.Sh.is_full(Some{_})); e))
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Tk.ff(R.True(D.Val.is_long(1n, x)), (%Equal.sym(K.Sh, K.Sh.term{}, s, q) : R.True(K.Sh.is_full(Some{_})); e))
    case Ps.Lv.term{Fl.Atom.imm{+v}} _:
      imm.sh(v, R.True(D.Val.is_long(1n, x)), full.list(Re.Imm.sh(v), (%Equal.sym(K.Sh, Re.Imm.sh(v), s, q) : R.True(K.Sh.is_full(Some{_})); e)))

# what a code ends with, a list with a value (g) or a term
def level.gives(+l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, -s: K.Sh, q: {Re.Lv.sh(l) == s : K.Sh}, g: Bool, e: R.True(K.Sh.gives(Some{s}, g)), h: Re.Lv.is(l, E, env, x)) -> R.True(D.Val.fits(D.Fit.sort(g), x)):
  match g:
    case True{}:
      level.full(l, E, env, x, s, q, e, h)
    case False{}:
      level.term(l, E, env, x, s, q, e, h)

# The shape of an atom
# --------------------

def shape.at(ls: List<&2, Ps.Lv>, i: Nat, -s: K.Sh, e: {K.Shs.at(Re.Lvs.shs(ls), i) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Lv.sh(Ps.Lvs.at(ls, i)) == s : K.Sh}:
  match ls:
    case Nil{}:
      Empty.absurd({Re.Lv.sh(Ps.Lvs.at([], i)) == s : K.Sh}, {(%e : {\{None: Unit; \{Some: f0 => Empty; \{}}} : Maybe<&2, K.Sh> -> Type}(_); Unit{}) : Empty})
    case Con{head, tail}:
      match i:
        case 0n:
          {(%Equal.sym(Maybe<&2, K.Sh>, Some{Re.Lv.sh(head)}, Some{s}, e) : {\{None: Unit; \{Some: f0 => {f0 == s : K.Sh}; \{}}} : Maybe<&2, K.Sh> -> Type}(_); {==}) : {Re.Lv.sh(head) == s : K.Sh}}
        case 1n+ip:
          shape.at(tail, ip, s, e)

def shape.glo(ok: Bool, -s: K.Sh, e: {K.Sh.when(ok) == Some{s} : Maybe<&2, K.Sh>}) -> {K.Sh.term{} == s : K.Sh}:
  match ok:
    case True{}:
      Tk.some.inj(K.Sh, K.Sh.term{}, s, e)
    case False{}:
      Tk.none.some(K.Sh, {K.Sh.term{} == s : K.Sh}, s, e)

def shape.of(a: Cd.Atom, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, -s: K.Sh, e: {K.Atom.sh(a, kd, Re.Lvs.shs(ls)) == Some{s} : Maybe<&2, K.Sh>}) -> {Re.Lv.sh(Ps.Atom.lv(ls, a)) == s : K.Sh}:
  match a:
    case Cd.Atom.loc{+i}:
      shape.at(ls, i, s, e)
    case Cd.Atom.lab{+k}:
      Tk.some.inj(K.Sh, K.Sh.lab{k}, s, e)
    case Cd.Atom.rfl{}:
      Tk.some.inj(K.Sh, K.Sh.term{}, s, e)
    case Cd.Atom.opq{}:
      Tk.some.inj(K.Sh, K.Sh.term{}, s, e)
    case Cd.Atom.nil{}:
      Tk.some.inj(K.Sh, K.Sh.nil{}, s, e)
    case Cd.Atom.bad{}:
      Tk.some.inj(K.Sh, K.Sh.bad{}, s, e)
    case Cd.Atom.glo{+k}:
      shape.glo(K.Def.is_fun(Cd.Def.find(kd, k)), s, e)

# the length that a level says is one that its list has
def level.size(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, -s: K.Sh, q: {Re.Lv.sh(l) == s : K.Sh}, e: R.True(K.Sh.is_list(Some{s})), h: Re.Lv.is(l, E, env, x)) -> R.True(D.Val.is_long(Ps.Lv.size(l), x)):
  match l h:
    case Ps.Lv.list{_, _} Tuple{_, t}:
      t
    case Ps.Lv.con{_, _, _} Tuple{_, Tuple{t, _}}:
      t
    case Ps.Lv.term{Fl.Atom.loc{_}} _:
      Tk.ff(R.True(D.Val.is_long(0n, x)), (%Equal.sym(K.Sh, K.Sh.term{}, s, q) : R.True(K.Sh.is_list(Some{_})); e))
    case Ps.Lv.term{Fl.Atom.imm{+v}} _:
      imm.sh(v, R.True(D.Val.is_long(0n, x)), (%Equal.sym(K.Sh, Re.Imm.sh(v), s, q) : R.True(K.Sh.is_list(Some{_})); e))

# Atoms of terms
# --------------

# K and the block have the value of a term at the atom b
def Term(-v: Maybe<&2, Cd.Val>, -b: Fl.Atom, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, y => R.P3({v == Some{y} : Maybe<&2, Cd.Val>}, Re.At.is(b, E, env, y), R.True(Ks.Val.is_term(y)))>

def term.at(+l: Ps.Lv, -E: D.Env, -env: Fl.Val, -v: Maybe<&2, Cd.Val>, -s: K.Sh, +y: Cd.Val, a: {v == Some{y} : Maybe<&2, Cd.Val>}, q: {Re.Lv.sh(l) == s : K.Sh}, k: R.True(K.Sh.is_term(Some{s})), +i: Re.Lv.is(l, E, env, y)) -> Term(v, Ps.Lv.at(l), E, env):
  (y, (a, (level.at(l, E, env, y, i), level.term(l, E, env, y, s, q, k, i))))

def term.of(+l: Ps.Lv, -E: D.Env, -env: Fl.Val, -v: Maybe<&2, Cd.Val>, -s: K.Sh, k: R.True(K.Sh.is_term(Some{s})), h: Known(l, s, v, E, env)) -> Term(v, Ps.Lv.at(l), E, env):
  match h:
    case Tuple{+y, Tuple{a, Tuple{q, i}}}:
      term.at(l, E, env, v, s, y, a, q, k, i)

def term.sh(m: Maybe<&2, K.Sh>, -G: Type, h: R.True(K.Sh.is_term(m)), f: @+s: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+h: R.True(K.Sh.is_term(Some{s})) -> G) -> G:
  match m:
    case Some{+s}:
      f(s)({==})(h)
    case None{}:
      Tk.ff(G, h)

def atom.term(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, +i: Re.Lvs.are(ls, E, env, xs), k: R.True(K.Sh.is_term(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))))) -> Term(Cd.Atom.val(D.Env.defs(E), xs, a), Ps.Lv.at(Ps.Atom.lv(ls, a)), E, env):
  term.sh(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), Term(Cd.Atom.val(D.Env.defs(E), xs, a), Ps.Lv.at(Ps.Atom.lv(ls, a)), E, env), k,
    s => e => k2 => term.of(Ps.Atom.lv(ls, a), E, env, Cd.Atom.val(D.Env.defs(E), xs, a), s, k2, atom.known(a, ls, xs, E, env, s, i, e)))
