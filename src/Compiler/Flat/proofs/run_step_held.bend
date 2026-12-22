# flat: the values that a block captures
# ======================================
#
# A site captures the levels that are no constants. With them its block is the same function,
# thunk or frame as K has, and it holds no more words than K does: no captured list is empty.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/code_kit.bend as Ki
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/tab_nat.bend as W
import ../../Drive/proofs/tab_less.bend as L
import ../../Drive/proofs/tab_frs.bend as F
import ../../Drive/proofs/tab_syms.bend as Sm
import ../../Drive/proofs/tab_made.bend as Md
import ../../Drive/proofs/tab_start.bend as St
import ../../Drive/proofs/call_goes.bend as Go
import ../../Drive/proofs/name_fun.bend as Nf
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_shapes.bend as Sh
import ./run_step_env.bend as Se

# One level
# ---------

# the atom a stands for the value x. A value that is captured is one of a term (n is 0n), or a
# list of n values, one at least, so K counts a place for it
def One(a: Fl.Atom, -n: Nat, -E: D.Env, -env: Fl.Val, -x: Cd.Val) -> Data:
  match a:
    case Fl.Atom.imm{v}:
      R.Is(D.Imm.den(D.Env.defs(E), v), x)
    case Fl.Atom.loc{i}:
      R.P3(R.Is(D.Vals.den(Fl.Val.at(env, i), E), x), R.True(D.Val.fits(n, x)), W.Le(1n+W.own(x), W.one(x)))

def next.le(+n: Nat) -> W.Le(1n+n, 1n+Nat.add(n, 0n)):
  W.le.eq(1n+n, 1n+Nat.add(n, 0n), Equal.cong(Nat, Nat, m => 1n+m, n, Nat.add(n, 0n), Equal.sym(Nat, Nat.add(n, 0n), n, W.add.zero(n))))

def long.words(+n: Nat, x: Cd.Val, h: R.True(D.Val.is_long(1n+n, x))) -> W.Le(1n+W.own(x), W.one(x)):
  match x:
    case Cd.Val.con{+a, +b}:
      next.le(W.own(Cd.Val.con{a, b}))
    case Cd.Val.lab{+k}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.lab{k}), W.one(Cd.Val.lab{k})), h)
    case Cd.Val.rfl{}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.rfl{}), W.one(Cd.Val.rfl{})), h)
    case Cd.Val.opq{}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.opq{}), W.one(Cd.Val.opq{})), h)
    case Cd.Val.tup{+q, +a, +b}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.tup{q, a, b}), W.one(Cd.Val.tup{q, a, b})), h)
    case Cd.Val.fun{+d, +f, +vs}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.fun{d, f, vs}), W.one(Cd.Val.fun{d, f, vs})), h)
    case Cd.Val.exp{+f, +vs}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.exp{f, vs}), W.one(Cd.Val.exp{f, vs})), h)
    case Cd.Val.pap{+k, +d, +vs}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.pap{k, d, vs}), W.one(Cd.Val.pap{k, d, vs})), h)
    case Cd.Val.nil{}:
      Tk.ff(W.Le(1n+W.own(Cd.Val.nil{}), W.one(Cd.Val.nil{})), h)

# a level that Kd lets a block capture is one of these
def one.of(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, +s: K.Sh, e: {K.Sh.held(Some{Re.Lv.sh(l)}) == Some{s} : Maybe<&2, K.Sh>}, i: Re.Lv.is(l, E, env, x)) -> One(Ps.Lv.at(l), Ps.Lv.size(l), E, env, x):
  match l:
    case Ps.Lv.term{Fl.Atom.loc{+j}}:
      (a, +t) = i
      (a, (t, W.le.eq(1n+W.own(x), W.one(x), Equal.sym(Nat, W.one(x), 1n+W.own(x), W.one.term(x, t)))))
    case Ps.Lv.term{Fl.Atom.imm{+v}}:
      ((a, _), _) = i
      a
    case Ps.Lv.list{Fl.Atom.loc{+j}, 0n}:
      Ki.none.some(K.Sh, One(Fl.Atom.loc{j}, 0n, E, env, x), s, e)
    case Ps.Lv.list{Fl.Atom.loc{+j}, 1n+(+m)}:
      (a, +t) = i
      (a, (t, long.words(m, x, t)))
    case Ps.Lv.list{Fl.Atom.imm{+v}, +n}:
      ((a, _), _) = i
      a
    case Ps.Lv.con{+j, +a, +b}:
      (p, (+t, _)) = i
      (p, (t, long.words(Ps.Lv.size(b), x, t)))

# All levels
# ----------

# the levels ms stand for the values X of K
def All(ms: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, X: Cd.Val) -> Data:
  match ms X:
    case Nil{} Cd.Val.nil{}:
      Unit
    case Con{+l, rest} Cd.Val.con{x, ys}:
      R.P2(One(Ps.Lv.at(l), Ps.Lv.size(l), E, env, x), All(rest, E, env, ys))
    case _ _:
      Empty

def all.use(X: Cd.Val, -l: Ps.Lv, -rest: List<&2, Ps.Lv>, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: All(Con{l, rest}, E, env, X),
  f: @+x: Cd.Val -> @+ys: Cd.Val -> @+a: One(Ps.Lv.at(l), Ps.Lv.size(l), E, env, x) -> @+b: All(rest, E, env, ys) -> G(Cd.Val.con{x, ys})) -> G(X):
  match X h:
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

def all.nil(X: Cd.Val, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: All(Nil{}, E, env, X), f: G(Cd.Val.nil{})) -> G(X):
  match X:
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

def held.use(m: Maybe<&2, K.Sh>, -G: Type, -s: K.Sh, p: {K.Sh.held(m) == Some{s} : Maybe<&2, K.Sh>}, f: @+t: K.Sh -> @+e: {m == Some{t} : Maybe<&2, K.Sh>} -> @+p: {K.Sh.held(Some{t}) == Some{s} : Maybe<&2, K.Sh>} -> G) -> G:
  match m:
    case Some{+t}:
      f(t)({==})(p)
    case None{}:
      Ki.none.some(K.Sh, G, s, p)

# K has the values X of the atoms as, for which the block has the levels ms
def Alls(-ms: List<&2, Ps.Lv>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val) -> Data:
  Sigma<&2, &2, Cd.Val, X => R.P2({vs == Some{X} : Maybe<&2, Cd.Val>}, All(ms, E, env, X))>

def all.con(+l: Ps.Lv, -ms: List<&2, Ps.Lv>, -v: Maybe<&2, Cd.Val>, -vs: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val, +t: K.Sh, +s: K.Sh, +p: {K.Sh.held(Some{t}) == Some{s} : Maybe<&2, K.Sh>}, h: Se.Known(l, t, v, E, env), g: Alls(ms, vs, E, env)) -> Alls(Con{l, ms}, Cd.Atom.vals.con(v, vs), E, env):
  match h g:
    case Tuple{+x, Tuple{a, Tuple{b, c}}} Tuple{+ys, Tuple{d, f}}:
      (Cd.Val.con{x, ys}, (Sy.con.mk(v, vs, x, ys, a, d), (one.of(l, E, env, x, s, (%Equal.sym(K.Sh, Re.Lv.sh(l), t, b) : {K.Sh.held(Some{_}) == Some{s} : Maybe<&2, K.Sh>}; p), c), f)))

# LEMMA
def alls.of(as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, -env: Fl.Val, -vs: List<&2, K.Sh>, +h: Re.Lvs.are(ls, E, env, xs), e: {K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}) ->
  Alls(Ps.Atoms.lvs(ls, as), Cd.Atom.vals(D.Env.defs(E), xs, as), E, env):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, ({==}, Unit{}))
    case Con{+a, +rest}:
      Se.shs.use(K.Sh.held(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))), K.Atoms.held(rest, D.Env.defs(E), Re.Lvs.shs(ls)), z => Alls(Ps.Atoms.lvs(ls, Con{a, rest}), Cd.Atom.vals(D.Env.defs(E), xs, Con{a, rest}), E, env), vs, e,
        s => zs => p => q => held.use(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), Alls(Ps.Atoms.lvs(ls, Con{a, rest}), Cd.Atom.vals(D.Env.defs(E), xs, Con{a, rest}), E, env), s, p,
          t => e2 => p2 => all.con(Ps.Atom.lv(ls, a), Ps.Atoms.lvs(ls, rest), Cd.Atom.val(D.Env.defs(E), xs, a), Cd.Atom.vals(D.Env.defs(E), xs, rest), E, env, t, s, p2, Se.atom.known(a, ls, xs, E, env, t, h, e2), alls.of(rest, ls, xs, E, env, zs, h, q))))

# The captured values
# -------------------

def Take.con(a: Fl.Atom, x: Cd.Val, ys: Cd.Val) -> Cd.Val:
  match a:
    case Fl.Atom.imm{_}:
      ys
    case Fl.Atom.loc{_}:
      Cd.Val.con{x, ys}

# those of the values X whose level is no constant
def Take(ms: List<&2, Ps.Lv>, X: Cd.Val) -> Cd.Val:
  match ms X:
    case Con{l, rest} Cd.Val.con{x, ys}:
      Take.con(Ps.Lv.at(l), x, Take(rest, ys))
    case _ _:
      Cd.Val.nil{}

# the block has the values V at the atoms as, and they stand for Y
def Vals(-as: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -Y: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, V => R.P2({Fl.Atom.vals(env, as) == Some{V} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, V), Y))>

def two.vals(-m: Maybe<&2, Fl.Val>, -n: Maybe<&2, Fl.Val>, -u: Fl.Val, -v: Fl.Val, a: {m == Some{u} : Maybe<&2, Fl.Val>}, b: {n == Some{v} : Maybe<&2, Fl.Val>}) -> {Fl.Atom.vals.con(m, n) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, m, Some{u}, a) : {Fl.Atom.vals.con(_, n) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}
  %Equal.sym(Maybe<&2, Fl.Val>, n, Some{v}, b) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}
  {==}

def vals.loc(+i: Nat, -as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +x: Cd.Val, +ys: Cd.Val, d: R.Is(D.Vals.den(Fl.Val.at(env, i), E), x), h: Vals(as, E, env, ys)) -> Vals(Con{Fl.Atom.loc{i}, as}, E, env, Cd.Val.con{x, ys}):
  match h:
    case Tuple{+v, Tuple{+e, +g}}:
      Se.vals.use(Fl.Val.at(env, i), E, x, Vals(Con{Fl.Atom.loc{i}, as}, E, env, Cd.Val.con{x, ys}), d,
        u => eu => du => (Fl.Val.con{u, v}, (two.vals(Fl.Val.at(env, i), Fl.Atom.vals(env, as), u, v, eu, e), Sy.con.mk(D.Val.den(E, u), D.Val.den(E, v), x, ys, du, g))))

def vals.con(a: Fl.Atom, -n: Nat, -as: List<&2, Fl.Atom>, +E: D.Env, +env: Fl.Val, +x: Cd.Val, +ys: Cd.Val, o: One(a, n, E, env, x), h: Vals(as, E, env, ys)) -> Vals(C.Held.atoms.con(a, as), E, env, Take.con(a, x, ys)):
  match a:
    case Fl.Atom.imm{_}:
      h
    case Fl.Atom.loc{+i}:
      (d, _) = o
      vals.loc(i, as, E, env, x, ys, d, h)

# LEMMA
def vals.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> Vals(C.Held.atoms(ms), E, env, Take(ms, X)):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => Vals(Nil{}, E, env, Take(Nil{}, z)), h, (Fl.Val.nil{}, ({==}, {==})))
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => Vals(C.Held.atoms(Con{l, rest}), E, env, Take(Con{l, rest}, z)), h,
        x => ys => a => b => vals.con(Ps.Lv.at(l), Ps.Lv.size(l), C.Held.atoms(rest), E, env, x, Take(rest, ys), a, vals.take(rest, E, env, ys, b)))

def fit.con(a: Fl.Atom, +n: Nat, +ns: List<&2, Nat>, -E: D.Env, -env: Fl.Val, +x: Cd.Val, +ys: Cd.Val, o: One(a, n, E, env, x), h: R.True(D.Vals.fit.of(ns, ys))) -> R.True(D.Vals.fit.of(Ps.Held.sizes.con(a, n, ns), Take.con(a, x, ys))):
  match a:
    case Fl.Atom.imm{_}:
      h
    case Fl.Atom.loc{_}:
      (_, (t, _)) = o
      Tk.and.i(D.Val.fits(n, x), D.Vals.fit.of(ns, ys), t, h)

# LEMMA: they are what the site says of them
def fit.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> R.True(D.Vals.fit.of(Ps.Held.sizes(ms), Take(ms, X))):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => R.True(D.Vals.fit.of(Ps.Held.sizes(Nil{}), Take(Nil{}, z))), h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => R.True(D.Vals.fit.of(Ps.Held.sizes(Con{l, rest}), Take(Con{l, rest}, z))), h,
        x => ys => a => b => fit.con(Ps.Lv.at(l), Ps.Lv.size(l), Ps.Held.sizes(rest), E, env, x, Take(rest, ys), a, fit.take(rest, E, env, ys, b)))

def cost.of(+x: Cd.Val, +ys: Cd.Val) -> {Nat.add(W.one(x), W.cost(ys)) == W.cost(Cd.Val.con{x, ys}) : Nat}:
  Equal.sym(Nat, W.cost(Cd.Val.con{x, ys}), Nat.add(W.one(x), W.cost(ys)), W.entry.add(x, W.own(x), W.cost(ys)))

def size.con(a: Fl.Atom, -n: Nat, -E: D.Env, -env: Fl.Val, +x: Cd.Val, +zs: Cd.Val, +ys: Cd.Val, o: One(a, n, E, env, x), h: W.Le(D.Held.size(zs), W.cost(ys))) -> W.Le(D.Held.size(Take.con(a, x, zs)), W.cost(Cd.Val.con{x, ys})):
  match a:
    case Fl.Atom.imm{_}:
      W.le.to(D.Held.size(zs), Nat.add(W.one(x), W.cost(ys)), W.cost(Cd.Val.con{x, ys}), W.le.trans(D.Held.size(zs), W.cost(ys), Nat.add(W.one(x), W.cost(ys)), h, W.le.more(W.one(x), W.cost(ys))), cost.of(x, ys))
    case Fl.Atom.loc{_}:
      (_, (_, w)) = o
      W.le.to(Nat.add(1n+W.own(x), D.Held.size(zs)), Nat.add(W.one(x), W.cost(ys)), W.cost(Cd.Val.con{x, ys}), W.le.add(1n+W.own(x), W.one(x), D.Held.size(zs), W.cost(ys), w, h), cost.of(x, ys))

# LEMMA: they hold no more words than K counts
def size.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> W.Le(D.Held.size(Take(ms, X)), W.cost(X)):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => W.Le(D.Held.size(Take(Nil{}, z)), W.cost(z)), h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => W.Le(D.Held.size(Take(Con{l, rest}, z)), W.cost(z)), h,
        x => ys => a => b => size.con(Ps.Lv.at(l), Ps.Lv.size(l), E, env, x, Take(rest, ys), ys, a, size.take(rest, E, env, ys, b)))

def count.con(a: Fl.Atom, -n: Nat, -ns: List<&2, Nat>, -x: Cd.Val, -ys: Cd.Val, h: {D.Rho.length(D.Rho.of(ys)) == List.length(&2, Nat, ns) : Nat}) -> {D.Rho.length(D.Rho.of(Take.con(a, x, ys))) == List.length(&2, Nat, Ps.Held.sizes.con(a, n, ns)) : Nat}:
  match a:
    case Fl.Atom.imm{_}:
      h
    case Fl.Atom.loc{_}:
      Equal.cong(Nat, Nat, m => 1n+m, D.Rho.length(D.Rho.of(ys)), List.length(&2, Nat, ns), h)

# LEMMA: and there are as many
def count.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> {D.Rho.length(D.Rho.of(Take(ms, X))) == Ps.Held.count(ms) : Nat}:
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => {D.Rho.length(D.Rho.of(Take(Nil{}, z))) == Ps.Held.count(Nil{}) : Nat}, h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => {D.Rho.length(D.Rho.of(Take(Con{l, rest}, z))) == Ps.Held.count(Con{l, rest}) : Nat}, h,
        x => ys => a => b => count.con(Ps.Lv.at(l), Ps.Lv.size(l), Ps.Held.sizes(rest), x, Take(rest, ys), count.take(rest, E, env, ys, b)))
