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

def long.words(+n: Nat, +x: Cd.Val, h: R.True(D.Val.is_long(1n+n, x))) -> W.Le(1n+W.own(x), W.one(x)):
  match x:
    case Cd.Val.con{+a, +b}:
      W.le.eq(1n+W.own(x), 1n+Nat.add(W.own(x), 0n), Equal.cong(Nat, Nat, m => 1n+m, W.own(x), Nat.add(W.own(x), 0n), Equal.sym(Nat, Nat.add(W.own(x), 0n), W.own(x), W.add.zero(W.own(x)))))
    case Cd.Val.lab{_}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.rfl{}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.opq{}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.tup{_, _, _}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.fun{_, _, _}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.exp{_, _}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.pap{_, _, _}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)
    case Cd.Val.nil{}:
      Tk.ff(W.Le(1n+W.own(x), W.one(x)), h)

# a level that Kd lets a block capture is one of these
def one.of(l: Ps.Lv, -E: D.Env, -env: Fl.Val, +x: Cd.Val, +s: K.Sh, e: {K.Sh.held(Some{Re.Lv.sh(l)}) == Some{s} : Maybe<&2, K.Sh>}, i: Re.Lv.is(l, E, env, x)) -> One(Ps.Lv.at(l), Ps.Lv.size(l), E, env, x):
  match l:
    case Ps.Lv.term{Fl.Atom.loc{_}}:
      (a, +t) = i
      (a, (t, W.le.eq(1n+W.own(x), W.one(x), Equal.sym(Nat, W.one(x), 1n+W.own(x), W.one.term(x, t)))))
    case Ps.Lv.term{Fl.Atom.imm{_}}:
      ((a, _), _) = i
      a
    case Ps.Lv.list{Fl.Atom.loc{+j}, 0n}:
      Ki.none.some(K.Sh, One(Fl.Atom.loc{j}, 0n, E, env, x), s, e)
    case Ps.Lv.list{Fl.Atom.loc{_}, 1n+(+m)}:
      (a, +t) = i
      (a, (t, long.words(m, x, t)))
    case Ps.Lv.list{Fl.Atom.imm{_}, _}:
      ((a, _), _) = i
      a
    case Ps.Lv.con{_, _, +b}:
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
    case Cd.Val.lab{_} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.rfl{} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.opq{} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.tup{_, _, _} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.fun{_, _, _} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.exp{_, _} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.pap{_, _, _} +h0:
      Empty.absurd(G(X), h0)
    case Cd.Val.nil{} +h0:
      Empty.absurd(G(X), h0)

def all.nil(X: Cd.Val, -E: D.Env, -env: Fl.Val, -G: Cd.Val -> Type, h: All(Nil{}, E, env, X), f: G(Cd.Val.nil{})) -> G(X):
  match X:
    case Cd.Val.nil{}:
      f
    case Cd.Val.lab{_}:
      Empty.absurd(G(X), h)
    case Cd.Val.rfl{}:
      Empty.absurd(G(X), h)
    case Cd.Val.opq{}:
      Empty.absurd(G(X), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(G(X), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(G(X), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(G(X), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(G(X), h)
    case Cd.Val.con{_, _}:
      Empty.absurd(G(X), h)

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
      Se.shs.use(K.Sh.held(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))), K.Atoms.held(rest, D.Env.defs(E), Re.Lvs.shs(ls)), z => Alls(Ps.Atoms.lvs(ls, as), Cd.Atom.vals(D.Env.defs(E), xs, as), E, env), vs, e,
        s => zs => p => q => held.use(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), Alls(Ps.Atoms.lvs(ls, as), Cd.Atom.vals(D.Env.defs(E), xs, as), E, env), s, p,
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

# LEMMA
def vals.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> Vals(C.Held.atoms(ms), E, env, Take(ms, X)):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => Vals(ms, E, env, Take(ms, z)), h, (Fl.Val.nil{}, ({==}, {==})))
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => Vals(C.Held.atoms(ms), E, env, Take(ms, z)), h,
        +x => +ys => a => b => {\{Fl.Atom.imm: _ => o2 => h2 => h2; \{Fl.Atom.loc: +i => \{Tuple: d => _ => \{Tuple: +v => \{Tuple: +e => +g => Se.vals.use(Fl.Val.at(env, i), E, x, Vals(Con{Fl.Atom.loc{i}, C.Held.atoms(rest)}, E, env, Cd.Val.con{x, Take(rest, ys)}), d, u => eu => du => (Fl.Val.con{u, v}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, i), Some{u}, eu) : {Fl.Atom.vals.con(_, Fl.Atom.vals(env, C.Held.atoms(rest))) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}; %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, C.Held.atoms(rest)), Some{v}, e) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}; {==}), Sy.con.mk(D.Val.den(E, u), D.Val.den(E, v), x, Take(rest, ys), du, g)))); \{}}; \{}}; \{}}; \{}}} : @a2: Fl.Atom -> @o2: One(a2, Ps.Lv.size(l), E, env, x) -> @h2: Vals(C.Held.atoms(rest), E, env, Take(rest, ys)) -> Vals(C.Held.atoms.con(a2, C.Held.atoms(rest)), E, env, Take.con(a2, x, Take(rest, ys)))}(Ps.Lv.at(l), a, vals.take(rest, E, env, ys, b)))

# LEMMA: they are what the site says of them
def fit.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> R.True(D.Vals.fit.of(Ps.Held.sizes(ms), Take(ms, X))):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => R.True(D.Vals.fit.of(Ps.Held.sizes(ms), Take(ms, z))), h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => R.True(D.Vals.fit.of(Ps.Held.sizes(ms), Take(ms, z))), h,
        x => ys => a => b => {\{Fl.Atom.imm: _ => o2 => fit.take(rest, E, env, ys, b); \{Fl.Atom.loc: _ => \{Tuple: _ => \{Tuple: t => _ => Tk.and.i(D.Val.fits(Ps.Lv.size(l), x), D.Vals.fit.of(Ps.Held.sizes(rest), Take(rest, ys)), t, fit.take(rest, E, env, ys, b)); \{}}; \{}}; \{}}} : @a2: Fl.Atom -> @o2: One(a2, Ps.Lv.size(l), E, env, x) -> R.True(D.Vals.fit.of(Ps.Held.sizes.con(a2, Ps.Lv.size(l), Ps.Held.sizes(rest)), Take.con(a2, x, Take(rest, ys))))}(Ps.Lv.at(l), a))

def cost.of(+x: Cd.Val, +ys: Cd.Val) -> {Nat.add(W.one(x), W.cost(ys)) == W.cost(Cd.Val.con{x, ys}) : Nat}:
  Equal.sym(Nat, W.cost(Cd.Val.con{x, ys}), Nat.add(W.one(x), W.cost(ys)), W.entry.add(x, W.own(x), W.cost(ys)))

# LEMMA: they hold no more words than K counts
def size.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> W.Le(D.Held.size(Take(ms, X)), W.cost(X)):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => W.Le(D.Held.size(Take(ms, z)), W.cost(z)), h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => W.Le(D.Held.size(Take(ms, z)), W.cost(z)), h,
        +x => +ys => a => b => {\{Fl.Atom.imm: _ => o2 => W.le.to(D.Held.size(Take(rest, ys)), Nat.add(W.one(x), W.cost(ys)), W.cost(Cd.Val.con{x, ys}), W.le.trans(D.Held.size(Take(rest, ys)), W.cost(ys), Nat.add(W.one(x), W.cost(ys)), size.take(rest, E, env, ys, b), W.le.more(W.one(x), W.cost(ys))), cost.of(x, ys)); \{Fl.Atom.loc: _ => \{Tuple: _ => \{Tuple: _ => w => W.le.to(Nat.add(1n+W.own(x), D.Held.size(Take(rest, ys))), Nat.add(W.one(x), W.cost(ys)), W.cost(Cd.Val.con{x, ys}), W.le.add(1n+W.own(x), W.one(x), D.Held.size(Take(rest, ys)), W.cost(ys), w, size.take(rest, E, env, ys, b)), cost.of(x, ys)); \{}}; \{}}; \{}}} : @a2: Fl.Atom -> @o2: One(a2, Ps.Lv.size(l), E, env, x) -> W.Le(D.Held.size(Take.con(a2, x, Take(rest, ys))), W.cost(Cd.Val.con{x, ys}))}(Ps.Lv.at(l), a))

# LEMMA: and there are as many
def count.take(ms: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +X: Cd.Val, h: All(ms, E, env, X)) -> {D.Rho.length(D.Rho.of(Take(ms, X))) == Ps.Held.count(ms) : Nat}:
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => {D.Rho.length(D.Rho.of(Take(ms, z))) == Ps.Held.count(ms) : Nat}, h, {==})
    case Con{+l, +rest}:
      all.use(X, l, rest, E, env, z => {D.Rho.length(D.Rho.of(Take(ms, z))) == Ps.Held.count(ms) : Nat}, h,
        x => ys => a => b => {\{Fl.Atom.imm: _ => count.take(rest, E, env, ys, b); \{Fl.Atom.loc: _ => Equal.cong(Nat, Nat, m => 1n+m, D.Rho.length(D.Rho.of(Take(rest, ys))), List.length(&2, Nat, Ps.Held.sizes(rest)), count.take(rest, E, env, ys, b)); \{}}} : @a2: Fl.Atom -> {D.Rho.length(D.Rho.of(Take.con(a2, x, Take(rest, ys)))) == List.length(&2, Nat, Ps.Held.sizes.con(a2, Ps.Lv.size(l), Ps.Held.sizes(rest))) : Nat}}(Ps.Lv.at(l)))

# LEMMA: the block of the site gets what was captured
def sizes.levels(ms: List<&2, Ps.Lv>, +i: Nat) -> {Ps.Held.sizes(Ps.Held.levels(ms, i)) == Ps.Held.sizes(ms) : List<&2, Nat>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+l, +rest}:
      +a = Ps.Lv.at(l)
      +l2 = Sh.Moved(a, l, i)
      %Equal.sym(List<&2, Ps.Lv>, Ps.Held.levels(ms, i), Con{l2, Ps.Held.levels(rest, Sh.next(a, i))}, Sh.levels.con(a, l, rest, i)) : {Ps.Held.sizes(_) == Ps.Held.sizes(ms) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Ps.Held.sizes(Ps.Held.levels(rest, Sh.next(a, i))), Ps.Held.sizes(rest), sizes.levels(rest, Sh.next(a, i))) : {Ps.Held.sizes.con(Ps.Lv.at(l2), Ps.Lv.size(l2), _) == Ps.Held.sizes(ms) : List<&2, Nat>}
      {\{Ps.Lv.term: \{Fl.Atom.loc: _ => {==}; \{Fl.Atom.imm: _ => {==}; \{}}}; \{Ps.Lv.list: \{Fl.Atom.loc: _ => _ => {==}; \{Fl.Atom.imm: _ => _ => {==}; \{}}}; \{Ps.Lv.con: _ => _ => _ => {==}; \{}}}} : @l3: Ps.Lv -> {Ps.Held.sizes.con(Ps.Lv.at(Sh.Moved(Ps.Lv.at(l3), l3, i)), Ps.Lv.size(Sh.Moved(Ps.Lv.at(l3), l3, i)), Ps.Held.sizes(rest)) == Ps.Held.sizes.con(Ps.Lv.at(l3), Ps.Lv.size(l3), Ps.Held.sizes(rest)) : List<&2, Nat>}}(l)

def Syms(-ls: List<&2, Ps.Lv>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -X: Cd.Val) -> Data:
  R.Is(D.Syms.den(kd, r, Ps.Syms.of(ls)), X)

def syms.loc(+i: Nat, -rest: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +x: Cd.Val, +ys: Cd.Val, +zs: Cd.Val, +e: {Go.past(r, i) == Con{Some{x}, D.Rho.of(zs)} : D.Rho()},
  k: @+j: Nat -> @+e: {Go.past(r, j) == D.Rho.of(zs) : D.Rho()} -> Syms(Ps.Held.levels(rest, j), kd, r, ys)) -> R.Is(Cd.Atom.vals.con(D.Rho.at(r, i), D.Syms.den(kd, r, Ps.Syms.of(Ps.Held.levels(rest, 1n+i)))), Cd.Val.con{x, ys}):
  Ki.p2.use({D.Rho.at(r, i) == Some{x} : Maybe<&2, Cd.Val>}, {Go.past(r, 1n+i) == D.Rho.of(zs) : D.Rho()}, R.Is(Cd.Atom.vals.con(D.Rho.at(r, i), D.Syms.den(kd, r, Ps.Syms.of(Ps.Held.levels(rest, 1n+i)))), Cd.Val.con{x, ys}),
    Go.past.at(r, i, Some{x}, D.Rho.of(zs), e), a => b => Sy.con.mk(D.Rho.at(r, i), D.Syms.den(kd, r, Ps.Syms.of(Ps.Held.levels(rest, 1n+i))), x, ys, a, k(1n+i)(b)))

# LEMMA: its levels stand for all that K captured, when the names from i on are the captured
# values
def syms.take(ms: List<&2, Ps.Lv>, +i: Nat, +E: D.Env, +env: Fl.Val, +r: D.Rho(), +X: Cd.Val, h: All(ms, E, env, X), +e: {Go.past(r, i) == D.Rho.of(Take(ms, X)) : D.Rho()}) -> Syms(Ps.Held.levels(ms, i), D.Env.defs(E), r, X):
  match ms:
    case Nil{}:
      all.nil(X, E, env, z => Syms(ms, D.Env.defs(E), r, z), h, {==})
    case Con{+l, +rest}:
      +a = Ps.Lv.at(l)
      %Equal.sym(List<&2, Ps.Lv>, Ps.Held.levels(ms, i), Con{Sh.Moved(a, l, i), Ps.Held.levels(rest, Sh.next(a, i))}, Sh.levels.con(a, l, rest, i)) : Syms(_, D.Env.defs(E), r, X)
      all.use(X, l, rest, E, env, z => (@e: {Go.past(r, i) == D.Rho.of(Take(ms, z)) : D.Rho()} -> Syms(Con{Sh.Moved(a, l, i), Ps.Held.levels(rest, Sh.next(a, i))}, D.Env.defs(E), r, z)), h,
        +x => +ys => o => b => +e => {\{Ps.Lv.term: \{Fl.Atom.loc: _ => o2 => +e3 => k2 => syms.loc(i, rest, D.Env.defs(E), r, x, ys, Take(rest, ys), e3, k2); \{Fl.Atom.imm: +v => o2 => +e3 => k2 => Sy.con.mk(D.Imm.den(D.Env.defs(E), v), D.Syms.den(D.Env.defs(E), r, Ps.Syms.of(Ps.Held.levels(rest, i))), x, ys, o2, k2(i)(e3)); \{}}}; \{Ps.Lv.list: \{Fl.Atom.loc: _ => _ => o2 => +e3 => k2 => syms.loc(i, rest, D.Env.defs(E), r, x, ys, Take(rest, ys), e3, k2); \{Fl.Atom.imm: +v => _ => o2 => +e3 => k2 => Sy.con.mk(D.Imm.den(D.Env.defs(E), v), D.Syms.den(D.Env.defs(E), r, Ps.Syms.of(Ps.Held.levels(rest, i))), x, ys, o2, k2(i)(e3)); \{}}}; \{Ps.Lv.con: _ => _ => _ => o2 => +e3 => k2 => syms.loc(i, rest, D.Env.defs(E), r, x, ys, Take(rest, ys), e3, k2); \{}}}} : @l2: Ps.Lv -> @o2: One(Ps.Lv.at(l2), Ps.Lv.size(l2), E, env, x) -> @+e3: {Go.past(r, i) == D.Rho.of(Take.con(Ps.Lv.at(l2), x, Take(rest, ys))) : D.Rho()} -> @k2: (@+j2: Nat -> @+e3: {Go.past(r, j2) == D.Rho.of(Take(rest, ys)) : D.Rho()} -> Syms(Ps.Held.levels(rest, j2), D.Env.defs(E), r, ys)) -> Syms(Con{Sh.Moved(Ps.Lv.at(l2), l2, i), Ps.Held.levels(rest, Sh.next(Ps.Lv.at(l2), i))}, D.Env.defs(E), r, Cd.Val.con{x, ys})}(l, o, e, j => e2 => syms.take(rest, j, E, env, r, ys, b, e2)))(e)

# What a site stands for
# ----------------------

# what is known of the values Y that a block with the levels ls gets, where K has X. r: its names
def Gets(-ls: List<&2, Ps.Lv>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -V: Fl.Val, -Y: Cd.Val, -X: Cd.Val) -> Data:
  R.P5(R.True(D.Vals.fit.of(Ps.Held.sizes(ls), Y)), {Fl.Val.length(V) == Ps.Held.count(ls) : Nat}, {D.Rho.length(D.Rho.of(Y)) == Ps.Held.count(ls) : Nat}, Syms(ls, kd, r, X), W.Le(D.Held.size(Y), W.cost(X)))

def gets.of(+ms: List<&2, Ps.Lv>, +i: Nat, +E: D.Env, +env: Fl.Val, +r: D.Rho(), +X: Cd.Val, +V: Fl.Val, +h: All(ms, E, env, X), +d: R.Is(D.Val.den(E, V), Take(ms, X)), +e: {Go.past(r, i) == D.Rho.of(Take(ms, X)) : D.Rho()}) -> Gets(Ps.Held.levels(ms, i), D.Env.defs(E), r, V, Take(ms, X), X):
  +Y = Take(ms, X)
  +n = {count.take(ms, E, env, X, h) : {D.Rho.length(D.Rho.of(Y)) == Ps.Held.count(ms) : Nat}}
  +q = {Equal.sym(List<&2, Nat>, Ps.Held.sizes(Ps.Held.levels(ms, i)), Ps.Held.sizes(ms), sizes.levels(ms, i)) : {Ps.Held.sizes(ms) == Ps.Held.sizes(Ps.Held.levels(ms, i)) : List<&2, Nat>}}
  ((%q : R.True(D.Vals.fit.of(_, Y)); fit.take(ms, E, env, X, h)),
    ((%q : {Fl.Val.length(V) == List.length(&2, Nat, _) : Nat}; Equal.trans(Nat, Fl.Val.length(V), D.Rho.length(D.Rho.of(Y)), Ps.Held.count(ms), St.den.length(V, E, Y, d), n)),
      ((%q : {D.Rho.length(D.Rho.of(Y)) == List.length(&2, Nat, _) : Nat}; n), (syms.take(ms, i, E, env, r, X, h, e), size.take(ms, E, env, X, h)))))

def fun.den(+q: Bool, +f: Cd.Code, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +V: Fl.Val, +Y: Cd.Val, +X: Cd.Val, g: Gets(ls, kd, Con{None{}, D.Rho.of(Y)}, V, Y, X)) ->
  R.Is(D.Fun.den(Some{Ps.Way.tpl(Fl.Way.fun{q}, f, ls)}, kd, D.Fit.of{False{}, Ps.Held.sizes(ls)}, V, Some{Y}), Cd.Val.fun{q, f, X}):
  (t, (lv, (ly, (s, w)))) = g
  +u = Ps.Held.count(ls)
  +ss = Ps.Syms.of(ls)
  +b = {Dr.Body.fun{f, ss} : Dr.Body}
  +gs = {Con{None{}, D.Rho.of(Y)} : D.Rho()}
  +v = {Cd.Val.fun{q, f, X} : Cd.Val}
  +l = {D.Fit.of{False{}, Ps.Held.sizes(ls)} : D.Fit}
  %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), Nf.table(u), Go.args.tab(1n+u)) : R.Is(D.Fun.den(Some{Dr.Tpl{Fl.Way.fun{q}, b, _, False{}}}, kd, l, V, Some{Y}), v)
  Md.when.mk(Bool.and(D.Vals.fit(l, Y), Bool.and(D.Body.takes(b, q), D.Tab.fits(True{}, Nf.table(u), Fl.Val.con{Fl.Val.nil{}, V}))), z => D.Holds.den(D.Fun.den.body(b, kd, D.Tab.eval(kd, Nf.table(u), gs), q), Y), v,
    Tk.and.i(D.Vals.fit(l, Y), Bool.and(D.Body.takes(b, q), D.Tab.fits(True{}, Nf.table(u), Fl.Val.con{Fl.Val.nil{}, V})), t, Nf.table.fits(u, V, lv)),
    (%Equal.sym(D.Rho(), D.Tab.eval(kd, Nf.table(u), gs), gs, Go.seq.all(1n+u, kd, gs, Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(Y)), u, ly))) : R.Is(D.Holds.den(D.Fun.den.body(b, kd, _, q), Y), v);
      Md.holds.mk(D.Fun.den.body(b, kd, gs, q), Y, v, Sm.map.mk(D.Syms.den(kd, gs, ss), z => Cd.Val.fun{q, f, z}, X, s), W.cell.mono(D.Held.size(Y), W.cost(X), w))))

def exp.den(+f: Cd.Code, +ls: List<&2, Ps.Lv>, +kd: List<&2, Cd.Def>, +V: Fl.Val, +Y: Cd.Val, +X: Cd.Val, g: Gets(ls, kd, D.Rho.of(Y), V, Y, X)) ->
  R.Is(D.Exp.den(Some{Ps.Way.tpl(Fl.Way.exp{}, f, ls)}, kd, D.Fit.of{False{}, Ps.Held.sizes(ls)}, V, Some{Y}), Cd.Val.exp{f, X}):
  (t, (lv, (ly, (s, w)))) = g
  +u = Ps.Held.count(ls)
  +ss = Ps.Syms.of(ls)
  +b = {Dr.Body.go{f, ss, Nil{}, u} : Dr.Body}
  +gs = D.Rho.of(Y)
  +v = {Cd.Val.exp{f, X} : Cd.Val}
  +l = {D.Fit.of{False{}, Ps.Held.sizes(ls)} : D.Fit}
  +tb = {Dr.Tab{Go.seq(u), u, u} : Dr.Tab}
  %Equal.sym(Dr.Tab, Dr.Tab.args(u), tb, Go.args.tab(u)) : R.Is(D.Exp.den(Some{Dr.Tpl{Fl.Way.exp{}, b, _, False{}}}, kd, l, V, Some{Y}), v)
  Md.when.mk(Bool.and(D.Vals.fit(l, Y), D.Tab.fits(False{}, tb, V)), z => D.Holds.den(D.Exp.den.body(b, kd, D.Tab.eval(kd, tb, gs)), Y), v,
    Tk.and.i(D.Vals.fit(l, Y), D.Tab.fits(False{}, tb, V), t, Go.seq.fits(u, V, lv)),
    (%Equal.sym(D.Rho(), D.Tab.eval(kd, tb, gs), gs, Go.seq.all(u, kd, gs, ly)) : R.Is(D.Holds.den(D.Exp.den.body(b, kd, _), Y), v);
      Md.holds.mk(D.Exp.den.body(b, kd, gs), Y, v, Sm.map.mk(D.Syms.den(kd, gs, ss), z => Cd.Val.exp{f, z}, X, s), W.cell.mono(D.Held.size(Y), W.cost(X), w))))

def frame.den(+f: Cd.Code, +ls: List<&2, Ps.Lv>, +l: Bool, +kd: List<&2, Cd.Def>, +V: Fl.Val, +Y: Cd.Val, +X: Cd.Val, +kf: List<&2, Cd.Frame>, g: Gets(ls, kd, Con{None{}, D.Rho.of(Y)}, V, Y, X)) ->
  L.FramesAre(D.Frame.den(Some{Ps.Way.tpl(Fl.Way.frame{}, f, ls)}, kd, D.Fit.of{l, Ps.Held.sizes(ls)}, V, Some{Y}, Some{kf}), Con{Cd.Frame{f, X}, kf}):
  (t, (lv, (ly, (s, w)))) = g
  +u = Ps.Held.count(ls)
  +ss = Ps.Syms.of(ls)
  +fr = {[Dr.Fr{f, ss, Dr.Mark.one{}}] : List<&2, Dr.Fr>}
  +b = {Dr.Body.frs{fr} : Dr.Body}
  +gs = {Con{None{}, D.Rho.of(Y)} : D.Rho()}
  +hs = {Con{Cd.Frame{f, X}, kf} : List<&2, Cd.Frame>}
  +l0 = {D.Fit.of{l, Ps.Held.sizes(ls)} : D.Fit}
  %Equal.sym(Dr.Tab, Dr.Tab.args(1n+u), Nf.table(u), Go.args.tab(1n+u)) : L.FramesAre(D.Frame.den(Some{Dr.Tpl{Fl.Way.frame{}, b, _, False{}}}, kd, l0, V, Some{Y}, Some{kf}), hs)
  Md.frame.mk(Bool.and(D.Vals.fit(l0, Y), D.Tab.fits(True{}, Nf.table(u), Fl.Val.con{Fl.Val.nil{}, V})), z => D.Holds.frames(D.Frame.den.body(b, kd, D.Tab.eval(kd, Nf.table(u), gs), kf), Y, kf), hs,
    Tk.and.i(D.Vals.fit(l0, Y), D.Tab.fits(True{}, Nf.table(u), Fl.Val.con{Fl.Val.nil{}, V}), t, Nf.table.fits(u, V, lv)),
    (%Equal.sym(D.Rho(), D.Tab.eval(kd, Nf.table(u), gs), gs, Go.seq.all(1n+u, kd, gs, Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(Y)), u, ly))) : L.FramesAre(D.Holds.frames(D.Frame.den.body(b, kd, _, kf), Y, kf), hs);
      Md.holds.frames(D.Frs.den(kd, gs, fr, kf), Y, kf, hs, F.cons.mk(f, D.Syms.den(kd, gs, ss), Some{kf}, X, kf, s, {==}),
        W.le.add(D.Held.size(Y), W.cost(X), Sp.Frames.words(kf), Sp.Frames.words(kf), w, W.le.refl(Sp.Frames.words(kf))))))
