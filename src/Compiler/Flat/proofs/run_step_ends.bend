# flat: the instructions with which a block ends
# ==============================================
#
# K does one step from the code, and has there what the block hands on.

import Base
import ../../../Shared/proofs/kit.bend as Ktp
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/tab_kit.bend as Tk
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk

# Atoms
# -----

def gives.none(g: Bool, -G: Type, h: R.True(K.Sh.gives(None{}, g))) -> G:
  match g:
    case True{}:
      Tk.ff(G, h)
    case False{}:
      Tk.ff(G, h)

def gives.use(m: Maybe<&2, K.Sh>, +g: Bool, -G: Type, h: R.True(K.Sh.gives(m, g)), f: @+s: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+h: R.True(K.Sh.gives(Some{s}, g)) -> G) -> G:
  match m:
    case Some{+s}:
      f(s)({==})(h)
    case None{}:
      gives.none(g, G, h)

def list.use(m: Maybe<&2, K.Sh>, -G: Type, h: R.True(K.Sh.is_list(m)), f: @+s: K.Sh -> @+e: {m == Some{s} : Maybe<&2, K.Sh>} -> @+h: R.True(K.Sh.is_list(Some{s})) -> G) -> G:
  match m:
    case Some{+s}:
      f(s)({==})(h)
    case None{}:
      Tk.ff(G, h)

# the block has the value u where K has x, and F says something of x
def Has(-F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -w: Maybe<&2, Fl.Val>, -E: D.Env) -> Data:
  Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Fl.Val, u => R.P4({v == Some{x} : Maybe<&2, Cd.Val>}, {w == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x), F(x))>>

def level.has.at(-w: Maybe<&2, Fl.Val>, -F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -E: D.Env, +x: Cd.Val, a: {v == Some{x} : Maybe<&2, Cd.Val>}, f: F(x), h: Sigma<&2, &2, Fl.Val, u => R.P2({w == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), x))>) -> Has(F, v, w, E):
  match h:
    case Tuple{+u, Tuple{e, d}}:
      (x, (u, (a, (e, (d, f)))))

def level.has.of(+l: Ps.Lv, +E: D.Env, +env: Fl.Val, -F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -s: K.Sh, +x: Cd.Val, a: {v == Some{x} : Maybe<&2, Cd.Val>}, q: {Re.Lv.sh(l) == s : K.Sh}, +i: Re.Lv.is(l, E, env, x),
  f: @+x: Cd.Val -> @+q: {Re.Lv.sh(l) == s : K.Sh} -> @+i: Re.Lv.is(l, E, env, x) -> F(x)) -> Has(F, v, Fl.Atom.val(env, Ps.Lv.at(l)), E):
  level.has.at(Fl.Atom.val(env, Ps.Lv.at(l)), F, v, E, x, a, f(x)(q)(i), Se.at.val(Ps.Lv.at(l), E, env, x, Se.level.at(l, E, env, x, i)))

def level.has(+l: Ps.Lv, +E: D.Env, +env: Fl.Val, -F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -s: K.Sh, h: Se.Known(l, s, v, E, env), f: @+x: Cd.Val -> @+q: {Re.Lv.sh(l) == s : K.Sh} -> @+i: Re.Lv.is(l, E, env, x) -> F(x)) -> Has(F, v, Fl.Atom.val(env, Ps.Lv.at(l)), E):
  match h:
    case Tuple{+x, Tuple{+a, Tuple{+q, i}}}:
      level.has.of(l, E, env, F, v, s, x, a, q, i, f)

# what a block ends with: a list with a value (g), or a term
def atom.gives(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, +g: Bool, +h: Re.Lvs.are(ls, E, env, xs), k: R.True(K.Sh.gives(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), g))) ->
  Has(x => R.True(D.Val.fits(D.Fit.sort(g), x)), Cd.Atom.val(D.Env.defs(E), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), E):
  gives.use(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), g, Has(x => R.True(D.Val.fits(D.Fit.sort(g), x)), Cd.Atom.val(D.Env.defs(E), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), E), k,
    s => e => k2 => level.has(Ps.Atom.lv(ls, a), E, env, x => R.True(D.Val.fits(D.Fit.sort(g), x)), Cd.Atom.val(D.Env.defs(E), xs, a), s, Se.atom.known(a, ls, xs, E, env, s, h, e),
      x => q => i => Se.level.gives(Ps.Atom.lv(ls, a), E, env, x, s, q, g, k2, i)))

def atom.list(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, +h: Re.Lvs.are(ls, E, env, xs), k: R.True(K.Sh.is_list(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls))))) ->
  Has(x => R.True(Ks.Val.are_terms(x)), Cd.Atom.val(D.Env.defs(E), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), E):
  list.use(K.Atom.sh(a, D.Env.defs(E), Re.Lvs.shs(ls)), Has(x => R.True(Ks.Val.are_terms(x)), Cd.Atom.val(D.Env.defs(E), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), E), k,
    s => e => k2 => level.has(Ps.Atom.lv(ls, a), E, env, x => R.True(Ks.Val.are_terms(x)), Cd.Atom.val(D.Env.defs(E), xs, a), s, Se.atom.known(a, ls, xs, E, env, s, h, e),
      x => q => i => Se.level.list(Ps.Atom.lv(ls, a), E, env, x, s, q, k2, i)))

# Here
# ----

# what is known where the block and K start with an instruction
def here.use(-c: Cd.Code, -ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, -x: R.Cx, -n0: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -G: Type, h: C.Here(c, ls, n, g, x, n0, env, fs),
  f: @+m: Nat -> @+xs: Cd.Val -> @+kf: List<&2, Cd.Frame> -> @+l: R.True(Nat.is_le(n0, m)) -> @+e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{c, xs, kf}} : Cd.Step} ->
    @+a: Re.Lvs.are(ls, R.Cx.env(x), env, xs) -> @+s: {Fl.Val.length(env) == n : Nat} -> @+b: N.Below(R.Cx.env(x), g, fs, kf) -> G) -> G:
  match h:
    case Tuple{+m, Tuple{+xs, Tuple{+kf, Tuple{l, Tuple{e, Tuple{a, Tuple{s, b}}}}}}}:
      f(m)(xs)(kf)(l)(e)(a)(s)(b)

# Ends
# ----

# the value v of an atom of K is one that the block has too
def ret.rets(+a: Cd.Atom, +x: R.Cx, +g: Bool, +n0: Nat, -w: Maybe<&2, Fl.Val>, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.ret{a}, xs, kf}} : Cd.Step}, +b: N.Below(R.Cx.env(x), g, fs, kf), -q: Nat,
  h: Has(y => R.True(D.Val.fits(D.Fit.sort(g), y)), Cd.Atom.val(R.Cx.defs(x), xs, a), w, R.Cx.env(x))) ->
  Sigma<&2, &2, Fl.Val, v => R.P2({w == Some{v} : Maybe<&2, Fl.Val>}, N.Alt(N.Rets(x, n0, v, fs), N.Pops(fs, x, n0, q, v)))>:
  match h:
    case Tuple{+y, Tuple{+u, Tuple{+i, Tuple{+j, Tuple{d, t}}}}}:
      (u, (j, (True{}, (y, (kf, (g, (d, (t, (b, Sk.gets.now(x, n0, m, Cd.State{Cd.Code.ret{a}, xs, kf}, Cd.Step.ret(y, kf), 4n, R.Hands(y, kf), l, e,
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, v => Cd.Step.ret(v, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, i),
        Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Nat>, z => Some{Nat.add(Sp.Maybe.words(z), Sp.Frames.words(kf))}, Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, i)))))))))))

def ret.right(+a: Cd.Atom, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, +k: R.True(K.Sh.gives(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)), g)), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  h: C.Here(Cd.Code.ret{a}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.ret{C.Atom.at(ls, a)}, env, fs}):
  here.use(Cd.Code.ret{a}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.ret{C.Atom.at(ls, a)}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Kt.end(p, x, n0, q, Fl.State{Fl.Code.ret{C.Atom.at(ls, a)}, env, fs},
      ret.rets(a, x, g, n0, Fl.Atom.val(env, C.Atom.at(ls, a)), env, fs, m, xs, kf, l, e, b, q, atom.gives(a, ls, xs, R.Cx.env(x), env, g, i, k))))

# Ends that take terms
# --------------------

# the atom has the value y, and F says something of it
def Holds(-F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -x: R.Cx, -env: Fl.Val, -a: Fl.Atom) -> Data:
  Sigma<&2, &2, Cd.Val, y => R.P3({v == Some{y} : Maybe<&2, Cd.Val>}, R.Atom.is(R.Cx.env(x), env, a, y), F(y))>

def holds.of(-F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -x: R.Cx, -env: Fl.Val, -a: Fl.Atom, h: Has(F, v, Fl.Atom.val(env, a), R.Cx.env(x))) -> Holds(F, v, x, env, a):
  match h:
    case Tuple{+y, Tuple{+u, Tuple{i, Tuple{j, Tuple{d, t}}}}}:
      (y, (i, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, j) : R.Is(D.Vals.den(_, R.Cx.env(x)), y); d), t)))

def term.at(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +x: R.Cx, +env: Fl.Val, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), k: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls))))) ->
  Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, C.Atom.at(ls, a)):
  holds.of(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, C.Atom.at(ls, a), atom.gives(a, ls, xs, R.Cx.env(x), env, False{}, i, k))

def list.at(+a: Cd.Atom, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +x: R.Cx, +env: Fl.Val, +i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), k: R.True(K.Sh.is_list(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls))))) ->
  Holds(y => R.True(Ks.Val.are_terms(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, C.Atom.at(ls, a)):
  holds.of(y => R.True(Ks.Val.are_terms(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, C.Atom.at(ls, a), atom.list(a, ls, xs, R.Cx.env(x), env, i, k))

def below.term(+g: Bool, -x: R.Cx, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, e: K.False(g), b: N.Below(R.Cx.env(x), g, fs, kf)) -> N.Below(R.Cx.env(x), False{}, fs, kf):
  %e : N.Below(R.Cx.env(x), _, fs, kf)
  b

def eval.end(+a: Cd.Atom, +x: R.Cx, +n0: Nat, -env: Fl.Val, -b: Fl.Atom, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.eval{a}, xs, kf}} : Cd.Step}, w: N.Below(R.Cx.env(x), False{}, fs, kf), h: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, b)) ->
  Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, List<&2, Cd.Frame>, kf => R.P3(N.Term(x, env, b, u), N.Below(R.Cx.env(x), False{}, fs, kf), N.Gets(x, n0, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)))>>:
  match h:
    case Tuple{+y, Tuple{+i, Tuple{d, t}}}:
      (y, (kf, ((d, t), (w, Sk.gets.now(x, n0, m, Cd.State{Cd.Code.eval{a}, xs, kf}, Cd.Step.eval(y, kf), 0n, R.Hands(y, kf), l, e,
        Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, v => Cd.Step.eval(v, kf)), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, i),
        Equal.cong(Maybe<&2, Cd.Val>, Maybe<&2, Nat>, z => Some{Nat.add(Sp.Maybe.words(z), Sp.Frames.words(kf))}, Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, i))))))

def eval.right(+a: Cd.Atom, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, k: K.P2(K.False(g), K.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls))))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  h: C.Here(Cd.Code.eval{a}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.eval{C.Atom.at(ls, a)}, env, fs}):
  (+gf, +kt) = k
  here.use(Cd.Code.eval{a}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.eval{C.Atom.at(ls, a)}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Kt.end(p, x, n0, q, Fl.State{Fl.Code.eval{C.Atom.at(ls, a)}, env, fs},
      eval.end(a, x, n0, env, C.Atom.at(ls, a), fs, m, xs, kf, l, e, below.term(g, x, fs, kf, gf, b), term.at(a, ls, xs, x, env, i, kt))))

# two operands
def two.step(-m: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, +u: Cd.Val, +v: Cd.Val, -f: Cd.Val -> Cd.Val -> Cd.Step, i: {m == Some{u} : Maybe<&2, Cd.Val>}, j: {m2 == Some{v} : Maybe<&2, Cd.Val>}) -> {Cd.Step.with2(m, m2, f) == f(u, v) : Cd.Step}:
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{u}, i) : {Cd.Step.with2(_, m2, f) == f(u, v) : Cd.Step}
  %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{v}, j) : {Cd.Step.with2(Some{u}, _, f) == f(u, v) : Cd.Step}
  {==}

def two.words(-m: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, i: {m == Some{u} : Maybe<&2, Cd.Val>}, j: {m2 == Some{v} : Maybe<&2, Cd.Val>}) ->
  {Some{Nat.add(Nat.add(Sp.Maybe.words(m), Sp.Maybe.words(m2)), Sp.Frames.words(kf))} == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{u}, i) : {Some{Nat.add(Nat.add(Sp.Maybe.words(_), Sp.Maybe.words(m2)), Sp.Frames.words(kf))} == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))} : Maybe<&2, Nat>}
  %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{v}, j) : {Some{Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Maybe.words(_)), Sp.Frames.words(kf))} == Some{Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))} : Maybe<&2, Nat>}
  Equal.cong(Nat, Maybe<&2, Nat>, z => Some{z}, Nat.add(Nat.add(Sp.Val.words(u, False{}), Sp.Val.words(v, False{})), Sp.Frames.words(kf)), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)),
    Ktp.add.assoc(Sp.Val.words(u, False{}), Sp.Val.words(v, False{}), Sp.Frames.words(kf)))

def app.end(+d: Bool, +a: Cd.Atom, +a2: Cd.Atom, +x: R.Cx, +n0: Nat, -env: Fl.Val, -b: Fl.Atom, -b2: Fl.Atom, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.app{d, a, a2}, xs, kf}} : Cd.Step}, w: N.Below(R.Cx.env(x), False{}, fs, kf), h: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, b),
  h2: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a2), x, env, b2)) ->
  Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P5(N.Term(x, env, b, u), N.Term(x, env, b2, v), N.Below(R.Cx.env(x), False{}, fs, kf), N.Gets(x, n0, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Had(x, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), kf))>>>:
  match h h2:
    case Tuple{+u, Tuple{+i, Tuple{r1, t1}}} Tuple{+v, Tuple{+j, Tuple{r2, t2}}}:
      (u, (v, (kf, ((r1, t1), ((r2, t2), (w, (Sk.gets.now(x, n0, m, Cd.State{Cd.Code.app{d, a, a2}, xs, kf}, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), l, e,
        two.step(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, u => v => Cd.Step.app(R.Cx.defs(x), d, u, v, kf), i, j),
        two.words(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, kf, i, j)), Kt.had.now(x, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), m, Cd.Code.app{d, a, a2}, xs, kf, e))))))))

def app.right(+d: Bool, +a: Cd.Atom, +a2: Cd.Atom, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, k: K.P3(K.False(g), K.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.True(K.Sh.is_term(K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls))))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: C.Here(Cd.Code.app{d, a, a2}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.app{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}):
  (+gf, (+kt, +kt2)) = k
  here.use(Cd.Code.app{d, a, a2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.app{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Kt.end(p, x, n0, q, Fl.State{Fl.Code.app{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs},
      app.end(d, a, a2, x, n0, env, C.Atom.at(ls, a), C.Atom.at(ls, a2), fs, m, xs, kf, l, e, below.term(g, x, fs, kf, gf, b), term.at(a, ls, xs, x, env, i, kt), term.at(a2, ls, xs, x, env, i, kt2))))

def apply.end(+d: Bool, +a: Cd.Atom, +a2: Cd.Atom, +x: R.Cx, +n0: Nat, -env: Fl.Val, -b: Fl.Atom, -b2: Fl.Atom, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.apply{d, a, a2}, xs, kf}} : Cd.Step}, w: N.Below(R.Cx.env(x), False{}, fs, kf), h: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, b),
  h2: Holds(y => R.True(Ks.Val.are_terms(y)), Cd.Atom.val(R.Cx.defs(x), xs, a2), x, env, b2)) ->
  Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P6(N.Term(x, env, b, u), R.Atom.is(R.Cx.env(x), env, b2, v), R.True(Ks.Val.are_terms(v)), N.Below(R.Cx.env(x), False{}, fs, kf), N.Gets(x, n0, Cd.Step.apply(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Had(x, Cd.Step.apply(R.Cx.defs(x), d, u, v, kf), kf))>>>:
  match h h2:
    case Tuple{+u, Tuple{+i, Tuple{r1, t1}}} Tuple{+v, Tuple{+j, Tuple{r2, t2}}}:
      (u, (v, (kf, ((r1, t1), (r2, (t2, (w, (Sk.gets.now(x, n0, m, Cd.State{Cd.Code.apply{d, a, a2}, xs, kf}, Cd.Step.apply(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), l, e,
        two.step(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, u => v => Cd.Step.apply(R.Cx.defs(x), d, u, v, kf), i, j),
        two.words(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, kf, i, j)), Kt.had.now(x, Cd.Step.apply(R.Cx.defs(x), d, u, v, kf), m, Cd.Code.apply{d, a, a2}, xs, kf, e)))))))))

def apply.right(+d: Bool, +a: Cd.Atom, +a2: Cd.Atom, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, k: K.P3(K.False(g), K.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.True(K.Sh.is_list(K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls))))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: C.Here(Cd.Code.apply{d, a, a2}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.apply{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}):
  (+gf, (+kt, +kt2)) = k
  here.use(Cd.Code.apply{d, a, a2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.apply{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Kt.end(p, x, n0, q, Fl.State{Fl.Code.apply{d, C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs},
      apply.end(d, a, a2, x, n0, env, C.Atom.at(ls, a), C.Atom.at(ls, a2), fs, m, xs, kf, l, e, below.term(g, x, fs, kf, gf, b), term.at(a, ls, xs, x, env, i, kt), list.at(a2, ls, xs, x, env, i, kt2))))

def min.end(+a: Cd.Atom, +a2: Cd.Atom, +x: R.Cx, +n0: Nat, -env: Fl.Val, -b: Fl.Atom, -b2: Fl.Atom, -fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.min{a, a2}, xs, kf}} : Cd.Step}, w: N.Below(R.Cx.env(x), False{}, fs, kf), h: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a), x, env, b),
  h2: Holds(y => R.True(Ks.Val.is_term(y)), Cd.Atom.val(R.Cx.defs(x), xs, a2), x, env, b2)) ->
  Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => Sigma<&2, &2, List<&2, Cd.Frame>, kf =>
    R.P5(N.Term(x, env, b, u), N.Term(x, env, b2, v), N.Below(R.Cx.env(x), False{}, fs, kf), N.Gets(x, n0, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), R.Had(x, Cd.Step.min(u, v, kf), kf))>>>:
  match h h2:
    case Tuple{+u, Tuple{+i, Tuple{r1, t1}}} Tuple{+v, Tuple{+j, Tuple{r2, t2}}}:
      (u, (v, (kf, ((r1, t1), ((r2, t2), (w, (Sk.gets.now(x, n0, m, Cd.State{Cd.Code.min{a, a2}, xs, kf}, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), l, e,
        two.step(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, u => v => Cd.Step.min(u, v, kf), i, j),
        two.words(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, a2), u, v, kf, i, j)), Kt.had.now(x, Cd.Step.min(u, v, kf), m, Cd.Code.min{a, a2}, xs, kf, e))))))))

def min.right(+a: Cd.Atom, +a2: Cd.Atom, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, k: K.P3(K.False(g), K.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), K.True(K.Sh.is_term(K.Atom.sh(a2, R.Cx.defs(x), Re.Lvs.shs(ls))))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: C.Here(Cd.Code.min{a, a2}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.min{C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}):
  (+gf, (+kt, +kt2)) = k
  here.use(Cd.Code.min{a, a2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.min{C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Kt.end(p, x, n0, q, Fl.State{Fl.Code.min{C.Atom.at(ls, a), C.Atom.at(ls, a2)}, env, fs},
      min.end(a, a2, x, n0, env, C.Atom.at(ls, a), C.Atom.at(ls, a2), fs, m, xs, kf, l, e, below.term(g, x, fs, kf, gf, b), term.at(a, ls, xs, x, env, i, kt), term.at(a2, ls, xs, x, env, i, kt2))))

# K is stuck
def stuck.right(-p: Fs.Prog, +x: R.Cx, -ls: List<&2, Ps.Lv>, -n: Nat, +g: Bool, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: C.Here(Cd.Code.stuck{}, ls, n, g, x, n0, env, fs)) -> N.Runs(p, x, n0, q, Fl.State{Fl.Code.stuck{}, env, fs}):
  here.use(Cd.Code.stuck{}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fl.Code.stuck{}, env, fs}), h, m => xs => kf => l => e => i => s => b =>
    Sk.stuck.runs(p, x, n0, q, env, fs, ((1n+m, Ru.at.next(x, m, Cd.State{Cd.Code.stuck{}, xs, kf}, e)), Kt.stands.of(x, g, fs, kf, b, Kt.made.now(x, m, Cd.Code.stuck{}, xs, kf, e)))))
