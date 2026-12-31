# flat: the instructions that make a site
# =======================================
#
# K pushes a frame, or makes a function or a thunk, with a code of its own. The block does the
# same with the block that this code has, and with the values that it captures
# (run_step_held.bend).

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_takes.bend as Tk2
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/code_two.bend as Two
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/tab_nat.bend as Tn
import ../../Drive/proofs/call_goes.bend as Go
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_shapes.bend as Sh
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi
import ./run_step_held.bend as He

# The block of a site
# -------------------

# E has the block g of a site of the way w, with the code f and the levels ls. l: it waits for
# a list; e: it ends with one
def Owned(-E: D.Env, -g: Nt.Fn, -w: Fl.Way, -f: Cd.Code, -ls: List<&2, Ps.Lv>, -l: Bool, -e: Bool) -> Data:
  R.P3({D.Spec.at(E, g) == Some{Ps.Way.tpl(w, f, ls)} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, g) == D.Fit.of{l, Ps.Held.sizes(ls)} : D.Fit}, {N.Fn.gives(E, g) == Ps.Way.gives(w, e) : Bool})

# the function of a site is the one that K makes
def fun.is(+E: D.Env, +g: Nt.Fn, +q: Bool, +f: Cd.Code, +ms: List<&2, Ps.Lv>, -e: Bool, +env: Fl.Val, +X: Cd.Val, +V: Fl.Val, o: Owned(E, g, Fl.Way.fun{q}, f, Ps.Held.levels(ms, 1n), False{}, e), h: He.All(ms, E, env, X), +d: R.Is(D.Val.den(E, V), He.Take(ms, X))) ->
  R.Is(D.Val.den(E, Fl.Val.fun{g, V}), Cd.Val.fun{q, f, X}):
  (a, (b, _)) = o
  +kd = D.Env.defs(E)
  +ls = Ps.Held.levels(ms, 1n)
  +Y = He.Take(ms, X)
  +v = {Cd.Val.fun{q, f, X} : Cd.Val}
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{Ps.Way.tpl(Fl.Way.fun{q}, f, ls)}, a) : R.Is(D.Fun.den(_, kd, D.Fn.gets(E, g), V, D.Val.den(E, V)), v)
  %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.of{False{}, Ps.Held.sizes(ls)}, b) : R.Is(D.Fun.den(Some{Ps.Way.tpl(Fl.Way.fun{q}, f, ls)}, kd, _, V, D.Val.den(E, V)), v)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, V), Some{Y}, d) : R.Is(D.Fun.den(Some{Ps.Way.tpl(Fl.Way.fun{q}, f, ls)}, kd, D.Fit.of{False{}, Ps.Held.sizes(ls)}, V, _), v)
  He.fun.den(q, f, ls, kd, V, Y, X, He.gets.of(ms, 1n, E, env, Con{None{}, D.Rho.of(Y)}, X, V, h, d, Go.past.zero(D.Rho.of(Y))))

# so is the thunk
def exp.is(+E: D.Env, +g: Nt.Fn, +f: Cd.Code, +ms: List<&2, Ps.Lv>, -e: Bool, +env: Fl.Val, +X: Cd.Val, +V: Fl.Val, o: Owned(E, g, Fl.Way.exp{}, f, Ps.Held.levels(ms, 0n), False{}, e), h: He.All(ms, E, env, X), +d: R.Is(D.Val.den(E, V), He.Take(ms, X))) ->
  R.Is(D.Val.den(E, Fl.Val.exp{g, V}), Cd.Val.exp{f, X}):
  (a, (b, _)) = o
  +kd = D.Env.defs(E)
  +ls = Ps.Held.levels(ms, 0n)
  +Y = He.Take(ms, X)
  +v = {Cd.Val.exp{f, X} : Cd.Val}
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{Ps.Way.tpl(Fl.Way.exp{}, f, ls)}, a) : R.Is(D.Exp.den(_, kd, D.Fn.gets(E, g), V, D.Val.den(E, V)), v)
  %Equal.sym(D.Fit, D.Fn.gets(E, g), D.Fit.of{False{}, Ps.Held.sizes(ls)}, b) : R.Is(D.Exp.den(Some{Ps.Way.tpl(Fl.Way.exp{}, f, ls)}, kd, _, V, D.Val.den(E, V)), v)
  %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, V), Some{Y}, d) : R.Is(D.Exp.den(Some{Ps.Way.tpl(Fl.Way.exp{}, f, ls)}, kd, D.Fit.of{False{}, Ps.Held.sizes(ls)}, V, _), v)
  He.exp.den(f, ls, kd, V, Y, X, He.gets.of(ms, 0n, E, env, D.Rho.of(Y), X, V, h, d, Go.past.zero(D.Rho.of(Y))))

def same.bool(b: Bool) -> R.True(Cd.Bool.is_eq(b, b)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the frame of a site, on frames that take what it ends with
def frame.below(+E: D.Env, +g: Nt.Fn, +f: Cd.Code, +ms: List<&2, Ps.Lv>, +l: Bool, +e: Bool, +env: Fl.Val, +X: Cd.Val, +V: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, o: Owned(E, g, Fl.Way.frame{}, f, Ps.Held.levels(ms, 1n), l, e), h: He.All(ms, E, env, X),
  +d: R.Is(D.Val.den(E, V), He.Take(ms, X)), lw: {Dr.List.waits(f, D.Val.count(X)) == l : Bool}, b: N.Below(E, e, fs, kf)) -> N.Below(E, l, Con{Fl.Frame{g, V}, fs}, Con{Cd.Frame{f, X}, kf}):
  (a, (+b1, c)) = o
  (b2, t) = b
  +kd = D.Env.defs(E)
  +ls = Ps.Held.levels(ms, 1n)
  +Y = He.Take(ms, X)
  +hs = {Con{Cd.Frame{f, X}, kf} : List<&2, Cd.Frame>}
  +l0 = {D.Fit.of{l, Ps.Held.sizes(ls)} : D.Fit}
  +tp = Ps.Way.tpl(Fl.Way.frame{}, f, ls)
  +k = {(%Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, g), Some{tp}, a) : {D.Frame.den(_, kd, D.Fn.gets(E, g), V, D.Val.den(E, V), D.Stack.den(E, fs)) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>};
    %Equal.sym(D.Fit, D.Fn.gets(E, g), l0, b1) : {D.Frame.den(Some{tp}, kd, _, V, D.Val.den(E, V), D.Stack.den(E, fs)) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>};
    %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, V), Some{Y}, d) : {D.Frame.den(Some{tp}, kd, l0, V, _, D.Stack.den(E, fs)) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>};
    %Equal.sym(Maybe<&2, List<&2, Cd.Frame>>, D.Stack.den(E, fs), Some{kf}, b2) : {D.Frame.den(Some{tp}, kd, l0, V, Some{Y}, _) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>};
    He.frame.den(f, ls, l, kd, V, Y, X, kf, He.gets.of(ms, 1n, E, env, Con{None{}, D.Rho.of(Y)}, X, V, h, d, Go.past.zero(D.Rho.of(Y))))) : {D.Stack.den(E, Con{Fl.Frame{g, V}, fs}) == Some{hs} : Maybe<&2, List<&2, Cd.Frame>>}}
  (k, Tk2.con(E, g, V, fs, hs, l, (%Equal.sym(D.Fit, D.Fn.gets(E, g), l0, b1) : {D.Fit.waits(_) == l : Bool}; {==}), k, lw, (%Equal.sym(Bool, N.Fn.gives(E, g), e, c) : R.True(N.Stack.takes(E, fs, _)); t)))

# Frames
# ------

def vals.count(m: Maybe<&2, Cd.Val>, k: Maybe<&2, Cd.Val>, -n: Nat, -X: Cd.Val, h: {Cd.Atom.vals.con(m, k) == Some{X} : Maybe<&2, Cd.Val>}, ih: @+Y: Cd.Val -> @e: {k == Some{Y} : Maybe<&2, Cd.Val>} -> {D.Val.count(Y) == n : Nat}) -> {D.Val.count(X) == 1n+n : Nat}:
  match m k:
    case Some{+u} Some{+us}:
      %Tk.some.inj(Cd.Val, Cd.Val.con{u, us}, X, h) : {D.Val.count(_) == 1n+n : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, D.Val.count(us), n, ih(us)({==}))
    case Some{_} None{}:
      Tk.none.some(Cd.Val, {D.Val.count(X) == 1n+n : Nat}, X, h)
    case None{} _:
      Tk.none.some(Cd.Val, {D.Val.count(X) == 1n+n : Nat}, X, h)

# as many values as atoms
def atoms.count(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +xs: Cd.Val, -X: Cd.Val, h: {Cd.Atom.vals(kd, xs, as) == Some{X} : Maybe<&2, Cd.Val>}) -> {D.Val.count(X) == List.length(&2, Cd.Atom, as) : Nat}:
  match as:
    case Nil{}:
      %Tk.some.inj(Cd.Val, Cd.Val.nil{}, X, h) : {D.Val.count(_) == 0n : Nat}
      {==}
    case Con{+a, +rest}:
      vals.count(Cd.Atom.val(kd, xs, a), Cd.Atom.vals(kd, xs, rest), List.length(&2, Cd.Atom, rest), X, h, +Y => e => atoms.count(rest, kd, xs, Y, e))

# lw: the frame waits for a list exactly when the code after it gives one
def push.go(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +d: Fl.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +eg: {Ps.Code.gives(f) == g : Bool}, o: Owned(R.Cx.env(x), site, Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.push{f, as, c2}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat},
  +b0: N.Below(R.Cx.env(x), g, fs, kf), +X: Cd.Val, +eX: {Cd.Atom.vals(R.Cx.defs(x), xs, as) == Some{X} : Maybe<&2, Cd.Val>}, h: He.All(Ps.Atoms.lvs(ls, as), R.Cx.env(x), env, X),
  +V: Fl.Val, eV: {Fl.Atom.vals(env, C.Held.atoms(Ps.Atoms.lvs(ls, as))) == Some{V} : Maybe<&2, Fl.Val>}, dV: R.Is(D.Val.den(R.Cx.env(x), V), He.Take(Ps.Atoms.lvs(ls, as), X)),
  lw: {Dr.List.waits(f, List.length(&2, Cd.Atom, as)) == Ps.Code.gives(c2) : Bool}, k: @+fs2: List<&2, Fl.Frame> -> @here: C.Here(c2, ls, n, Ps.Code.gives(c2), x, n0, env, fs2) -> N.Runs(p, x, n0, q, Fl.State{d, env, fs2})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(d, c => Fl.Code.push{site, C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}), env, fs}):
  +ms = Ps.Atoms.lvs(ls, as)
  +cs = C.Held.atoms(ms)
  +fs2 = {Con{Fl.Frame{site, V}, fs} : List<&2, Fl.Frame>}
  +kf2 = {Con{Cd.Frame{f, X}, kf} : List<&2, Cd.Frame>}
  +h2 = {k(fs2)(Bi.here.next(c2, ls, n, Ps.Code.gives(c2), x, n0, env, fs2, m, Cd.State{Cd.Code.push{f, as, c2}, xs, kf}, xs, kf2, l, e,
    Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, vs => Cd.Step.next{Cd.State{c2, xs, Con{Cd.Frame{f, vs}, kf}}}), Cd.Atom.vals(R.Cx.defs(x), xs, as), Some{X}, eX), i, s,
    frame.below(R.Cx.env(x), site, f, ms, Ps.Code.gives(c2), Ps.Code.gives(f), env, X, V, fs, kf, o, h, dV, (%Equal.sym(Nat, D.Val.count(X), List.length(&2, Cd.Atom, as), atoms.count(as, R.Cx.defs(x), xs, X, eX)) : {Dr.List.waits(f, _) == Ps.Code.gives(c2) : Bool}; lw), (%Equal.sym(Bool, Ps.Code.gives(f), g, eg) : N.Below(R.Cx.env(x), _, fs, kf); b0)))) : N.Runs(p, x, n0, q, Fl.State{d, env, fs2})}
  Sk.with.runs(d, c => Fl.Code.push{site, cs, c}, p, x, n0, q, env, fs, env, fs2, h2,
    Sk.quiet(p, x, n0, q, Fl.State{Fl.Code.push{site, cs, d}, env, fs}, Fl.State{d, env, fs2},
      Equal.cong(Maybe<&2, Fl.Val>, Fl.Step, z => Fl.Step.with(z, vs => Fl.Step.next{Fl.State{d, env, Con{Fl.Frame{site, vs}, fs}}}), Fl.Atom.vals(env, cs), Some{V}, eV), {==}, {==}, h2), z => Kt.stands.of(x, g, fs, kf, b0, Kt.made.now(x, m, Cd.Code.push{f, as, c2}, xs, kf, e)))

def vals.use.at(-as: List<&2, Fl.Atom>, -E: D.Env, -env: Fl.Val, -Y: Cd.Val, a: He.Vals(as, E, env, Y), -G: Type, f: @+V: Fl.Val -> @+b: {Fl.Atom.vals(env, as) == Some{V} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, V), Y) -> G) -> G:
  (+V, (b, d)) = a
  f(V)(b)(d)

def vals.use.of(+ms: List<&2, Ps.Lv>, -v: Maybe<&2, Cd.Val>, +E: D.Env, +env: Fl.Val, -G: Type, a: He.Alls(ms, v, E, env),
  f: @+X: Cd.Val -> @+a: {v == Some{X} : Maybe<&2, Cd.Val>} -> @+h: He.All(ms, E, env, X) -> @+V: Fl.Val -> @+b: {Fl.Atom.vals(env, C.Held.atoms(ms)) == Some{V} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, V), He.Take(ms, X)) -> G) -> G:
  (+X, (e, +h)) = a
  vals.use.at(C.Held.atoms(ms), E, env, He.Take(ms, X), He.vals.take(ms, E, env, X, h), G, f(X)(e)(h))

# the captured values of a site
def vals.use(+as: List<&2, Cd.Atom>, +ls: List<&2, Ps.Lv>, +xs: Cd.Val, +E: D.Env, +env: Fl.Val, -vs: List<&2, K.Sh>, -G: Type, +i: Re.Lvs.are(ls, E, env, xs), e: {K.Atoms.held(as, D.Env.defs(E), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  f: @+X: Cd.Val -> @+a: {Cd.Atom.vals(D.Env.defs(E), xs, as) == Some{X} : Maybe<&2, Cd.Val>} -> @+h: He.All(Ps.Atoms.lvs(ls, as), E, env, X) -> @+V: Fl.Val ->
    @+b: {Fl.Atom.vals(env, C.Held.atoms(Ps.Atoms.lvs(ls, as))) == Some{V} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, V), He.Take(Ps.Atoms.lvs(ls, as), X)) -> G) -> G:
  vals.use.of(Ps.Atoms.lvs(ls, as), Cd.Atom.vals(D.Env.defs(E), xs, as), E, env, G, He.alls.of(as, ls, xs, E, env, vs, i, e), f)

# LEMMA. d: the code of the block after the frame is pushed
def push.right(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +d: Fl.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, -vs: List<&2, K.Sh>, +ea: {K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}, +eg: {Ps.Code.gives(f) == g : Bool},
  +o: Owned(R.Cx.env(x), site, Fl.Way.frame{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), Ps.Code.gives(c2), Ps.Code.gives(f)), +lw: K.Waits(f, List.length(&2, Cd.Atom, as), Ps.Code.gives(c2)), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.push{f, as, c2}, ls, n, g, x, n0, env, fs),
  k: @+fs2: List<&2, Fl.Frame> -> @here: C.Here(c2, ls, n, Ps.Code.gives(c2), x, n0, env, fs2) -> N.Runs(p, x, n0, q, Fl.State{d, env, fs2})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(d, c => Fl.Code.push{site, C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}), env, fs}):
  En.here.use(Cd.Code.push{f, as, c2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(d, c => Fl.Code.push{site, C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    vals.use(as, ls, xs, R.Cx.env(x), env, vs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(d, c => Fl.Code.push{site, C.Held.atoms(Ps.Atoms.lvs(ls, as)), c}), env, fs}), i, ea, X => eX => h => V => eV => dV =>
      push.go(f, as, c2, d, site, p, x, ls, n, g, eg, o, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, X, eX, h, V, eV, dV, lw, k)))

# Functions and thunks
# --------------------
#
# The block ends with the new value, and so does K after one more step.

# K has the new value after its levels
def last.val(ls: List<&2, Ps.Lv>, +xs: Cd.Val, +y: Cd.Val, +E: D.Env, -env: Fl.Val, h: Re.Lvs.are(ls, E, env, xs)) -> {Cd.Val.at(Cd.Val.snoc(xs, y), List.length(&2, Ps.Lv, ls)) == Some{y} : Maybe<&2, Cd.Val>}:
  match ls:
    case Nil{}:
      Se.nil.use(xs, E, env, z => {Cd.Val.at(Cd.Val.snoc(z, y), 0n) == Some{y} : Maybe<&2, Cd.Val>}, h, {==})
    case Con{+l, +rest}:
      Se.con.use(xs, l, rest, E, env, z => {Cd.Val.at(Cd.Val.snoc(z, y), 1n+List.length(&2, Ps.Lv, rest)) == Some{y} : Maybe<&2, Cd.Val>}, h, x => ys => a => b => last.val(rest, ys, y, E, env, b))

# the value w of the block is right, wherever it has it
def Ends(-w: Fl.Val, -x: R.Cx, -n0: Nat, -q: Nat, -fs: List<&2, Fl.Frame>) -> Type:
  @-v: Maybe<&2, Fl.Val> -> @+e: {v == Some{w} : Maybe<&2, Fl.Val>} -> Sigma<&2, &2, Fl.Val, u => R.P2({v == Some{u} : Maybe<&2, Fl.Val>}, N.Alt(N.Rets(x, n0, u, fs), N.Pops(fs, x, n0, q, u)))>

# the constant w0 when the block captures nothing, else what the operation o makes
def hold.runs(cs: List<&2, Fl.Atom>, +w0: Fl.Val, +w: Fl.Val, +o: Fl.Op, +n: Nat, +p: Fs.Prog, +x: R.Cx, -n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +s: {Fl.Val.length(env) == n : Nat}, zero: @e: {cs == Nil{} : List<&2, Fl.Atom>} -> {w0 == w : Fl.Val},
  run: {Fl.Op.run(o, env) == Some{w} : Maybe<&2, Fl.Val>}, fine: {Fl.Op.is_fine(o, env) == True{} : Bool}, words: {0n == Fs.State.words(Fl.State{Fl.Code.op{o, Fl.Code.ret{Fl.Atom.loc{n}}}, env, fs}) : Nat}, ends: Ends(w, x, n0, q, fs)) ->
  N.Runs(p, x, n0, q, Fl.State{C.Hold.code(cs, w0, o, n), env, fs}):
  match cs:
    case Nil{}:
      Kt.end(p, x, n0, q, Fl.State{Fl.Code.ret{Fl.Atom.imm{w0}}, env, fs}, ends(Some{w0})(Equal.cong(Fl.Val, Maybe<&2, Fl.Val>, z => Some{z}, w0, w, zero({==}))))
    case Con{_, _}:
      Op.op.runs(p, x, n0, q, o, Fl.Code.ret{Fl.Atom.loc{n}}, env, fs, w, fine, run, words, Kt.end(p, x, n0, q, Fl.State{Fl.Code.ret{Fl.Atom.loc{n}}, Fl.Val.snoc(env, w), fs},
        ends(Fl.Val.at(Fl.Val.snoc(env, w), n))(%s : {Fl.Val.at(Fl.Val.snoc(env, w), _) == Some{w} : Maybe<&2, Fl.Val>}; Two.last.at(env, w))))

# K ends with y, which w stands for
def ends.of(+c2: Cd.Code, +ls: List<&2, Ps.Lv>, +x: R.Cx, +g: Bool, eg: K.False(g), k: K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +s: Cd.State, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +y: Cd.Val, +w: Fl.Val, l: R.True(Nat.is_le(n0, m)),
  +e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, +st: {Cd.State.step(R.Cx.defs(x), s) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, y), kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +b0: N.Below(R.Cx.env(x), g, fs, kf), +t: R.True(Ks.Val.is_term(y)), +d: R.Is(D.Val.den(R.Cx.env(x), w), y)) -> Ends(w, x, n0, q, fs):
  +a = {Cd.Atom.loc{List.length(&2, Ps.Lv, ls)} : Cd.Atom}
  +ec = {Sh.last.is(c2, ls, k) : {c2 == Cd.Code.ret{a} : Cd.Code}}
  v => ev => En.ret.rets(a, x, False{}, n0, v, env, fs, 1n+m, Cd.Val.snoc(xs, y), kf, Tn.le.s(n0, m, l),
    Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.State.step(R.Cx.defs(x), s), Cd.Step.next{Cd.State{Cd.Code.ret{a}, Cd.Val.snoc(xs, y), kf}}, Ru.at.next(x, m, s, e), (%ec : {Cd.State.step(R.Cx.defs(x), s) == Cd.Step.next{Cd.State{_, Cd.Val.snoc(xs, y), kf}} : Cd.Step}; st)),
    En.below.term(g, x, fs, kf, eg, b0), q, (y, (w, (last.val(ls, xs, y, R.Cx.env(x), env, i), (ev, (d, t))))))

def nil.vals(-cs: List<&2, Fl.Atom>, -env: Fl.Val, +V: Fl.Val, e: {cs == Nil{} : List<&2, Fl.Atom>}, h: {Fl.Atom.vals(env, cs) == Some{V} : Maybe<&2, Fl.Val>}) -> {Fl.Val.nil{} == V : Fl.Val}:
  Tk.some.inj(Fl.Val, Fl.Val.nil{}, V, (%e : {Fl.Atom.vals(env, _) == Some{V} : Maybe<&2, Fl.Val>}; h))

# a site of a function or of a thunk: Kd says what its code fits, and that K ends with it
def Kept(-as: List<&2, Cd.Atom>, -c2: Cd.Code, -x: R.Cx, -ls: List<&2, Ps.Lv>, +g: Bool) -> Data:
  Sigma<&2, &2, List<&2, K.Sh>, vs => R.P3({K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>}, K.False(g), K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))))>

def kept.of(-as: List<&2, Cd.Atom>, -c2: Cd.Code, -x: R.Cx, -ls: List<&2, Ps.Lv>, +g: Bool, +vs: List<&2, K.Sh>, -A: Data, -B: Data, e: {K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>},
  k: K.P4(K.False(g), K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), A, B)) -> Kept(as, c2, x, ls, g):
  (a, (b, _)) = k
  (vs, (e, (a, b)))

def kept.use(-as: List<&2, Cd.Atom>, -c2: Cd.Code, -x: R.Cx, -ls: List<&2, Ps.Lv>, +g: Bool, -G: Type, h: Kept(as, c2, x, ls, g),
  f: @+vs: List<&2, K.Sh> -> @+ea: {K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{vs} : Maybe<&2, List<&2, K.Sh>>} -> @+eg: K.False(g) -> @+lt: K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))) -> G) -> G:
  (+vs, (ea, (eg, lt))) = h
  f(vs)(ea)(eg)(lt)

def clo.kept(-q0: Bool, -f: Cd.Code, +as: List<&2, Cd.Atom>, -c2: Cd.Code, +x: R.Cx, +ls: List<&2, Ps.Lv>, +g: Bool, h: K.Kd(Cd.Code.clo{q0, f, as, c2}, R.Cx.defs(x), Re.Lvs.shs(ls), g)) -> Kept(as, c2, x, ls, g):
  Sh.with.use(K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, R.Cx.defs(x), K.Shs.append(vs, [K.Sh.term{}]), False{})), Kept(as, c2, x, ls, g), h,
    vs => e => k => kept.of(as, c2, x, ls, g, vs, K.False(Ps.Code.gives(f)), K.Kd(f, R.Cx.defs(x), K.Shs.append(vs, [K.Sh.term{}]), False{}), e, k))

def exp.kept(-f: Cd.Code, +as: List<&2, Cd.Atom>, -c2: Cd.Code, +x: R.Cx, +ls: List<&2, Ps.Lv>, +g: Bool, h: K.Kd(Cd.Code.exp{f, as, c2}, R.Cx.defs(x), Re.Lvs.shs(ls), g)) -> Kept(as, c2, x, ls, g):
  Sh.with.use(K.Atoms.held(as, R.Cx.defs(x), Re.Lvs.shs(ls)), vs => K.P4(K.False(g), K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), K.False(Ps.Code.gives(f)), K.Kd(f, R.Cx.defs(x), vs, False{})), Kept(as, c2, x, ls, g), h,
    vs => e => k => kept.of(as, c2, x, ls, g, vs, K.False(Ps.Code.gives(f)), K.Kd(f, R.Cx.defs(x), vs, False{}), e, k))

def clo.go(+q0: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, -e0: Bool, eg: K.False(g), lt: K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), o: Owned(R.Cx.env(x), site, Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, e0),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.clo{q0, f, as, c2}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat},
  +b0: N.Below(R.Cx.env(x), g, fs, kf), +X: Cd.Val, eX: {Cd.Atom.vals(R.Cx.defs(x), xs, as) == Some{X} : Maybe<&2, Cd.Val>}, h: He.All(Ps.Atoms.lvs(ls, as), R.Cx.env(x), env, X),
  +V: Fl.Val, +eV: {Fl.Atom.vals(env, C.Held.atoms(Ps.Atoms.lvs(ls, as))) == Some{V} : Maybe<&2, Fl.Val>}, dV: R.Is(D.Val.den(R.Cx.env(x), V), He.Take(Ps.Atoms.lvs(ls, as), X))) ->
  N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.fun{site, Fl.Val.nil{}}, Fl.Op.fun{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}):
  +ms = Ps.Atoms.lvs(ls, as)
  +cs = C.Held.atoms(ms)
  +w = {Fl.Val.fun{site, V} : Fl.Val}
  +y = {Cd.Val.fun{q0, f, X} : Cd.Val}
  hold.runs(cs, Fl.Val.fun{site, Fl.Val.nil{}}, w, Fl.Op.fun{site, cs}, n, p, x, n0, q, env, fs, s, z => Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.fun{site, v}, Fl.Val.nil{}, V, nil.vals(cs, env, V, z, eV)),
    Equal.cong(Maybe<&2, Fl.Val>, Maybe<&2, Fl.Val>, z => Maybe.map(&2, Fl.Val, Fl.Val, v => Fl.Val.fun{site, v}, z), Fl.Atom.vals(env, cs), Some{V}, eV), {==}, {==},
    ends.of(c2, ls, x, g, eg, lt, n0, q, env, fs, m, Cd.State{Cd.Code.clo{q0, f, as, c2}, xs, kf}, xs, kf, y, w, l, e,
      Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.fun{q0, f, vs}), kf}}), Cd.Atom.vals(R.Cx.defs(x), xs, as), Some{X}, eX), i, b0, {==}, fun.is(R.Cx.env(x), site, q0, f, ms, e0, env, X, V, o, h, dV)))

def exp.go(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, -e0: Bool, eg: K.False(g), lt: K.Last(c2, K.Shs.length(Re.Lvs.shs(ls))), o: Owned(R.Cx.env(x), site, Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, e0),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.exp{f, as, c2}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat},
  +b0: N.Below(R.Cx.env(x), g, fs, kf), +X: Cd.Val, eX: {Cd.Atom.vals(R.Cx.defs(x), xs, as) == Some{X} : Maybe<&2, Cd.Val>}, h: He.All(Ps.Atoms.lvs(ls, as), R.Cx.env(x), env, X),
  +V: Fl.Val, +eV: {Fl.Atom.vals(env, C.Held.atoms(Ps.Atoms.lvs(ls, as))) == Some{V} : Maybe<&2, Fl.Val>}, dV: R.Is(D.Val.den(R.Cx.env(x), V), He.Take(Ps.Atoms.lvs(ls, as), X))) ->
  N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.exp{site, Fl.Val.nil{}}, Fl.Op.exp{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}):
  +ms = Ps.Atoms.lvs(ls, as)
  +cs = C.Held.atoms(ms)
  +w = {Fl.Val.exp{site, V} : Fl.Val}
  +y = {Cd.Val.exp{f, X} : Cd.Val}
  hold.runs(cs, Fl.Val.exp{site, Fl.Val.nil{}}, w, Fl.Op.exp{site, cs}, n, p, x, n0, q, env, fs, s, z => Equal.cong(Fl.Val, Fl.Val, v => Fl.Val.exp{site, v}, Fl.Val.nil{}, V, nil.vals(cs, env, V, z, eV)),
    Equal.cong(Maybe<&2, Fl.Val>, Maybe<&2, Fl.Val>, z => Maybe.map(&2, Fl.Val, Fl.Val, v => Fl.Val.exp{site, v}, z), Fl.Atom.vals(env, cs), Some{V}, eV), {==}, {==},
    ends.of(c2, ls, x, g, eg, lt, n0, q, env, fs, m, Cd.State{Cd.Code.exp{f, as, c2}, xs, kf}, xs, kf, y, w, l, e,
      Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, vs => Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, Cd.Val.exp{f, vs}), kf}}), Cd.Atom.vals(R.Cx.defs(x), xs, as), Some{X}, eX), i, b0, {==}, exp.is(R.Cx.env(x), site, f, ms, e0, env, X, V, o, h, dV)))

# LEMMA. e0: whether f ends with a list, which a function never does
def clo.right(+q0: Bool, +f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, -e0: Bool, kd: K.Kd(Cd.Code.clo{q0, f, as, c2}, R.Cx.defs(x), Re.Lvs.shs(ls), g),
  +o: Owned(R.Cx.env(x), site, Fl.Way.fun{q0}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 1n), False{}, e0), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.clo{q0, f, as, c2}, ls, n, g, x, n0, env, fs)) ->
  N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.fun{site, Fl.Val.nil{}}, Fl.Op.fun{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}):
  kept.use(as, c2, x, ls, g, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.fun{site, Fl.Val.nil{}}, Fl.Op.fun{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), clo.kept(q0, f, as, c2, x, ls, g, kd), vs => ea => eg => lt =>
    En.here.use(Cd.Code.clo{q0, f, as, c2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.fun{site, Fl.Val.nil{}}, Fl.Op.fun{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    vals.use(as, ls, xs, R.Cx.env(x), env, vs, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.fun{site, Fl.Val.nil{}}, Fl.Op.fun{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), i, ea, X => eX => h => V => eV => dV =>
      clo.go(q0, f, as, c2, site, p, x, ls, n, g, e0, eg, lt, o, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, X, eX, h, V, eV, dV))))

# LEMMA
def exp.right(+f: Cd.Code, +as: List<&2, Cd.Atom>, +c2: Cd.Code, +site: Nt.Fn, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, -e0: Bool, kd: K.Kd(Cd.Code.exp{f, as, c2}, R.Cx.defs(x), Re.Lvs.shs(ls), g),
  +o: Owned(R.Cx.env(x), site, Fl.Way.exp{}, f, Ps.Held.levels(Ps.Atoms.lvs(ls, as), 0n), False{}, e0), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.exp{f, as, c2}, ls, n, g, x, n0, env, fs)) ->
  N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.exp{site, Fl.Val.nil{}}, Fl.Op.exp{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}):
  kept.use(as, c2, x, ls, g, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.exp{site, Fl.Val.nil{}}, Fl.Op.exp{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), exp.kept(f, as, c2, x, ls, g, kd), vs => ea => eg => lt =>
    En.here.use(Cd.Code.exp{f, as, c2}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.exp{site, Fl.Val.nil{}}, Fl.Op.exp{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    vals.use(as, ls, xs, R.Cx.env(x), env, vs, N.Runs(p, x, n0, q, Fl.State{C.Hold.code(C.Held.atoms(Ps.Atoms.lvs(ls, as)), Fl.Val.exp{site, Fl.Val.nil{}}, Fl.Op.exp{site, C.Held.atoms(Ps.Atoms.lvs(ls, as))}, n), env, fs}), i, ea, X => eX => h => V => eV => dV =>
      exp.go(f, as, c2, site, p, x, ls, n, g, e0, eg, lt, o, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, X, eX, h, V, eV, dV))))
