# flat: the instructions that make a value
# ========================================
#
# K does one step, and the block does one operation. A lemma gets the run of the rest as a
# function (k): the code c2 of the block goes on right where K goes on with the code d.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/val_kit.bend as Vk
import ../../Drive/proofs/val_spec.bend as V
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/code_sym.bend as Sy
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/tab_nat.bend as Tn
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_step_env.bend as Se
import ./run_step_kit.bend as Sk
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op

# Going on
# --------

def IsTerm(y: Cd.Val) -> Data:
  R.True(Ks.Val.is_term(y))

def IsList(y: Cd.Val) -> Data:
  R.True(Ks.Val.are_terms(y))

def has.use(-F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -w: Maybe<&2, Fl.Val>, -E: D.Env, -G: Type, h: En.Has(F, v, w, E),
  f: @+y: Cd.Val -> @+u: Fl.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+e2: {w == Some{u} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, u), y) -> @+t: F(y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{+u, Tuple{e, Tuple{e2, Tuple{d, t}}}}}:
      f(y)(u)(e)(e2)(d)(t)

def fine.val(+E: D.Env, +u: Fl.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, u), y), t: IsTerm(y)) -> R.True(Fl.Val.is_term(u)):
  Equal.trans(Bool, Fl.Val.is_term(u), Ks.Val.is_term(y), True{}, V.val.term(E, u, y, d), t)

# K goes on with the code c2 after the step from the state s
def here.next(-c2: Cd.Code, -ls2: List<&2, Ps.Lv>, -n2: Nat, -g: Bool, +x: R.Cx, +n0: Nat, -env2: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +s: Cd.State, +xs2: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step},
  st: {Cd.State.step(R.Cx.defs(x), s) == Cd.Step.next{Cd.State{c2, xs2, kf}} : Cd.Step}, a: Re.Lvs.are(ls2, R.Cx.env(x), env2, xs2), ln: {Fl.Val.length(env2) == n2 : Nat}, b: N.Below(R.Cx.env(x), g, fs, kf)) -> C.Here(c2, ls2, n2, g, x, n0, env2, fs):
  (1n+m, (xs2, (kf, (Tn.le.s(n0, m, l), (Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), Cd.State.step(R.Cx.defs(x), s), Cd.Step.next{Cd.State{c2, xs2, kf}}, Ru.at.next(x, m, s, e), st), (a, (ln, b)))))))

# a new level at the end
def snoc.are(ls: List<&2, Ps.Lv>, +l: Ps.Lv, xs: Cd.Val, +y: Cd.Val, -E: D.Env, -env: Fl.Val, h: Re.Lvs.are(ls, E, env, xs), i: Re.Lv.is(l, E, env, y)) -> Re.Lvs.are(Ps.Lvs.append(ls, [l]), E, env, Cd.Val.snoc(xs, y)):
  match ls:
    case Nil{}:
      Se.nil.use(xs, E, env, z => Re.Lvs.are([l], E, env, Cd.Val.snoc(z, y)), h, (i, Unit{}))
    case Con{+l0, +rest}:
      Se.con.use(xs, l0, rest, E, env, z => Re.Lvs.are(Con{l0, Ps.Lvs.append(rest, [l])}, E, env, Cd.Val.snoc(z, y)), h, x0 => ys => a => r => (a, snoc.are(rest, l, ys, y, E, env, r, i)))

# the block has one value more, of the new level
def one.more(+ls: List<&2, Ps.Lv>, +l: Ps.Lv, +xs: Cd.Val, +y: Cd.Val, -E: D.Env, +env: Fl.Val, +w: Fl.Val, h: Re.Lvs.are(ls, E, env, xs), i: Re.Lv.is(l, E, Fl.Val.snoc(env, w), y)) -> Re.Lvs.are(Ps.Lvs.append(ls, [l]), E, Fl.Val.snoc(env, w), Cd.Val.snoc(xs, y)):
  snoc.are(ls, l, xs, y, E, Fl.Val.snoc(env, w), Se.levels.more(ls, E, env, Fl.Val.snoc(env, w), xs, Tk.snoc.more(env, w), h), i)

# Pairs
# -----

def tup.go(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.tup{q0, a, b, d}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val, +z: Cd.Val, +v: Fl.Val,
  e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +e2: {Fl.Atom.val(env, C.Atom.at(ls, a)) == Some{u} : Maybe<&2, Fl.Val>}, +d1: R.Is(D.Val.den(R.Cx.env(x), u), y), +t1: IsTerm(y),
  e3: {Cd.Atom.val(R.Cx.defs(x), xs, b) == Some{z} : Maybe<&2, Cd.Val>}, +e4: {Fl.Atom.val(env, C.Atom.at(ls, b)) == Some{v} : Maybe<&2, Fl.Val>}, +d2: R.Is(D.Val.den(R.Cx.env(x), v), z), +t2: IsTerm(z),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  +w = {Fl.Val.tup{q0, u, v} : Fl.Val}
  +env2 = {Fl.Val.snoc(env, w) : Fl.Val}
  +o = {Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)} : Fl.Op}
  +dw = {Vk.pair.mk(q0, D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), v), y, z, d1, d2, Tk.and.i(Ks.Val.is_term(y), Ks.Val.is_term(z), t1, t2)) : R.Is(D.Val.den(R.Cx.env(x), w), Cd.Val.tup{q0, y, z})}
  +h = {k(env2)(here.next(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs, m, Cd.State{Cd.Code.tup{q0, a, b, d}, xs, kf}, Cd.Val.snoc(xs, Cd.Val.tup{q0, y, z}), kf, l, e,
    En.two.step(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, b), y, z, y => z => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.tup{q0, y, z}), kf}}, e1, e3),
    one.more(ls, Ps.Lv.term{Fl.Atom.loc{n}}, xs, Cd.Val.tup{q0, y, z}, R.Cx.env(x), env, w, i, (Op.last.is(env, w, n, R.Cx.env(x), Cd.Val.tup{q0, y, z}, s, dw), {==})), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})}
  Sk.with.runs(c2, c => Fl.Code.op{o, c}, p, x, n0, q, env, fs, env2, fs, h, Op.op.runs(p, x, n0, q, o, c2, env, fs, w,
    Op.both.fine(C.Atom.at(ls, a), C.Atom.at(ls, b), env, Op.atom.fine(C.Atom.at(ls, a), env, u, e2, fine.val(R.Cx.env(x), u, y, d1, t1)), Op.atom.fine(C.Atom.at(ls, b), env, v, e4, fine.val(R.Cx.env(x), v, z, d2, t2))),
    Op.tup.op(q0, C.Atom.at(ls, a), C.Atom.at(ls, b), env, u, v, e2, e4), {==}, h))

# LEMMA
def tup.right(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +kb: R.True(K.Sh.is_term(K.Atom.sh(b, R.Cx.defs(x), Re.Lvs.shs(ls)))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  En.here.use(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    has.use(IsTerm, Cd.Atom.val(R.Cx.defs(x), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), R.Cx.env(x), N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
      En.atom.gives(a, ls, xs, R.Cx.env(x), env, False{}, i, ka), y => u => e1 => e2 => d1 => t1 =>
      has.use(IsTerm, Cd.Atom.val(R.Cx.defs(x), xs, b), Fl.Atom.val(env, C.Atom.at(ls, b)), R.Cx.env(x), N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
        En.atom.gives(b, ls, xs, R.Cx.env(x), env, False{}, i, kb), z => v => e3 => e4 => d2 => t2 =>
          tup.go(q0, a, b, d, c2, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, u, z, v, e1, e2, d1, t1, e3, e4, d2, t2, k))))
