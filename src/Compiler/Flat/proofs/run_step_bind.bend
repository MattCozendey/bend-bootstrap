# flat: the instructions that make a value
# ========================================
#
# K does one step, and the block does one operation. A lemma gets the run of the rest as a
# function (k): the code c2 of the block goes on right where K goes on with the code d.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Drive/impl.bend as Dr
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
import ./special_tree.bend as Tr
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

def term.use(-v: Maybe<&2, Cd.Val>, -a: Fl.Atom, -E: D.Env, -env: Fl.Val, -G: Type, h: Se.Term(v, a, E, env), f: @+y: Cd.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+i: Re.At.is(a, E, env, y) -> @+t: IsTerm(y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{e, Tuple{i, t}}}:
      f(y)(e)(i)(t)

def fine.val(+E: D.Env, +u: Fl.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, u), y), t: IsTerm(y)) -> R.True(Fl.Val.is_term(u)):
  Equal.trans(Bool, Fl.Val.is_term(u), Ks.Val.is_term(y), True{}, V.val.term(E, u, y, d), t)

# K goes on with the code c2 after the step from the state s
def here.next(-c2: Cd.Code, -ls2: List<&2, Ps.Lv>, -n2: Nat, +g: Bool, +x: R.Cx, +n0: Nat, -env2: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +s: Cd.State, +xs2: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)), e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step},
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

def tup.go(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.tup{q0, a, b, d}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val, +z: Cd.Val, +v: Fl.Val,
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
    Op.tup.op(q0, C.Atom.at(ls, a), C.Atom.at(ls, b), env, u, v, e2, e4), {==}, h), z => z)

# LEMMA
def tup.right(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +ka: R.True(K.Sh.is_term(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +kb: R.True(K.Sh.is_term(K.Atom.sh(b, R.Cx.defs(x), Re.Lvs.shs(ls)))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  En.here.use(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    has.use(IsTerm, Cd.Atom.val(R.Cx.defs(x), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), R.Cx.env(x), N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
      En.atom.gives(a, ls, xs, R.Cx.env(x), env, False{}, i, ka), y => u => e1 => e2 => d1 => t1 =>
      has.use(IsTerm, Cd.Atom.val(R.Cx.defs(x), xs, b), Fl.Atom.val(env, C.Atom.at(ls, b)), R.Cx.env(x), N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
        En.atom.gives(b, ls, xs, R.Cx.env(x), env, False{}, i, kb), z => v => e3 => e4 => d2 => t2 =>
          tup.go(q0, a, b, d, c2, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, u, z, v, e1, e2, d1, t1, e3, e4, d2, t2, k))))

# Lists
# -----

# a list that the block makes from the atoms a and b
def con.go(+a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.con{a, b, d}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +z: Cd.Val,
  e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, +i1: Re.Lv.is(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y), +t1: IsTerm(y), e3: {Cd.Atom.val(R.Cx.defs(x), xs, b) == Some{z} : Maybe<&2, Cd.Val>}, +i2: Re.Lv.is(Ps.Atom.lv(ls, b), R.Cx.env(x), env, z),
  t2: R.True(D.Val.is_long(Ps.Lv.size(Ps.Atom.lv(ls, b)), z)), h1: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, C.Atom.at(ls, a)) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y))>,
  h2: Sigma<&2, &2, Fl.Val, v => R.P2({Fl.Atom.val(env, C.Atom.at(ls, b)) == Some{v} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), v), z))>,
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  match h1 h2:
    case Tuple{+u, Tuple{+e2, +d1}} Tuple{+v, Tuple{+e4, +d2}}:
      +w = {Fl.Val.con{u, v} : Fl.Val}
      +env2 = {Fl.Val.snoc(env, w) : Fl.Val}
      +o = {Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)} : Fl.Op}
      +lv = {Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)} : Ps.Lv}
      +mo = {Tk.snoc.more(env, w) : Tk.More(env, env2)}
      +h = {k(env2)(here.next(d, Ps.Lvs.append(ls, [lv]), 1n+n, g, x, n0, env2, fs, m, Cd.State{Cd.Code.con{a, b, d}, xs, kf}, Cd.Val.snoc(xs, Cd.Val.con{y, z}), kf, l, e,
        En.two.step(Cd.Atom.val(R.Cx.defs(x), xs, a), Cd.Atom.val(R.Cx.defs(x), xs, b), y, z, y => z => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.con{y, z}), kf}}, e1, e3),
        one.more(ls, lv, xs, Cd.Val.con{y, z}, R.Cx.env(x), env, w, i,
          (Op.last.is(env, w, n, R.Cx.env(x), Cd.Val.con{y, z}, s, Sy.con.mk(D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), v), y, z, d1, d2)), (Tk.and.i(Ks.Val.is_term(y), D.Val.is_long(Ps.Lv.size(Ps.Atom.lv(ls, b)), z), t1, t2),
            (y, (z, ({==}, (Se.level.more(Ps.Atom.lv(ls, a), R.Cx.env(x), env, env2, y, mo, i1), Se.level.more(Ps.Atom.lv(ls, b), R.Cx.env(x), env, env2, z, mo, i2)))))))), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})}
      Sk.with.runs(c2, c => Fl.Code.op{o, c}, p, x, n0, q, env, fs, env2, fs, h, Op.op.runs(p, x, n0, q, o, c2, env, fs, w,
        Op.atom.fine(C.Atom.at(ls, a), env, u, e2, fine.val(R.Cx.env(x), u, y, d1, t1)), Op.list.op(C.Atom.at(ls, a), C.Atom.at(ls, b), env, u, v, e2, e4), {==}, h), z => z)

# what is known of an atom, in the order in which it is used
def known.use(-l: Ps.Lv, -s: K.Sh, -v: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val, -G: Type, h: Se.Known(l, s, v, E, env),
  f: @+y: Cd.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+q: {Re.Lv.sh(l) == s : K.Sh} -> @+i: Re.Lv.is(l, E, env, y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{e, Tuple{q, i}}}:
      f(y)(e)(q)(i)

# LEMMA
def con.right(+a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, +sa: K.Sh, +sb: K.Sh, +ea: {K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sa} : Maybe<&2, K.Sh>}, +eb: {K.Atom.sh(b, R.Cx.defs(x), Re.Lvs.shs(ls)) == Some{sb} : Maybe<&2, K.Sh>},
  +ka: R.True(K.Sh.is_term(Some{sa})), +kb: R.True(K.Sh.is_list(Some{sb})), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.con{a, b, d}, ls, n, g, x, n0, env, fs),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, [Ps.Lv.con{n, Ps.Atom.lv(ls, a), Ps.Atom.lv(ls, b)}]), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  En.here.use(Cd.Code.con{a, b, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    known.use(Ps.Atom.lv(ls, a), sa, Cd.Atom.val(R.Cx.defs(x), xs, a), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
      Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), y => e1 => q1 => i1 =>
      known.use(Ps.Atom.lv(ls, b), sb, Cd.Atom.val(R.Cx.defs(x), xs, b), R.Cx.env(x), env, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}),
        Se.atom.known(b, ls, xs, R.Cx.env(x), env, sb, i, eb), z => e3 => q2 => i2 =>
          con.go(a, b, d, c2, p, x, ls, n, g, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, z, e1, i1, Se.level.term(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, sa, q1, ka, i1), e3, i2, Se.level.size(Ps.Atom.lv(ls, b), R.Cx.env(x), env, z, sb, q2, kb, i2),
            Se.at.val(C.Atom.at(ls, a), R.Cx.env(x), env, y, Se.level.at(Ps.Atom.lv(ls, a), R.Cx.env(x), env, y, i1)), Se.at.val(C.Atom.at(ls, b), R.Cx.env(x), env, z, Se.level.at(Ps.Atom.lv(ls, b), R.Cx.env(x), env, z, i2)), k))))

# Defs with some arguments
# ------------------------

# what E says of the function that k is with the list of its first arguments; q0: the next
# one is dead
def Pap(-E: D.Env, -k: List<&2, Word(8n)>, -q0: Bool) -> Data:
  R.P3({D.Spec.at(E, Fa.Fn.pap(k, q0)) == Some{D.Tree.fun(k, q0)} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, Fa.Fn.pap(k, q0)) == D.Fit.of{False{}, [1n]} : D.Fit}, {N.Fn.gives(E, Fa.Fn.pap(k, q0)) == False{} : Bool})

def pap.holds(+k: List<&2, Word(8n)>, +q0: Bool, xs: Cd.Val, h: R.True(D.Val.is_long(1n, xs))) -> {D.Holds.den(Some{Cd.Val.pap{k, q0, xs}}, Cd.Val.con{xs, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}:
  match xs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Bool, Nat.is_le(Sp.Cell.words(D.Held.size(Cd.Val.con{Cd.Val.con{a, b}, Cd.Val.nil{}})), Sp.Val.words(Cd.Val.pap{k, q0, Cd.Val.con{a, b}}, False{})), True{}, Tn.pap.cell(k, q0, Cd.Val.con{a, b})) :
        {D.Maybe.when(_, u => Some{Cd.Val.pap{k, q0, Cd.Val.con{a, b}}}) == Some{Cd.Val.pap{k, q0, Cd.Val.con{a, b}}} : Maybe<&2, Cd.Val>}
      {==}
    case Cd.Val.lab{+j}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.lab{j}}}, Cd.Val.con{Cd.Val.lab{j}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.lab{j}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.rfl{}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.rfl{}}}, Cd.Val.con{Cd.Val.rfl{}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.rfl{}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.opq{}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.opq{}}}, Cd.Val.con{Cd.Val.opq{}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.opq{}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.tup{+q, +a, +b}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.tup{q, a, b}}}, Cd.Val.con{Cd.Val.tup{q, a, b}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.tup{q, a, b}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.fun{+d, +c, +ws}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.fun{d, c, ws}}}, Cd.Val.con{Cd.Val.fun{d, c, ws}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.fun{d, c, ws}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.exp{+c, +ws}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.exp{c, ws}}}, Cd.Val.con{Cd.Val.exp{c, ws}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.exp{c, ws}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.pap{+j, +d, +ws}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.pap{j, d, ws}}}, Cd.Val.con{Cd.Val.pap{j, d, ws}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.pap{j, d, ws}}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.nil{}:
      Tk.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, Cd.Val.nil{}}}, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}) == Some{Cd.Val.pap{k, q0, Cd.Val.nil{}}} : Maybe<&2, Cd.Val>}, h)

def pap.at(+k: List<&2, Word(8n)>, q0: Bool, +kd: List<&2, Cd.Def>, +v: Fl.Val, +xs: Cd.Val, +h: R.True(D.Val.is_long(1n, xs))) ->
  {D.Fun.den(Some{D.Tree.fun(k, q0)}, kd, D.Fit.of{False{}, [1n]}, Fl.Val.con{v, Fl.Val.nil{}}, Some{Cd.Val.con{xs, Cd.Val.nil{}}}) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}:
  match q0:
    case True{}:
      %Equal.sym(Bool, D.Val.is_long(1n, xs), True{}, h) : {D.Maybe.when(Bool.and(Bool.and(_, True{}), Bool.and(D.Body.takes(Dr.Body.pap{k, True{}, Dr.Sym.nam{1n}}, True{}), D.Tab.fits(True{}, Dr.Tab.args(2n), Fl.Val.con{Fl.Val.nil{}, Fl.Val.con{v, Fl.Val.nil{}}}))),
        u => D.Holds.den(D.Fun.den.body(Dr.Body.pap{k, True{}, Dr.Sym.nam{1n}}, kd, D.Tab.eval(kd, Dr.Tab.args(2n), Con{None{}, D.Rho.of(Cd.Val.con{xs, Cd.Val.nil{}})}), True{}), Cd.Val.con{xs, Cd.Val.nil{}})) == Some{Cd.Val.pap{k, True{}, xs}} : Maybe<&2, Cd.Val>}
      pap.holds(k, True{}, xs, h)
    case False{}:
      %Equal.sym(Bool, D.Val.is_long(1n, xs), True{}, h) : {D.Maybe.when(Bool.and(Bool.and(_, True{}), Bool.and(D.Body.takes(Dr.Body.pap{k, False{}, Dr.Sym.nam{1n}}, False{}), D.Tab.fits(True{}, Dr.Tab.args(2n), Fl.Val.con{Fl.Val.nil{}, Fl.Val.con{v, Fl.Val.nil{}}}))),
        u => D.Holds.den(D.Fun.den.body(Dr.Body.pap{k, False{}, Dr.Sym.nam{1n}}, kd, D.Tab.eval(kd, Dr.Tab.args(2n), Con{None{}, D.Rho.of(Cd.Val.con{xs, Cd.Val.nil{}})}), False{}), Cd.Val.con{xs, Cd.Val.nil{}})) == Some{Cd.Val.pap{k, False{}, xs}} : Maybe<&2, Cd.Val>}
      pap.holds(k, False{}, xs, h)

def pap.den(+E: D.Env, +k: List<&2, Word(8n)>, +q0: Bool, +v: Fl.Val, +xs: Cd.Val, o: Pap(E, k, q0), d: R.Is(D.Val.den(E, v), xs), h: R.True(D.Val.is_long(1n, xs))) -> R.Is(D.Val.den(E, Fl.Val.fun{Fa.Fn.pap(k, q0), Fl.Val.con{v, Fl.Val.nil{}}}), Cd.Val.pap{k, q0, xs}):
  match o:
    case Tuple{a, Tuple{b, _}}:
      +f = {Fa.Fn.pap(k, q0) : Nt.Fn}
      +kd = {D.Env.defs(E) : List<&2, Cd.Def>}
      +vs = {Fl.Val.con{v, Fl.Val.nil{}} : Fl.Val}
      %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{D.Tree.fun(k, q0)}, a) : R.Is(D.Fun.den(_, kd, D.Fn.gets(E, f), vs, D.Val.den(E, vs)), Cd.Val.pap{k, q0, xs})
      %Equal.sym(D.Fit, D.Fn.gets(E, f), D.Fit.of{False{}, [1n]}, b) : R.Is(D.Fun.den(Some{D.Tree.fun(k, q0)}, kd, _, vs, D.Val.den(E, vs)), Cd.Val.pap{k, q0, xs})
      %Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(E, vs), Some{Cd.Val.con{xs, Cd.Val.nil{}}}, Tr.list.den(E, v, xs, d)) : R.Is(D.Fun.den(Some{D.Tree.fun(k, q0)}, kd, D.Fit.of{False{}, [1n]}, vs, _), Cd.Val.pap{k, q0, xs})
      pap.at(k, q0, kd, v, xs, h)

def fun.op(+f: Nt.Fn, +a: Fl.Atom, -env: Fl.Val, +u: Fl.Val, e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}) -> {Fl.Op.run(Fl.Op.fun{f, [a]}, env) == Some{Fl.Val.fun{f, Fl.Val.con{u, Fl.Val.nil{}}}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, vs => Fl.Val.fun{f, vs}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{Fl.Val.fun{f, Fl.Val.con{u, Fl.Val.nil{}}}} : Maybe<&2, Fl.Val>}
  {==}

def pap.go(+k: List<&2, Word(8n)>, +q0: Bool, +a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, o: Pap(R.Cx.env(x), k, q0), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +m: Nat, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_le(n0, m)),
  e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.pap{k, q0, a, d}, xs, kf}} : Cd.Step}, i: Re.Lvs.are(ls, R.Cx.env(x), env, xs), +s: {Fl.Val.length(env) == n : Nat}, +b0: N.Below(R.Cx.env(x), g, fs, kf), +y: Cd.Val, +u: Fl.Val,
  e1: {Cd.Atom.val(R.Cx.defs(x), xs, a) == Some{y} : Maybe<&2, Cd.Val>}, e2: {Fl.Atom.val(env, C.Atom.at(ls, a)) == Some{u} : Maybe<&2, Fl.Val>}, d1: R.Is(D.Val.den(R.Cx.env(x), u), y), t1: R.True(D.Val.is_long(1n, y)),
  k2: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]}, c}), env, fs}):
  +w = {Fl.Val.fun{Fa.Fn.pap(k, q0), Fl.Val.con{u, Fl.Val.nil{}}} : Fl.Val}
  +env2 = {Fl.Val.snoc(env, w) : Fl.Val}
  +o2 = {Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]} : Fl.Op}
  +h = {k2(env2)(here.next(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs, m, Cd.State{Cd.Code.pap{k, q0, a, d}, xs, kf}, Cd.Val.snoc(xs, Cd.Val.pap{k, q0, y}), kf, l, e,
    Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z => Cd.Step.with(z, ws => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.pap{k, q0, ws}), kf}}), Cd.Atom.val(R.Cx.defs(x), xs, a), Some{y}, e1),
    one.more(ls, Ps.Lv.term{Fl.Atom.loc{n}}, xs, Cd.Val.pap{k, q0, y}, R.Cx.env(x), env, w, i, (Op.last.is(env, w, n, R.Cx.env(x), Cd.Val.pap{k, q0, y}, s, pap.den(R.Cx.env(x), k, q0, u, y, o, d1, t1)), {==})), Op.last.length(env, w, n, s), b0)) :
      N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})}
  Sk.with.runs(c2, c => Fl.Code.op{o2, c}, p, x, n0, q, env, fs, env2, fs, h, Op.op.runs(p, x, n0, q, o2, c2, env, fs, w, {==}, fun.op(Fa.Fn.pap(k, q0), C.Atom.at(ls, a), env, u, e2), {==}, h), z => z)

# LEMMA
def pap.right(+k: List<&2, Word(8n)>, +q0: Bool, +a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, o: Pap(R.Cx.env(x), k, q0), +ka: R.True(K.Sh.is_full(K.Atom.sh(a, R.Cx.defs(x), Re.Lvs.shs(ls)))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.pap{k, q0, a, d}, ls, n, g, x, n0, env, fs), k2: @+env2: Fl.Val -> @here: C.Here(d, Ps.Lvs.append(ls, Ps.Lvs.terms(1n, n)), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]}, c}), env, fs}):
  En.here.use(Cd.Code.pap{k, q0, a, d}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]}, c}), env, fs}), hr, m => xs => kf => l => e => i => s => b0 =>
    has.use(z => R.True(D.Val.fits(D.Fit.sort(True{}), z)), Cd.Atom.val(R.Cx.defs(x), xs, a), Fl.Atom.val(env, C.Atom.at(ls, a)), R.Cx.env(x), N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]}, c}), env, fs}),
      En.atom.gives(a, ls, xs, R.Cx.env(x), env, True{}, i, ka), y => u => e1 => e2 => d1 => t1 => pap.go(k, q0, a, d, c2, p, x, ls, n, g, o, n0, q, env, fs, m, xs, kf, l, e, i, s, b0, y, u, e1, e2, d1, t1, k2)))
