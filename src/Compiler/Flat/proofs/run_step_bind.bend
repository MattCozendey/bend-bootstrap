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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/divide.bend as Dv
import ../../Drive/proofs/terms.bend as Te

# Going on
# --------

def den.pap(k: List<&2, Word(8n)>, q0: Bool, +xs: Cd.Val) -> Maybe<&2, Cd.Val>:
  D.Holds.den(Some{Cd.Val.pap{k, q0, xs}}, Cd.Val.con{xs, Cd.Val.nil{}})

def IsTerm(y: Cd.Val) -> Data:
  K1.Yes(Ks.Val.is_term(y))

def IsList(y: Cd.Val) -> Data:
  K1.Yes(Ks.Val.are_terms(y))

def has.use(-F: Cd.Val -> Data, -v: Maybe<&2, Cd.Val>, -w: Maybe<&2, Fl.Val>, -E: D.Env, -G: Type, h: En.Has(F, v, w, E),
  f: @+y: Cd.Val -> @+u: Fl.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+e2: {w == Some{u} : Maybe<&2, Fl.Val>} -> @+d: R.Is(D.Val.den(E, u), y) -> @+t: F(y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{+u, Tuple{e, Tuple{e2, Tuple{d, t}}}}}:
      f(y)(u)(e)(e2)(d)(t)

def term.use(-v: Maybe<&2, Cd.Val>, -a: Fl.Atom, -E: D.Env, -env: Fl.Val, -G: Type, h: Se.Term(v, a, E, env), f: @+y: Cd.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+i: Re.At.is(a, E, env, y) -> @+t: IsTerm(y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{e, Tuple{i, t}}}:
      f(y)(e)(i)(t)

def fine.val(+E: D.Env, +u: Fl.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, u), y), t: IsTerm(y)) -> K1.Yes(Fl.Val.is_term(u)):
  %t : {Fl.Val.is_term(u) == _ : Bool}
  V.val.term(E, u, y, d)

# K goes on with the code c2 after the step from the state s
def here.next(-c2: Cd.Code, -ls2: List<&2, Ps.Lv>, -n2: Nat, -g: Bool, +x: R.Cx, +n0: Nat, -env2: Fl.Val, -fs: List<&2, Fl.Frame>, +m: Nat, +s: Cd.State, +xs2: Cd.Val, +kf: List<&2, Cd.Frame>, l: K1.Yes(Nat.is_le(n0, m)), e: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step},
  st: {R.step.defs(x, s) == Te.next.State(c2, xs2, kf) : Cd.Step}, a: Re.Lvs.are(ls2, R.Cx.env(x), env2, xs2), ln: {Fl.Val.length(env2) == n2 : Nat}, b: N.Below(R.Cx.env(x), g, fs, kf)) -> C.Here(c2, ls2, n2, g, x, n0, env2, fs):
  (1n+m, (xs2, (kf, (K1.le.succ(n0, m, l), (Equal.trans(Cd.Step, R.Cx.at(x, 1n+m), R.step.defs(x, s), Te.next.State(c2, xs2, kf), Ru.at.next(x, m, s, e), st), (a, (ln, b)))))))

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

# LEMMA
def tup.right(+q0: Bk.Quan, +a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +ka: K1.Yes(K.Sh.is_term(Re.sh.defs(a, x, ls))), +kb: K1.Yes(K.Sh.is_term(Re.sh.defs(b, x, ls))),
  +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.append.terms2(ls, n), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  +t5 = C.Atom.at(ls, b)
  +t4 = C.Atom.at(ls, a)
  -t3 = N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.tup{q0, t4, t5}, c}), env, fs})
  En.here.use(Cd.Code.tup{q0, a, b, d}, ls, n, g, x, n0, env, fs, t3, hr, m => +xs => +kf => l => e => i => +s => b0 =>
    has.use(IsTerm, R.val.defs(x, xs, a), Fl.Atom.val(env, t4), R.Cx.env(x), t3,
      En.atom.gives(a, ls, xs, R.Cx.env(x), env, False{}, i, ka), +y => +u => e1 => +e2 => +d1 => +t1 =>
      has.use(IsTerm, R.val.defs(x, xs, b), Fl.Atom.val(env, t5), R.Cx.env(x), t3,
        En.atom.gives(b, ls, xs, R.Cx.env(x), env, False{}, i, kb), +z => +v => e3 => +e4 => +d2 => +t2 =>
          (+t6: Cd.Val = Cd.Val.tup{q0, y, z}; (+w = {Fl.Val.tup{q0, u, v} : Fl.Val}; +env22 = {Fl.Val.snoc(env, w) : Fl.Val}; +o = {Fl.Op.tup{q0, t4, t5} : Fl.Op}; +dw = {Vk.pair.mk(q0, D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), v), y, z, d1, d2, K1.and.i(Ks.Val.is_term(y), Ks.Val.is_term(z), t1, t2)) : R.Is(D.Val.den(R.Cx.env(x), w), t6)}; +h = {k(env22)(here.next(d, Ps.append.terms2(ls, n), 1n+n, g, x, n0, env22, fs, m, Cd.State{Cd.Code.tup{q0, a, b, d}, xs, kf}, Cd.Val.snoc(xs, t6), kf, l, e, En.two.step(R.val.defs(x, xs, a), R.val.defs(x, xs, b), y, z, y2 => z2 => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.tup{q0, y2, z2}), kf}}, e1, e3), one.more(ls, Ps.Lv.term{Fl.Atom.loc{n}}, xs, t6, R.Cx.env(x), env, w, i, (Op.last.is(env, w, n, R.Cx.env(x), t6, s, dw), {==})), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env22, fs})}; Sk.with.runs(c2, c3 => Fl.Code.op{o, c3}, p, x, n0, q, env, fs, env22, fs, h, Op.op.runs(p, x, n0, q, o, c2, env, fs, w, Op.both.fine(t4, t5, env, Op.atom.fine(t4, env, u, e2, fine.val(R.Cx.env(x), u, y, d1, t1)), Op.atom.fine(t5, env, v, e4, fine.val(R.Cx.env(x), v, z, d2, t2))), Op.tup.op(q0, t4, t5, env, u, v, e2, e4), {==}, h)))))))

# what is known of an atom, in the order in which it is used
def known.use(-l: Ps.Lv, -s: K.Sh, -v: Maybe<&2, Cd.Val>, -E: D.Env, -env: Fl.Val, -G: Type, h: Se.Known(l, s, v, E, env),
  f: @+y: Cd.Val -> @+e: {v == Some{y} : Maybe<&2, Cd.Val>} -> @+q: {Re.Lv.sh(l) == s : K.Sh} -> @+i: Re.Lv.is(l, E, env, y) -> G) -> G:
  match h:
    case Tuple{+y, Tuple{e, Tuple{q, i}}}:
      f(y)(e)(q)(i)

# LEMMA
def con.right(+a: Cd.Atom, +b: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, +sa: K.Sh, +sb: K.Sh, +ea: {Re.sh.defs(a, x, ls) == Some{sa} : Maybe<&2, K.Sh>}, +eb: {Re.sh.defs(b, x, ls) == Some{sb} : Maybe<&2, K.Sh>},
  +ka: K1.Yes(K.Sh.is_term(Some{sa})), +kb: K1.Yes(K.Sh.is_list(Some{sb})), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.con{a, b, d}, ls, n, g, x, n0, env, fs),
  k: @+env2: Fl.Val -> @here: C.Here(d, Ps.append.con(ls, n, a, b), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{C.Atom.at(ls, a), C.Atom.at(ls, b)}, c}), env, fs}):
  +t5 = C.Atom.at(ls, b)
  +t4 = Ps.Atom.lv(ls, b)
  +t3 = Ps.Atom.lv(ls, a)
  +t2 = C.Atom.at(ls, a)
  -t1 = N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.con{t2, t5}, c}), env, fs})
  En.here.use(Cd.Code.con{a, b, d}, ls, n, g, x, n0, env, fs, t1, hr, m => +xs => +kf => l => e => i => +s => b0 =>
    known.use(t3, sa, R.val.defs(x, xs, a), R.Cx.env(x), env, t1,
      Se.atom.known(a, ls, xs, R.Cx.env(x), env, sa, i, ea), +y => e1 => +q1 => +i1 =>
      (+t6 = Se.level.term(t3, R.Cx.env(x), env, y, sa, q1, ka, i1); known.use(t4, sb, R.val.defs(x, xs, b), R.Cx.env(x), env, t1,
        Se.atom.known(b, ls, xs, R.Cx.env(x), env, sb, i, eb), +z => e3 => q2 => i2 =>
          {\{Tuple: +u => \{Tuple: +e2 => +d1 => \{Tuple: +v => \{Tuple: e4 => d2 => (+w = {Fl.Val.con{u, v} : Fl.Val}; +env22 = {Fl.Val.snoc(env, w) : Fl.Val}; +o = {Fl.Op.con{t2, t5} : Fl.Op}; +lv = {Ps.Lv.con{n, t3, t4} : Ps.Lv}; +mo = {Tk.snoc.more(env, w) : Tk.More(env, env22)}; +h = {k(env22)(here.next(d, Ps.Lvs.append(ls, [lv]), 1n+n, g, x, n0, env22, fs, m, Cd.State{Cd.Code.con{a, b, d}, xs, kf}, Te.snoc.con(xs, y, z), kf, l, e, En.two.step(R.val.defs(x, xs, a), R.val.defs(x, xs, b), y, z, y2 => z2 => Cd.Step.next{Cd.State{d, Te.snoc.con(xs, y2, z2), kf}}, e1, e3), one.more(ls, lv, xs, Cd.Val.con{y, z}, R.Cx.env(x), env, w, i, (Op.last.is(env, w, n, R.Cx.env(x), Cd.Val.con{y, z}, s, Sy.con.mk(D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), v), y, z, d1, d2)), (K1.and.i(Ks.Val.is_term(y), D.Val.is_long(Ps.Lv.size(t4), z), t6, Se.level.size(t4, R.Cx.env(x), env, z, sb, q2, kb, i2)), (y, (z, ({==}, (Se.level.more(t3, R.Cx.env(x), env, env22, y, mo, i1), Se.level.more(t4, R.Cx.env(x), env, env22, z, mo, i2)))))))), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env22, fs})}; Sk.with.runs(c2, c3 => Fl.Code.op{o, c3}, p, x, n0, q, env, fs, env22, fs, h, Op.op.runs(p, x, n0, q, o, c2, env, fs, w, Op.atom.fine(t2, env, u, e2, fine.val(R.Cx.env(x), u, y, d1, t6)), Op.list.op(t2, t5, env, u, v, e2, e4), {==}, h))); \{}}; \{}}; \{}}; \{}} : @h12: Sigma<&2, &2, Fl.Val, u2 => K1.P2({Fl.Atom.val(env, t2) == Some{u2} : Maybe<&2, Fl.Val>}, R.is.den(x, u2, y))> -> @h22: Sigma<&2, &2, Fl.Val, v2 => K1.P2({Fl.Atom.val(env, t5) == Some{v2} : Maybe<&2, Fl.Val>}, R.is.den(x, v2, z))> -> N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c4 => Fl.Code.op{Fl.Op.con{t2, t5}, c4}), env, fs})}(Se.at.val(t2, R.Cx.env(x), env, y, Se.level.at(t3, R.Cx.env(x), env, y, i1)), Se.at.val(t5, R.Cx.env(x), env, z, Se.level.at(t4, R.Cx.env(x), env, z, i2)))))))

# Defs with some arguments
# ------------------------

# what E says of the function that k is with the list of its first arguments; q0: the next
# one is dead
def Pap(-E: D.Env, -k: List<&2, Word(8n)>, -q0: Bool) -> Data:
  K1.P3({D.Spec.at(E, Fa.Fn.pap(k, q0)) == Some{D.Tree.fun(k, q0)} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, Fa.Fn.pap(k, q0)) == D.Fit.of{False{}, [1n]} : D.Fit}, K1.No(N.Fn.gives(E, Fa.Fn.pap(k, q0))))

def pap.holds(+k: List<&2, Word(8n)>, +q0: Bool, xs: Cd.Val, h: K1.Yes(D.Val.is_long(1n, xs))) -> {den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}:
  match xs:
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Bool, Nat.is_le(Sp.Cell.words(D.Held.size(Cd.Val.con{xs, Cd.Val.nil{}})), Sp.Val.words(Cd.Val.pap{k, q0, xs}, False{})), True{}, Tn.pap.cell(k, q0, xs)) :
        {D.Maybe.when(_, u => Some{Cd.Val.pap{k, q0, xs}}) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}
      {==}
    case Cd.Val.lab{_}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.rfl{}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.opq{}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.tup{_, _, _}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.fun{_, _, _}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.exp{_, _}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.pap{_, _, _}:
      K1.ff({den.pap(k, q0, xs) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)
    case Cd.Val.nil{}:
      K1.ff({D.Holds.den(Some{Cd.Val.pap{k, q0, xs}}, Cd.Val.con{xs, xs}) == Some{Cd.Val.pap{k, q0, xs}} : Maybe<&2, Cd.Val>}, h)

# LEMMA
def pap.right(+k: List<&2, Word(8n)>, +q0: Bool, +a: Cd.Atom, +d: Cd.Code, +c2: Fl.Code, +p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, -g: Bool, o: Pap(R.Cx.env(x), k, q0), +ka: K1.Yes(K.Sh.is_full(Re.sh.defs(a, x, ls))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  hr: C.Here(Cd.Code.pap{k, q0, a, d}, ls, n, g, x, n0, env, fs), k2: @+env2: Fl.Val -> @here: C.Here(d, Ps.append.terms2(ls, n), 1n+n, g, x, n0, env2, fs) -> N.Runs(p, x, n0, q, Fl.State{c2, env2, fs})) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(k, q0), [C.Atom.at(ls, a)]}, c}), env, fs}):
  +t10 = C.Atom.at(ls, a)
  +t6 = Fa.Fn.pap(k, q0)
  -t3 = N.Runs(p, x, n0, q, Fl.State{Fa.Code.with(c2, c => Fl.Code.op{Fl.Op.fun{t6, [t10]}, c}), env, fs})
  En.here.use(Cd.Code.pap{k, q0, a, d}, ls, n, g, x, n0, env, fs, t3, hr, m => +xs => +kf => l => e => i => +s => b0 =>
    has.use(z => K1.Yes(D.Val.fits(Dv.one(True{}), z)), R.val.defs(x, xs, a), Fl.Atom.val(env, t10), R.Cx.env(x), t3,
      En.atom.gives(a, ls, xs, R.Cx.env(x), env, True{}, i, ka), +y => +u => e1 => e2 => d1 => +t1 => (+t5: Cd.Val = Cd.Val.pap{k, q0, y}; (-t4: Cd.Val = Cd.Val.con{y, Cd.Val.nil{}}; (+t2: Fl.Val = Fl.Val.con{u, Fl.Val.nil{}}; -t7 = D.Tab.fits(True{}, Dr.Tab.args(2n), Fl.Val.con{Fl.Val.nil{}, t2}); (+w = {Fl.Val.fun{t6, t2} : Fl.Val}; +env22 = {Fl.Val.snoc(env, w) : Fl.Val}; +o2 = {Fl.Op.fun{t6, [t10]} : Fl.Op}; +h = {k2(env22)(here.next(d, Ps.append.terms2(ls, n), 1n+n, g, x, n0, env22, fs, m, Cd.State{Cd.Code.pap{k, q0, a, d}, xs, kf}, Cd.Val.snoc(xs, t5), kf, l, e, Equal.cong(Maybe<&2, Cd.Val>, Cd.Step, z2 => Cd.Step.with(z2, ws => Cd.Step.next{Cd.State{d, Cd.Val.snoc(xs, Cd.Val.pap{k, q0, ws}), kf}}), R.val.defs(x, xs, a), Some{y}, e1), one.more(ls, Ps.Lv.term{Fl.Atom.loc{n}}, xs, t5, R.Cx.env(x), env, w, i, (Op.last.is(env, w, n, R.Cx.env(x), t5, s, {\{Tuple: a2 => \{Tuple: b => _ => (+f = {t6 : Nt.Fn}; +kd = {D.Env.defs(R.Cx.env(x)) : List<&2, Cd.Def>}; -t8 = D.Tab.eval(kd, Dr.Tab.args(2n), Con{None{}, D.Rho.of(t4)}); +vs = {t2 : Fl.Val}; -t9 = D.Val.den(R.Cx.env(x), vs); %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(R.Cx.env(x), f), Some{D.Tree.fun(k, q0)}, a2) : R.Is(D.Fun.den(_, kd, D.Fn.gets(R.Cx.env(x), f), vs, t9), t5); %Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), f), D.Fit.of{False{}, [1n]}, b) : R.Is(D.Fun.den(Some{D.Tree.fun(k, q0)}, kd, _, vs, t9), t5); %Equal.sym(Maybe<&2, Cd.Val>, t9, Some{t4}, Tr.list.den(R.Cx.env(x), u, y, d1)) : R.Is(D.Fun.den(Some{D.Tree.fun(k, q0)}, kd, D.Fit.of{False{}, [1n]}, vs, _), t5); By.bool(q0, q02 => {D.Fun.den(Some{D.Tree.fun(k, q02)}, kd, D.Fit.of{False{}, [1n]}, t2, Some{t4}) == Some{Cd.Val.pap{k, q02, y}} : Maybe<&2, Cd.Val>}, (%Equal.sym(Bool, D.Val.is_long(1n, y), True{}, t1) : {D.Maybe.when(Bool.and(Bool.and(_, True{}), Bool.and(D.Body.takes(Dr.Body.pap{k, True{}, Dr.Sym.nam{1n}}, True{}), t7)), u2 => D.Holds.den(D.Fun.den.body(Dr.Body.pap{k, True{}, Dr.Sym.nam{1n}}, kd, t8, True{}), t4)) == Some{Cd.Val.pap{k, True{}, y}} : Maybe<&2, Cd.Val>}; pap.holds(k, True{}, y, t1)), (%Equal.sym(Bool, D.Val.is_long(1n, y), True{}, t1) : {D.Maybe.when(Bool.and(Bool.and(_, True{}), Bool.and(D.Body.takes(Dr.Body.pap{k, False{}, Dr.Sym.nam{1n}}, False{}), t7)), u2 => D.Holds.den(D.Fun.den.body(Dr.Body.pap{k, False{}, Dr.Sym.nam{1n}}, kd, t8, False{}), t4)) == Some{Cd.Val.pap{k, False{}, y}} : Maybe<&2, Cd.Val>}; pap.holds(k, False{}, y, t1)))); \{}}; \{}} : @o3: Pap(R.Cx.env(x), k, q0) -> R.Is(D.Val.den(R.Cx.env(x), Fl.Val.fun{t6, t2}), t5)}(o)), {==})), Op.last.length(env, w, n, s), b0)) : N.Runs(p, x, n0, q, Fl.State{c2, env22, fs})}; Sk.with.runs(c2, c3 => Fl.Code.op{o2, c3}, p, x, n0, q, env, fs, env22, fs, h, Op.op.runs(p, x, n0, q, o2, c2, env, fs, w, {==}, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, t10), Some{u}, e2) : {Maybe.map(&2, Fl.Val, Fl.Val, vs2 => Fl.Val.fun{t6, vs2}, Fl.Atom.vals.con(_, Some{Fl.Val.nil{}})) == Some{Fl.Val.fun{t6, t2}} : Maybe<&2, Fl.Val>}; {==}), {==}, h))))))))
