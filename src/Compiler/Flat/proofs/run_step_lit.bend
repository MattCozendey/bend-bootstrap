# flat: the constants
# ===================
#
# K builds a constant from its components. The block has a number at once, and makes the
# pairs of the others.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ../../Drive/proofs/run_kit.bend as Kt
import ../../Drive/proofs/val_kit.bend as Vk
import ../../Drive/proofs/val_spec.bend as V
# the law val.imm is filled in this file
import ../../Drive/proofs/val_imm.bend as Vi
import ../../Drive/proofs/code_run.bend as Ru
import ../../Drive/proofs/code_two.bend as Two
import ../../Drive/proofs/name_lit.bend as Nl
import ../../Drive/proofs/tab_kit.bend as Tk
import ../../Drive/proofs/drive_end.bend as De
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_code.bend as C
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi
import ../../../Shared/proofs/kit.bend as K1

# The value
# ---------

# what comes after the block made the constant v, when it had the values env before
def Then(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -go: Fl.Atom -> Nat -> Fl.Code, -v: Cd.Val) -> Type:
  @+env2: Fl.Val -> @+a: Fl.Atom -> @+m: Nat -> @+mo: Tk.More(env, env2) -> @+l: {Fl.Val.length(env2) == m : Nat} -> @+i: R.Atom.is(R.Cx.env(x), env2, a, v) -> N.Runs(p, x, n, q, Fl.State{go(a)(m), env2, fs})

def lit.runs(v: Cd.Val, +c: K1.Yes(Ks.Val.is_const(v)), -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +n1: Nat, +l: {Fl.Val.length(env) == n1 : Nat}, -go: Fl.Atom -> Nat -> Fl.Code, k: Then(p, x, n, q, env, fs, go, v)) -> N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}):
  match v:
    case Cd.Val.lab{+j}:
      k(env)(Fl.Atom.imm{Fl.Val.lab{j}})(n1)(Tk.more.refl(env))(l)({==})
    case Cd.Val.rfl{}:
      k(env)(Fl.Atom.imm{Fl.Val.rfl{}})(n1)(Tk.more.refl(env))(l)({==})
    case Cd.Val.tup{+q0, +a, +b}:
      +ca = {K1.and.l(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : K1.Yes(Ks.Val.is_const(a))}
      +cb = {K1.and.r(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : K1.Yes(Ks.Val.is_const(b))}
      {\{Some: +w2 => i3 => k(env)(Fl.Atom.imm{w2})(n1)(Tk.more.refl(env))(l)(V.val.imm(R.Cx.env(x), w2, v, i3)); \{None: i3 => lit.runs(a, ca, p, x, n, q, env, fs, n1, l, x1 => n2 => Fa.Lit.code(b, n2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}), env2 => x1 => n2 => mo2 => l2 => i1 => lit.runs(b, cb, p, x, n, q, env2, fs, n2, l2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}, env3 => y1 => n3 => mo3 => l3 => i2 => (-t1 = N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}, env3, fs}); De.atom.use(Fl.Atom.val(env2, x1), R.Cx.env(x), a, t1, i1, u => e1 => d1 => De.atom.use(Fl.Atom.val(env3, y1), R.Cx.env(x), b, t1, i2, w => e2 => d2 => (+w2 = {Fl.Val.tup{q0, u, w} : Fl.Val}; Op.op.runs(p, x, n, q, Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3), env3, fs, w2, Op.both.fine(x1, y1, env3, Op.atom.fine(x1, env3, u, Tk.atom.grow(x1, env2, env3, u, mo3, e1), Bi.fine.val(R.Cx.env(x), u, a, d1, Nl.const.term(a, ca))), Op.atom.fine(y1, env3, w, e2, Bi.fine.val(R.Cx.env(x), w, b, d2, Nl.const.term(b, cb)))), Op.tup.op(q0, x1, y1, env3, u, w, Tk.atom.grow(x1, env2, env3, u, mo3, e1), e2), {==}, k(Fl.Val.snoc(env3, w2))(Fl.Atom.loc{n3})(1n+n3)(Op.more.trans(env, env3, Fl.Val.snoc(env3, w2), Op.more.trans(env, env2, env3, mo2, mo3), Tk.snoc.more(env3, w2)))(Op.last.length(env3, w2, n3, l3))( Two.last.den(env3, w2, n3, R.Cx.env(x), Cd.Val.tup{q0, a, b}, Equal.sym(Nat, Fl.Val.length(env3), n3, l3), Vk.pair.mk(q0, D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), w), a, b, d1, d2, K1.and.i(Ks.Val.is_term(a), Ks.Val.is_term(b), Nl.const.term(a, ca), Nl.const.term(b, cb)))))))))))); \{}}} : @m2: Maybe<&2, Fl.Val> -> @i3: Nl.Lit.is(m2, False{}, R.Cx.defs(x), v) -> N.Runs(p, x, n, q, Fl.State{Fa.Lit.or(m2, n1, go, go2 => Fa.Lit.code(a, n1, x1 => n2 => Fa.Lit.code(b, n2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go2(Fl.Atom.loc{n3})(1n+n3)}))), env, fs})}(Fc.Lit.number(v), Nl.lit.number(v, R.Cx.defs(x)))
    case Cd.Val.opq{}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)
    case Cd.Val.fun{_, _, _}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)
    case Cd.Val.exp{_, _}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)
    case Cd.Val.pap{_, _, _}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)
    case Cd.Val.nil{}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)
    case Cd.Val.con{_, _}:
      K1.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}), c)

# The instruction
# ---------------

def lit.gets.of(+x: R.Cx, +n0: Nat, +m: Nat, +v: Cd.Val, +kf: List<&2, Cd.Frame>, le: K1.Yes(Nat.is_le(n0, m)),
  h: Sigma<&2, &2, Nat, j => K1.P2({R.Cx.at(x, 1n+Nat.add(m, j)) == Cd.Step.ret(v, kf) : Cd.Step}, R.Held(x, 1n+Nat.add(m, j), 4n, R.Hands(v, kf)))>) -> N.Gets.ret(x, n0, v, kf):
  match h:
    case Tuple{+j, Tuple{e, w}}:
      (1n+Nat.add(m, j), (K1.le.lt(n0, 1n+Nat.add(m, j), K1.le.trans(n0, m, Nat.add(m, j), le, K1.le.add(m, j))), (e, w)))

# LEMMA
def lit.right(+v: Cd.Val, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, kd: K1.P2(K1.No(g), K1.Yes(Ks.Val.is_const(v))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.lit{v}, ls, n, g, x, n0, env, fs)) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), env, fs}):
  match kd:
    case Tuple{+gf, +c}:
      En.here.use(Cd.Code.lit{v}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
        lit.runs(v, c, p, x, n0, q, env, fs, n, s, a => m => Fl.Code.ret{a}, env2 => a => _ => _ => _ => j =>
          Kt.end(p, x, n0, q, Fl.State{Fl.Code.ret{a}, env2, fs}, De.atom.use(Fl.Atom.val(env2, a), R.Cx.env(x), v, N.End.right(Fl.State{Fl.Code.ret{a}, env2, fs}, x, n0, q), j, u => e2 => d => (u, (e2, (True{}, (v, (kf, (False{}, (d, (Nl.const.term(v, c), (En.below.term(g, x, fs, kf, gf, b0), lit.gets.of(x, n0, m, v, kf, le, Ru.at.ends(x, m, Cd.State{Cd.Code.lit{v}, xs, kf}, v, kf, e, Ru.lit.run(v, R.Cx.defs(x), xs, kf))))))))))))))))
