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
import ../../Drive/proofs/tab_nat.bend as Tn
import ../../Drive/proofs/drive_end.bend as De
import ../../Drive/proofs/run_steps.bend as Rs
import ../../Drive/proofs/world_rounds.bend as Wr
import ../impl.bend as Fa
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_code.bend as C
import ./run_step_ends.bend as En
import ./run_step_op.bend as Op
import ./run_step_bind.bend as Bi

# The value
# ---------

# what comes after the block made the constant v, when it had the values env before
def Then(-p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -go: Fl.Atom -> Nat -> Fl.Code, -v: Cd.Val) -> Type:
  @+env2: Fl.Val -> @+a: Fl.Atom -> @+m: Nat -> @+mo: Tk.More(env, env2) -> @+l: {Fl.Val.length(env2) == m : Nat} -> @+i: R.Atom.is(R.Cx.env(x), env2, a, v) -> N.Runs(p, x, n, q, Fl.State{go(a)(m), env2, fs})

# a number, or else the pairs
def number.or(m: Maybe<&2, Fl.Val>, +v: Cd.Val, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +n1: Nat, +l: {Fl.Val.length(env) == n1 : Nat}, -go: Fl.Atom -> Nat -> Fl.Code, -rest: (Fl.Atom -> Nat -> Fl.Code) -> Fl.Code,
  i: Nl.Lit.is(m, False{}, R.Cx.defs(x), v), k: Then(p, x, n, q, env, fs, go, v), f: @k: Then(p, x, n, q, env, fs, go, v) -> N.Runs(p, x, n, q, Fl.State{rest(go), env, fs})) -> N.Runs(p, x, n, q, Fl.State{Fa.Lit.or(m, n1, go, rest), env, fs}):
  match m:
    case Some{+w}:
      k(env)(Fl.Atom.imm{w})(n1)(Tk.more.refl(env))(l)(V.val.imm(R.Cx.env(x), w, v, i))
    case None{}:
      f(k)

# the pair of the constants at the atoms a and b
def pair.next(+q0: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +a: Fl.Atom, +b: Fl.Atom, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, -go: Fl.Atom -> Nat -> Fl.Code, k: Then(p, x, n, q, env, fs, go, Cd.Val.tup{q0, y, z}), +ty: Bi.IsTerm(y), +tz: Bi.IsTerm(z),
  +env3: Fl.Val, +n3: Nat, +mo: Tk.More(env, env3), +l: {Fl.Val.length(env3) == n3 : Nat}, +u: Fl.Val, +v: Fl.Val, +e1: {Fl.Atom.val(env3, a) == Some{u} : Maybe<&2, Fl.Val>}, +d1: R.Is(D.Val.den(R.Cx.env(x), u), y),
  +e2: {Fl.Atom.val(env3, b) == Some{v} : Maybe<&2, Fl.Val>}, +d2: R.Is(D.Val.den(R.Cx.env(x), v), z)) -> N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.tup{q0, a, b}, go(Fl.Atom.loc{n3})(1n+n3)}, env3, fs}):
  +w = {Fl.Val.tup{q0, u, v} : Fl.Val}
  Op.op.runs(p, x, n, q, Fl.Op.tup{q0, a, b}, go(Fl.Atom.loc{n3})(1n+n3), env3, fs, w,
    Op.both.fine(a, b, env3, Op.atom.fine(a, env3, u, e1, Bi.fine.val(R.Cx.env(x), u, y, d1, ty)), Op.atom.fine(b, env3, v, e2, Bi.fine.val(R.Cx.env(x), v, z, d2, tz))), Op.tup.op(q0, a, b, env3, u, v, e1, e2), {==},
    k(Fl.Val.snoc(env3, w))(Fl.Atom.loc{n3})(1n+n3)(Op.more.trans(env, env3, Fl.Val.snoc(env3, w), mo, Tk.snoc.more(env3, w)))(Op.last.length(env3, w, n3, l))(
      Two.last.den(env3, w, n3, R.Cx.env(x), Cd.Val.tup{q0, y, z}, Equal.sym(Nat, Fl.Val.length(env3), n3, l), Vk.pair.mk(q0, D.Val.den(R.Cx.env(x), u), D.Val.den(R.Cx.env(x), v), y, z, d1, d2, Tk.and.i(Ks.Val.is_term(y), Ks.Val.is_term(z), ty, tz)))))

def lit.runs(v: Cd.Val, +c: R.True(Ks.Val.is_const(v)), -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +n1: Nat, +l: {Fl.Val.length(env) == n1 : Nat}, -go: Fl.Atom -> Nat -> Fl.Code, k: Then(p, x, n, q, env, fs, go, v)) -> N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(v, n1, go), env, fs}):
  match v:
    case Cd.Val.lab{+j}:
      k(env)(Fl.Atom.imm{Fl.Val.lab{j}})(n1)(Tk.more.refl(env))(l)({==})
    case Cd.Val.rfl{}:
      k(env)(Fl.Atom.imm{Fl.Val.rfl{}})(n1)(Tk.more.refl(env))(l)({==})
    case Cd.Val.tup{+q0, +a, +b}:
      +ca = {Tk.and.l(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : R.True(Ks.Val.is_const(a))}
      +cb = {Tk.and.r(Ks.Val.is_const(a), Ks.Val.is_const(b), c) : R.True(Ks.Val.is_const(b))}
      number.or(Fc.Lit.number(Cd.Val.tup{q0, a, b}), Cd.Val.tup{q0, a, b}, p, x, n, q, env, fs, n1, l, go,
        go2 => Fa.Lit.code(a, n1, x1 => n2 => Fa.Lit.code(b, n2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go2(Fl.Atom.loc{n3})(1n+n3)})), Nl.lit.number(Cd.Val.tup{q0, a, b}, R.Cx.defs(x)), k, k0 =>
          lit.runs(a, ca, p, x, n, q, env, fs, n1, l, x1 => n2 => Fa.Lit.code(b, n2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}), env2 => x1 => n2 => mo2 => l2 => i1 =>
            lit.runs(b, cb, p, x, n, q, env2, fs, n2, l2, y1 => n3 => Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}, env3 => y1 => n3 => mo3 => l3 => i2 =>
              De.atom.use(Fl.Atom.val(env2, x1), R.Cx.env(x), a, N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}, env3, fs}), i1, u => e1 => d1 =>
                De.atom.use(Fl.Atom.val(env3, y1), R.Cx.env(x), b, N.Runs(p, x, n, q, Fl.State{Fl.Code.op{Fl.Op.tup{q0, x1, y1}, go(Fl.Atom.loc{n3})(1n+n3)}, env3, fs}), i2, w => e2 => d2 =>
                  pair.next(q0, a, b, x1, y1, p, x, n, q, env, fs, go, k0, Nl.const.term(a, ca), Nl.const.term(b, cb), env3, n3, Op.more.trans(env, env2, env3, mo2, mo3), l3, u, w, Tk.atom.grow(x1, env2, env3, u, mo3, e1), d1, e2, d2))))))
    case Cd.Val.opq{}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.opq{}, n1, go), env, fs}), c)
    case Cd.Val.fun{+d, +f, +ws}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.fun{d, f, ws}, n1, go), env, fs}), c)
    case Cd.Val.exp{+f, +ws}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.exp{f, ws}, n1, go), env, fs}), c)
    case Cd.Val.pap{+j, +d, +ws}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.pap{j, d, ws}, n1, go), env, fs}), c)
    case Cd.Val.nil{}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.nil{}, n1, go), env, fs}), c)
    case Cd.Val.con{+a, +b}:
      Tk.ff(N.Runs(p, x, n, q, Fl.State{Fa.Lit.code(Cd.Val.con{a, b}, n1, go), env, fs}), c)

# The instruction
# ---------------

def lit.gets.of(+x: R.Cx, +n0: Nat, +m: Nat, +v: Cd.Val, +kf: List<&2, Cd.Frame>, le: R.True(Nat.is_le(n0, m)),
  h: Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(m, j)) == Cd.Step.ret(v, kf) : Cd.Step}, R.Held(x, 1n+Nat.add(m, j), 4n, R.Hands(v, kf)))>) -> N.Gets(x, n0, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf)):
  match h:
    case Tuple{+j, Tuple{e, w}}:
      (1n+Nat.add(m, j), (Wr.le.lt(n0, Nat.add(m, j), Tn.le.trans(n0, m, Nat.add(m, j), le, Rs.add.le.l(m, j))), (e, w)))

# K gives the constant to its frames
def lit.gets(+x: R.Cx, +n0: Nat, +m: Nat, +v: Cd.Val, +xs: Cd.Val, +kf: List<&2, Cd.Frame>, +le: R.True(Nat.is_le(n0, m)), +e: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.lit{v}, xs, kf}} : Cd.Step}) -> N.Gets(x, n0, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf)):
  lit.gets.of(x, n0, m, v, kf, le, Ru.at.ends(x, m, Cd.State{Cd.Code.lit{v}, xs, kf}, v, kf, e, Ru.lit.run(v, R.Cx.defs(x), xs, kf)))

def lit.end(+a: Fl.Atom, -p: Fs.Prog, +x: R.Cx, -n: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +v: Cd.Val, +kf: List<&2, Cd.Frame>, i: R.Atom.is(R.Cx.env(x), env, a, v), t: Bi.IsTerm(v), b: N.Below(R.Cx.env(x), False{}, fs, kf), gt: N.Gets(x, n, Cd.Step.ret(v, kf), 4n, R.Hands(v, kf))) ->
  N.Runs(p, x, n, q, Fl.State{Fl.Code.ret{a}, env, fs}):
  Kt.end(p, x, n, q, Fl.State{Fl.Code.ret{a}, env, fs}, De.atom.use(Fl.Atom.val(env, a), R.Cx.env(x), v, N.End.right(Fl.State{Fl.Code.ret{a}, env, fs}, x, n, q), i, u => e => d => (u, (e, (True{}, (v, (kf, (False{}, (d, (t, (b, gt)))))))))))

# LEMMA
def lit.right(+v: Cd.Val, -p: Fs.Prog, +x: R.Cx, +ls: List<&2, Ps.Lv>, +n: Nat, +g: Bool, kd: K.P2(K.False(g), K.True(Ks.Val.is_const(v))), +n0: Nat, -q: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, hr: C.Here(Cd.Code.lit{v}, ls, n, g, x, n0, env, fs)) ->
  N.Runs(p, x, n0, q, Fl.State{Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), env, fs}):
  match kd:
    case Tuple{+gf, +c}:
      En.here.use(Cd.Code.lit{v}, ls, n, g, x, n0, env, fs, N.Runs(p, x, n0, q, Fl.State{Fa.Lit.code(v, n, a => m => Fl.Code.ret{a}), env, fs}), hr, m => xs => kf => le => e => i => s => b0 =>
        lit.runs(v, c, p, x, n0, q, env, fs, n, s, a => m => Fl.Code.ret{a}, env2 => a => _ => _ => _ => j =>
          lit.end(a, p, x, n0, q, env2, fs, v, kf, j, Nl.const.term(v, c), En.below.term(g, x, fs, kf, gf, b0), lit.gets(x, n0, m, v, xs, kf, le, e))))
