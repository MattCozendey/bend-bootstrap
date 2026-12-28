# selection: valid expressions
# ============================
#
# The words that the environment of a code holds, and those of its atoms.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ./valid.bend as V

# More locals
# -----------

def exp.more(e: Nt.Exp, +n: Nat, +m: Nat, +l: V.Le(n, m), h: V.Exp.ok(e, n)) -> V.Exp.ok(e, m):
  match e:
    case Nt.Exp.loc{+i}:
      K.lt.le.lt(i, n, m, h, l)
    case Nt.Exp.imm{_}:
      h
    case Nt.Exp.reg{_}:
      h
    case Nt.Exp.load{x, _}:
      exp.more(x, n, m, l, h)
    case Nt.Exp.field{_, x, _}:
      exp.more(x, n, m, l, h)
    case Nt.Exp.byte{x, y}:
      (a, b) = h
      (exp.more(x, n, m, l, a), exp.more(y, n, m, l, b))
    case Nt.Exp.op{_, x, y}:
      (o, (a, b)) = h
      (o, (exp.more(x, n, m, l, a), exp.more(y, n, m, l, b)))
    case Nt.Exp.if{_, x, y, u, v}:
      (o, (a, (b, (c, d)))) = h
      (o, (exp.more(x, n, m, l, a), (exp.more(y, n, m, l, b), (exp.more(u, n, m, l, c), exp.more(v, n, m, l, d)))))

def exps.more(es: List<&2, Nt.Exp>, +n: Nat, +m: Nat, +l: V.Le(n, m), h: V.Exps.ok(es, n)) -> V.Exps.ok(es, m):
  match es:
    case Nil{}:
      Unit{}
    case Con{e, rest}:
      (a, b) = h
      (exp.more(e, n, m, l, a), exps.more(rest, n, m, l, b))

# a code that is fine with n locals is fine with more
def ins.more(c: Nt.Ins, +n: Nat, +m: Nat, +l: V.Le(n, m), -fs: List<&2, Nt.Fun>, h: V.Ins.ok(c, n, fs)) -> V.Ins.ok(c, m, fs):
  match c:
    case Nt.Ins.let{+e, +d}:
      (a, b) = h
      (exp.more(e, n, m, l, a), ins.more(d, 1n+n, 1n+m, l, fs, b))
    case Nt.Ins.if{_, +x, +y, +g, +k}:
      (t, h1) = h
      (a, h2) = h1
      (b, h3) = h2
      (u, v) = h3
      (t, (exp.more(x, n, m, l, a), (exp.more(y, n, m, l, b), (ins.more(g, n, m, l, fs, u), ins.more(k, n, m, l, fs, v)))))
    case Nt.Ins.cell{_, +es, +d}:
      (a, b) = h
      (exps.more(es, n, m, l, a), ins.more(d, 1n+n, 1n+m, l, fs, b))
    case Nt.Ins.call{_, +es, +d}:
      (a, h1) = h
      (u, b) = h1
      (exps.more(es, n, m, l, a), (u, ins.more(d, 1n+n, 1n+m, l, fs, b)))
    case Nt.Ins.fix{_, +x, +y, +z, _, +es, +d}:
      (t, h1) = h
      (a, h2) = h1
      (b, h3) = h2
      (w, h4) = h3
      (q, h5) = h4
      (u, v) = h5
      (t, (exp.more(x, n, m, l, a), (exp.more(y, n, m, l, b), (exp.more(z, n, m, l, w), (exps.more(es, n, m, l, q), (u, ins.more(d, 1n+n, 1n+m, l, fs, v)))))))
    case Nt.Ins.store{+a0, _, +e, +d}:
      (a, h1) = h
      (b, v) = h1
      (exp.more(a0, n, m, l, a), (exp.more(e, n, m, l, b), ins.more(d, n, m, l, fs, v)))
    case Nt.Ins.set{_, +e, +d}:
      (t, h1) = h
      (b, v) = h1
      (t, (exp.more(e, n, m, l, b), ins.more(d, n, m, l, fs, v)))
    case Nt.Ins.put{+a0, +x, +e, +d}:
      (a, h1) = h
      (b, h2) = h1
      (w, v) = h2
      (exp.more(a0, n, m, l, a), (exp.more(x, n, m, l, b), (exp.more(e, n, m, l, w), ins.more(d, n, m, l, fs, v))))
    case Nt.Ins.grow{+e, +d}:
      (a, b) = h
      (exp.more(e, n, m, l, a), ins.more(d, 1n+n, 1n+m, l, fs, b))
    case Nt.Ins.flat_get{+e, +d}:
      (a, b) = h
      (exp.more(e, n, m, l, a), ins.more(d, 1n+n, 1n+m, l, fs, b))
    case Nt.Ins.flat_set{+a0, +e, +d}:
      (a, h1) = h
      (b, v) = h1
      (exp.more(a0, n, m, l, a), (exp.more(e, n, m, l, b), ins.more(d, n, m, l, fs, v)))
    case Nt.Ins.flat_grow{+e, +d}:
      (a, b) = h
      (exp.more(e, n, m, l, a), ins.more(d, 1n+n, 1n+m, l, fs, b))
    case Nt.Ins.jump{_, +es}:
      (a, t) = h
      (exps.more(es, n, m, l, a), t)
    case Nt.Ins.goto{+e, +es}:
      (a, h1) = h
      (b, t) = h1
      (exp.more(e, n, m, l, a), (exps.more(es, n, m, l, b), t))
    case Nt.Ins.ret{+e}:
      exp.more(e, n, m, l, h)
    case Nt.Ins.trap{}:
      h

def le.up(b: Nat, +c: Nat) -> V.Le(c, Nat.add(b, c)):
  match b:
    case 0n:
      K.le.refl(c)
    case 1n+(+p):
      K.le.succ(c, Nat.add(p, c), le.up(p, c))

def lt.one(+n: Nat) -> V.T(Nat.is_lt(n, 1n+n)):
  K.le.lt(n, 1n+n, K.le.refl(n))

def lt.two(+n: Nat) -> V.T(Nat.is_lt(n, 2n+n)):
  K.le.lt(n, 2n+n, le.up(1n, n))

# Locals and loads
# ----------------

def exps.locs(p: Nat, +i: Nat, +n: Nat, +es: List<&2, Nt.Exp>, +l: V.Le(Nat.add(p, i), n), +h: V.Exps.ok(es, n)) -> V.Exps.ok(Sl.Exp.locs(p, i, es), n):
  match p:
    case 0n:
      h
    case 1n+(+q):
      (K.le.lt(i, n, K.le.trans(1n+i, 1n+Nat.add(q, i), n, le.up(q, i), l)),
        exps.locs(q, 1n+i, n, es, (%Equal.sym(Nat, Nat.add(q, 1n+i), 1n+Nat.add(q, i), K.add.succ(q, i)) : V.Le(_, n); l), h))

def exps.loads(p: Nat, +l: Nat, +i: Nat, +n: Nat, +h: V.T(Nat.is_lt(l, n))) -> V.Exps.ok(Sl.Exp.loads(p, l, i), n):
  match p:
    case 0n:
      Unit{}
    case 1n+(+q):
      (h, exps.loads(q, l, 1n+i, n, h))

def exps.append(es: List<&2, Nt.Exp>, +fs: List<&2, Nt.Exp>, +n: Nat, h: V.Exps.ok(es, n), g: V.Exps.ok(fs, n)) -> V.Exps.ok(List.append(&2, Nt.Exp, es, fs), n):
  match es:
    case Nil{}:
      g
    case Con{_, rest}:
      (a, b) = h
      (a, exps.append(rest, fs, n, b, g))

# Environments
# ------------

def Env.ok(env: Sl.Env, +n: Nat) -> Data:
  match env:
    case Sl.Env{_, es}:
      V.Exps.ok(es, n)

def env.more(env: Sl.Env, +n: Nat, +m: Nat, l: V.Le(n, m), h: Env.ok(env, n)) -> Env.ok(env, m):
  match env:
    case Sl.Env{_, es}:
      exps.more(es, n, m, l, h)

def exps.get(es: List<&2, Nt.Exp>, j: Nat, +n: Nat, h: V.Exps.ok(es, n)) -> V.Exp.ok(Sl.Exp.or(List.get(&2, Nt.Exp, es, j)), n):
  match es j:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      (a, _) = h
      a
    case Con{_, rest} 1n+p:
      (_, b) = h
      exps.get(rest, p, n, b)

def env.at(env: Sl.Env, i: Nat, +n: Nat, h: Env.ok(env, n)) -> V.Exp.ok(Sl.Env.at(env, i), n):
  match env:
    case Sl.Env{+m, es}:
      exps.get(es, Nat.sub(m, 1n+i), n, h)

def env.snoc(env: Sl.Env, +e: Nt.Exp, +n: Nat, h: Env.ok(env, n), g: V.Exp.ok(e, n)) -> Env.ok(Sl.Env.snoc(env, e), n):
  match env:
    case Sl.Env{_, _}:
      (g, h)

def env.with(es: List<&2, Nt.Exp>, +env: Sl.Env, +n: Nat, h: V.Exps.ok(es, n), g: Env.ok(env, n)) -> Env.ok(Sl.Env.with(es, env), n):
  match es:
    case Nil{}:
      g
    case Con{+e, rest}:
      (a, b) = h
      env.with(rest, Sl.Env.snoc(env, e), n, b, env.snoc(env, e, n, g, a))

def exps.set(es: List<&2, Nt.Exp>, j: Nat, +e: Nt.Exp, +n: Nat, h: V.Exps.ok(es, n), g: V.Exp.ok(e, n)) -> V.Exps.ok(List.set(&2, Nt.Exp, es, j, e), n):
  match es j:
    case Nil{} _:
      Unit{}
    case Con{_, _} 0n:
      (_, b) = h
      (g, b)
    case Con{_, rest} 1n+p:
      (a, b) = h
      (a, exps.set(rest, p, e, n, b, g))

def env.set(env: Sl.Env, +i: Nat, +e: Nt.Exp, +n: Nat, h: Env.ok(env, n), g: V.Exp.ok(e, n)) -> Env.ok(Sl.Env.set(env, i, e), n):
  match env:
    case Sl.Env{+m, es}:
      exps.set(es, Nat.sub(m, 1n+i), e, n, h, g)

def env.of(+es: List<&2, Nt.Exp>, +n: Nat, h: V.Exps.ok(es, n)) -> Env.ok(Sl.Env.of(es), n):
  env.with(es, Sl.Env{0n, Nil{}}, n, h, Unit{})

# Atoms
# -----

def fit.some(b: Bool, w: Nt.Wd, h: V.T(b)) -> V.T(Maybe.is_some(&2, Nt.Wd, Nt.Op.fit(b, w))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def wd.fun(vs: Fl.Val, +w: Nt.Wd, h: V.T(Nt.Wd.is_const(w))) -> V.T(Nt.Wd.is_const(Sl.Wd.fun(vs, w))):
  match vs:
    case Fl.Val.nil{}:
      h
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{_, _}:
      {==}
    case Fl.Val.nat{_}:
      {==}
    case Fl.Val.u32{_}:
      {==}
    case Fl.Val.word{_, _}:
      {==}
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{_, _}:
      {==}
    case Fl.Val.exp{_, _}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

# the word of a value that has no cell may stand in a code
def wd.of(v: Fl.Val, h: V.T(Fl.Val.is_flat(v))) -> V.T(Nt.Wd.is_const(Sl.Wd.of(v))):
  match v:
    case Fl.Val.lab{_}:
      {==}
    case Fl.Val.rfl{}:
      {==}
    case Fl.Val.opq{}:
      {==}
    case Fl.Val.tup{_, _, _}:
      {==}
    case Fl.Val.ctor{+k, vs}:
      wd.fun(vs, Nt.Wd.ctor{k}, {==})
    case Fl.Val.nat{+n}:
      fit.some(Nt.Nat.fits(n), Nt.Wd.nat{n}, h)
    case Fl.Val.u32{U32{_}}:
      {==}
    case Fl.Val.word{+n, w}:
      fit.some(Nat.is_le(n, 32n), Nt.Wd.word{n, w}, h)
    case Fl.Val.odd{_}:
      {==}
    case Fl.Val.fun{+f, vs}:
      wd.fun(vs, Nt.Wd.fun{f}, {==})
    case Fl.Val.exp{+f, vs}:
      wd.fun(vs, Nt.Wd.exp{f}, {==})
    case Fl.Val.nil{}:
      {==}
    case Fl.Val.con{_, _}:
      {==}

def atom.ok(a: Fl.Atom, env: Sl.Env, +n: Nat, h: V.T(Fl.Atom.fits(a)), g: Env.ok(env, n)) -> V.Exp.ok(Sl.Atom.exp(env, a), n):
  match a:
    case Fl.Atom.loc{i}:
      env.at(env, i, n, g)
    case Fl.Atom.imm{v}:
      wd.of(v, h)

def atoms.ok(as: List<&2, Fl.Atom>, +env: Sl.Env, +n: Nat, h: V.T(Fl.Atoms.fit(as)), +g: Env.ok(env, n)) -> V.Exps.ok(Sl.Atom.exps(env, as), n):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      +t = h
      (atom.ok(a, env, n, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit(rest), t), g), atoms.ok(rest, env, n, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit(rest), t), g))

def atoms.length(as: List<&2, Fl.Atom>, +env: Sl.Env) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), atoms.length(rest, env))
