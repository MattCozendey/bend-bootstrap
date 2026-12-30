# Drive, codes: new names
# =======================
#
# A new name of the table for a value of K, and the states that go on with it.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./code_sym.bend as Sy
import ./code_st.bend as St

# Names
# -----

def rho.last(r: D.Rho(), +w: Maybe<&2, Cd.Val>) -> {D.Rho.at(D.Rho.snoc(r, w), D.Rho.length(r)) == w : Maybe<&2, Cd.Val>}:
  match r:
    case Nil{}:
      {==}
    case Con{_, rest}:
      rho.last(rest, w)

def rho.snoc(r: D.Rho(), +w: Maybe<&2, Cd.Val>) -> {D.Rho.snoc(r, w) == List.append(&2, Maybe<&2, Cd.Val>, r, [w]) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+u, +rest}:
      Equal.cong(D.Rho(), D.Rho(), z => Con{u, z}, D.Rho.snoc(rest, w), List.append(&2, Maybe<&2, Cd.Val>, rest, [w]), rho.snoc(rest, w))

def grown.snoc(+r: D.Rho(), +w: Maybe<&2, Cd.Val>) -> R.Grown(r, D.Rho.snoc(r, w)):
  ([w], rho.snoc(r, w))

# how many names a table that is right has
def names.of(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), h: R.TabOk(t, x, env, r)) -> {Dr.Tab.names(t) == D.Rho.length(r) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      (_, p) = h
      (q, _) = p
      q

# and how many values the code has bound
def vals.of(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), h: R.TabOk(t, x, env, r)) -> {Dr.Tab.vals(t) == Fl.Val.length(env) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      (_, p) = h
      (_, q) = p
      (s, _) = q
      s

# the next name stands for w
def next.den(+t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val) -> R.Is(D.Sym.den(R.Cx.defs(x), D.Rho.snoc(r, Some{v}), Dr.Tab.next(t)), v):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  rho.last(r, Some{v})

# a name for the value v, of which the node nd says what it is
def makes.node(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +nd: Dr.Node, +v: Cd.Val, c: R.True(Ks.Val.is_clean(v)), s: R.Node.says(nd),
  k: R.Known(nd, R.Cx.env(x), env, D.Rho.snoc(r, Some{v}), v)) -> A.Makes(Dr.Tab.node(t, nd, Dr.Sort.any{}), x, env, r, v):
  (D.Rho.snoc(r, Some{v}), (grown.snoc(r, Some{v}), (T.tab.add(t, x, env, r, h, Dr.Ent{None{}, nd, Dr.Sort.any{}, None{}}, v, (c, (s, (k, (Unit{}, (Unit{}, Unit{})))))), next.den(t, x, env, r, h, v))))

# States
# ------

# s, once the name i is built when it is big
def big.ok(big: Bool, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +i: Nat, h: R.StOk(s, x, env, r, n), k: R.Named(r, i)) -> R.Right(Dr.St.big(big, s, i), x, env):
  match big:
    case True{}:
      (r, (n, T.st.task(s, x, env, r, n, h, i, k)))
    case False{}:
      (r, (n, h))

def trim.ok(~limits: Cfg.Limits, +s: Dr.St, +t: Dr.Tab, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), k: R.Named(r, i)) -> R.Right(Dr.St.trim(~limits, s, t, i), x, env):
  big.ok(Nat.is_eq(Dr.Tab.left(Dr.Node.room(~limits, Dr.Ent.node(Dr.Tab.at(t, i))), t, [Dr.Sym.nam{i}]), 0n), s, x, env, r, n, i, h, k)

# s goes on with the code c2, whose environment gets the value v that m names
def named.next(~limits: Cfg.Limits, m: Dr.Named, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +xs: Cd.Val, +b: R.Is(D.Syms.den(R.Cx.defs(x), r, e2), xs),
  +k: {R.Cx.at(x, 1n+n) == Cd.Step.next{Cd.State{c2, Cd.Val.snoc(xs, v), gs}} : Cd.Step}) -> R.Right(Dr.St.named(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, c2, e2, m), x, env):
  match m:
    case Dr.Named{Dr.Sym.nam{+i}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      Ki.p2.use(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, Dr.Sym.nam{i}), v), R.Right(Dr.St.named(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, c2, e2, Dr.Named{Dr.Sym.nam{i}, t2}), x, env), q2,
        tb => d => trim.ok(~limits, Dr.St.go(Dr.St{Dr.Run.code{c, e}, fs, t, o}, c2, Dr.Syms.snoc(e2, Dr.Sym.nam{i}), t2), t2, i, x, env, p, 1n+n,
          St.go.at(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.nam{i}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
            Sy.syms.snoc(e2, Dr.Sym.nam{i}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k), (v, d)))
    case Dr.Named{Dr.Sym.imm{+u}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      St.go.next(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.imm{u}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
        Sy.syms.snoc(e2, Dr.Sym.imm{u}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k)
    case Dr.Named{Dr.Sym.con{+y, +z}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      St.go.next(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.con{y, z}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
        Sy.syms.snoc(e2, Dr.Sym.con{y, z}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k)

# the same, when the frames get the value that m names, after some steps
def named.ret(~limits: Cfg.Limits, m: Dr.Named, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Dr.St{Dr.Run.code{c, e}, fs, t, o}, x, env, r, n),
  +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +j: Nat, +k: {R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, +l: R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))) ->
  R.Right(Dr.St.named.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, m), x, env):
  match m:
    case Dr.Named{Dr.Sym.nam{+i}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      Ki.p2.use(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, Dr.Sym.nam{i}), v), R.Right(Dr.St.named.ret(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Named{Dr.Sym.nam{i}, t2}), x, env), q2,
        tb => d => trim.ok(~limits, Dr.St{Dr.Run.val{Dr.Sym.nam{i}}, fs, t2, Dr.Mode.moved(o)}, t2, i, x, env, p, 1n+Nat.add(n, j),
          St.val.at(c, e, fs, t, o, x, env, r, n, h, Dr.Sym.nam{i}, t2, p, g, tb, gs, a, v, d, j, k, l), (v, d)))
    case Dr.Named{Dr.Sym.imm{+u}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      (p, (1n+Nat.add(n, j), St.val.at(c, e, fs, t, o, x, env, r, n, h, Dr.Sym.imm{u}, t2, p, g, tb, gs, a, v, d, j, k, l)))
    case Dr.Named{Dr.Sym.con{+y, +z}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      (p, (1n+Nat.add(n, j), St.val.at(c, e, fs, t, o, x, env, r, n, h, Dr.Sym.con{y, z}, t2, p, g, tb, gs, a, v, d, j, k, l)))
