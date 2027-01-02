# Drive, codes: new names
# =======================
#
# A new name of the table for a value of K, and the states that go on with it.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_sym.bend as Sy
import ./code_st.bend as St
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ./tab_names.bend as Stab_na
import ./name_build.bend as Sname_b
import ./tab_call.bend as Stab_ca
import ./terms.bend as Te

# Names
# -----

def grown.snoc(+r: D.Rho(), +w: Maybe<&2, Cd.Val>) -> R.Grown(r, D.Rho.snoc(r, w)):
  ([w], Stab_na.rho.snoc.append(r, w))

# how many names a table that is right has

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
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Sname_b.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  Stab_na.rho.last(r, Some{v})

# a name for the value v, of which the node nd says what it is
def makes.node(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +nd: Dr.Node, +v: Cd.Val, c: K.Yes(Ks.Val.is_clean(v)), s: R.Node.says(nd),
  k: R.Known(nd, R.Cx.env(x), env, D.Rho.snoc(r, Some{v}), v)) -> A.Makes(Dr.Tab.node(t, nd, Dr.Sort.any{}), x, env, r, v):
  (D.Rho.snoc(r, Some{v}), (grown.snoc(r, Some{v}), (T.tab.add(t, x, env, r, h, Dr.Ent{None{}, nd, Dr.Sort.any{}, None{}}, v, (c, (s, (k, (Unit{}, (Unit{}, Unit{})))))), next.den(t, x, env, r, h, v))))

def trim.ok(+s: Dr.St, +t: Dr.Tab, +i: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), k: R.Named(r, i)) -> R.Right(Dr.St.trim(s, t, i), x, env):
  By.bool(Nat.is_eq(Dr.Tab.left(Dr.Node.room(Dr.Ent.node(Dr.Tab.at(t, i))), t, [Dr.Sym.nam{i}]), 0n), big => R.Right(Dr.St.big(big, s, i), x, env), (r, (n, T.st.task(s, x, env, r, n, h, i, k))), (r, (n, h)))

# s goes on with the code c2, whose environment gets the value v that m names
def named.next(m: Dr.Named, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +c2: Cd.Code, +e2: List<&2, Dr.Sym>, +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +xs: Cd.Val, +b: R.is.defs2(x, r, e2, xs),
  +k: {R.Cx.at(x, 1n+n) == Te.next.snoc(c2, xs, v, gs) : Cd.Step}) -> R.Right(Dr.St.named(Te.st.code(c, e, fs, t, o), c2, e2, m), x, env):
  match m:
    case Dr.Named{Dr.Sym.nam{+i}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      K.both(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, Dr.Sym.nam{i}), v), R.Right(Dr.St.named(Te.st.code(c, e, fs, t, o), c2, e2, m), x, env), q2, tb => d => trim.ok(Dr.St.go(Te.st.code(c, e, fs, t, o), c2, Dr.Syms.snoc(e2, Dr.Sym.nam{i}), t2), t2, i, x, env, p, 1n+n,
          St.go.at(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.nam{i}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
            Stab_ca.syms.snoc(e2, Dr.Sym.nam{i}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k), (v, d)))
    case Dr.Named{Dr.Sym.imm{+u}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      St.go.next(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.imm{u}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
        Stab_ca.syms.snoc(e2, Dr.Sym.imm{u}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k)
    case Dr.Named{Dr.Sym.con{+y, +z}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      (tb, d) = q2
      St.go.next(c, e, fs, t, o, x, env, r, n, h, c2, Dr.Syms.snoc(e2, Dr.Sym.con{y, z}), t2, env, p, g, tb, gs, a, Cd.Val.snoc(xs, v),
        Stab_ca.syms.snoc(e2, Dr.Sym.con{y, z}, R.Cx.defs(x), p, xs, v, T.syms.grow(R.Cx.defs(x), r, p, g, e2, xs, b), d), k)

# the same, when the frames get the value that m names, after some steps
def named.ret(m: Dr.Named, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(Te.st.code(c, e, fs, t, o), x, env, r, n),
  +v: Cd.Val, mk: A.Makes(m, x, env, r, v), +gs: List<&2, Cd.Frame>, +a: St.Below(fs, x, r, gs), +j: Nat, +k: {R.Cx.at(x, 1n+Nat.add(n, j)) == Cd.Step.ret(v, gs) : Cd.Step}, +l: R.Held(x, 1n+Nat.add(n, j), 4n, R.Hands(v, gs))) ->
  R.Right(Dr.St.named.ret(Te.st.code(c, e, fs, t, o), m), x, env):
  match m:
    case Dr.Named{Dr.Sym.nam{+i}, +t2}:
      (+p, q) = mk
      (+g, q2) = q
      K.both(R.TabOk(t2, x, env, p), R.Is(D.Sym.den(R.Cx.defs(x), p, Dr.Sym.nam{i}), v), R.Right(Dr.St.named.ret(Te.st.code(c, e, fs, t, o), m), x, env), q2, tb => d => trim.ok(Dr.St{Dr.Run.val{Dr.Sym.nam{i}}, fs, t2, Dr.Mode.moved(o)}, t2, i, x, env, p, 1n+Nat.add(n, j),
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
