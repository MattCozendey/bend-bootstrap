# Drive, tests: entries that say more
# ===================================
#
# A test tells the optimizer more of a value: the entry of its name gets another node, or
# the constant that the value is.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./code_act.bend as Ac

# Another node
# ------------

# a node that says how K sees a value: what a test or an instruction found out
def Node.is_view(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.norm{_}:
      True{}
    case Dr.Node.view{_, _}:
      True{}
    case Dr.Node.two{_, _, _}:
      True{}
    case _:
      False{}

# the place where a value is does not depend on such a node, when the old one is no
# closure
def built.imm(clo: Bool, -E: D.Env, -u: Fl.Val, -v: Cd.Val, c: {clo == False{} : Bool}, h: R.Imm.is(clo, E, u, v)) -> R.Is(D.Imm.den(D.Env.defs(E), u), v):
  match clo:
    case True{}:
      K.ft(R.Is(D.Imm.den(D.Env.defs(E), u), v), c)
    case False{}:
      h

# the parts of an entry that the node nd2 changes
def Shown(-at: Maybe<&2, Fl.Atom>, -nd: Dr.Node, -E: D.Env, -env: Fl.Val, -v: Cd.Val) -> Data:
  R.P2(R.Built(at, nd, E, env, v), R.Picked(at, nd, env))

def shown.norm(at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, -a: Fl.Atom, -E: D.Env, -env: Fl.Val, -v: Cd.Val, c: {R.Node.is_closure(nd) == False{} : Bool}, h: R.Built(at, nd, E, env, v)) -> Shown(at, Dr.Node.norm{a}, E, env, v):
  match at:
    case None{}:
      (Unit{}, Unit{})
    case Some{Fl.Atom.loc{_}}:
      (h, Unit{})
    case Some{Fl.Atom.imm{+u}}:
      (built.imm(R.Node.is_closure(nd), E, u, v, c, h), Unit{})

def shown.view(at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, -k: List<&2, Word(8n)>, -as: List<&2, Dr.Sym>, -E: D.Env, -env: Fl.Val, -v: Cd.Val, c: {R.Node.is_closure(nd) == False{} : Bool}, h: R.Built(at, nd, E, env, v)) -> Shown(at, Dr.Node.view{k, as}, E, env, v):
  match at:
    case None{}:
      (Unit{}, Unit{})
    case Some{Fl.Atom.loc{_}}:
      (h, Unit{})
    case Some{Fl.Atom.imm{+u}}:
      (built.imm(R.Node.is_closure(nd), E, u, v, c, h), Unit{})

def shown.two(at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, -l: Dr.Sym, -a: Dr.Sym, -b: Dr.Sym, -E: D.Env, -env: Fl.Val, -v: Cd.Val, c: {R.Node.is_closure(nd) == False{} : Bool}, h: R.Built(at, nd, E, env, v)) -> Shown(at, Dr.Node.two{l, a, b}, E, env, v):
  match at:
    case None{}:
      (Unit{}, Unit{})
    case Some{Fl.Atom.loc{_}}:
      (h, Unit{})
    case Some{Fl.Atom.imm{+u}}:
      (built.imm(R.Node.is_closure(nd), E, u, v, c, h), Unit{})

def shown(nd2: Dr.Node, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, -E: D.Env, -env: Fl.Val, -v: Cd.Val, n: R.True(Node.is_view(nd2)), +c: {R.Node.is_closure(nd) == False{} : Bool}, +h: R.Built(at, nd, E, env, v)) -> Shown(at, nd2, E, env, v):
  match nd2:
    case Dr.Node.norm{a}:
      shown.norm(at, nd, a, E, env, v, c, h)
    case Dr.Node.view{k, as}:
      shown.view(at, nd, k, as, E, env, v, c, h)
    case Dr.Node.two{l, a, b}:
      shown.two(at, nd, l, a, b, E, env, v, c, h)
    case Dr.Node.any{}:
      K.ff(Shown(at, Dr.Node.any{}, E, env, v), n)
    case Dr.Node.tup{q, a, b}:
      K.ff(Shown(at, Dr.Node.tup{q, a, b}, E, env, v), n)
    case Dr.Node.row{as}:
      K.ff(Shown(at, Dr.Node.row{as}, E, env, v), n)
    case Dr.Node.ctor{k, as}:
      K.ff(Shown(at, Dr.Node.ctor{k, as}, E, env, v), n)
    case Dr.Node.fun{d, f, vs}:
      K.ff(Shown(at, Dr.Node.fun{d, f, vs}, E, env, v), n)
    case Dr.Node.pap{k, d, p}:
      K.ff(Shown(at, Dr.Node.pap{k, d, p}, E, env, v), n)
    case Dr.Node.exp{f, vs}:
      K.ff(Shown(at, Dr.Node.exp{f, vs}, E, env, v), n)
    case Dr.Node.part{s, f, j}:
      K.ff(Shown(at, Dr.Node.part{s, f, j}, E, env, v), n)
    case Dr.Node.rest{s, i}:
      K.ff(Shown(at, Dr.Node.rest{s, i}, E, env, v), n)
    case Dr.Node.tail{s, i, as}:
      K.ff(Shown(at, Dr.Node.tail{s, i, as}, E, env, v), n)
    case Dr.Node.open{i}:
      K.ff(Shown(at, Dr.Node.open{i}, E, env, v), n)
    case Dr.Node.prim{p, a, b}:
      K.ff(Shown(at, Dr.Node.prim{p, a, b}, E, env, v), n)
    case Dr.Node.pick{o, a, b, s, t}:
      K.ff(Shown(at, Dr.Node.pick{o, a, b, s, t}, E, env, v), n)

def with.of(-at: Maybe<&2, Fl.Atom>, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, a: R.True(Ks.Val.is_clean(v)), b: Shown(at, nd, R.Cx.env(x), env, v),
  k: R.Known(nd, R.Cx.env(x), env, r, v), s: R.Sorted(so, at, x, i, env, v), u: R.Up(up, r)) -> R.EntOk(Dr.Ent{at, nd, so, up}, x, i, env, r, v):
  (b1, w) = b
  (a, (b1, (k, (s, (u, w)))))

# the entry e with the node nd2, when names stand for more, and the code has bound more
# values
def with.ok(e: Dr.Ent, +nd2: Dr.Node, +x: R.Cx, -i: Nat, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -v: Cd.Val, h: R.EntOk(e, x, i, env, p, v),
  c: {R.Node.is_closure(Dr.Ent.node(e)) == False{} : Bool}, n: R.True(Node.is_view(nd2)), k: R.Known(nd2, R.Cx.env(x), env2, q, v)) -> R.EntOk(Dr.Ent.with(e, nd2), x, i, env2, q, v):
  match e:
    case Dr.Ent{+at, +nd, so, up}:
      (a, (b, (_, (s, (u, _))))) = h
      with.of(at, nd2, so, up, x, i, env2, q, v, a, shown(nd2, at, nd, R.Cx.env(x), env2, v, n, c, N.built.grow(at, nd, R.Cx.env(x), env, env2, m, v, b)), k, N.sorted.grow(so, at, x, i, env, env2, m, v, s), N.up.less(up, p, q, l, u))

# Constants
# ---------

# a name for the constant u, which is Data
def known.of(-up: Maybe<&2, Nat>, -u: Fl.Val, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, a: R.True(Ks.Val.is_clean(v)), d: R.Is(D.Imm.den(R.Cx.defs(x), u), v), s: R.True(Cd.Val.is_data(v)), w: R.Up(up, r)) ->
  R.EntOk(Dr.Ent{Some{Fl.Atom.imm{u}}, Dr.Node.any{}, Dr.Sort.data{}, up}, x, i, env, r, v):
  (a, (d, (Unit{}, (s, (w, Unit{})))))

# the entry e of a value that turned out to be the constant u
def known.ok(e: Dr.Ent, -u: Fl.Val, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v), d: R.Is(D.Imm.den(R.Cx.defs(x), u), v), s: R.True(Cd.Val.is_data(v))) -> R.EntOk(Dr.Ent.known(e, u), x, i, env, r, v):
  match e:
    case Dr.Ent{at, nd, so, up}:
      (a, (_, (_, (_, (w, _))))) = h
      known.of(up, u, x, i, env, r, v, a, d, s, w)

# Parts of an entry
# -----------------

def ent.clean(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> R.True(Ks.Val.is_clean(v)):
  match e:
    case Dr.Ent{_, _, _, _}:
      (a, _) = h
      a

def ent.built(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> R.Built(Ac.Ent.at(e), Dr.Ent.node(e), R.Cx.env(x), env, v):
  match e:
    case Dr.Ent{_, _, _, _}:
      (_, (b, _)) = h
      b

def ent.known(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> R.Known(Dr.Ent.node(e), R.Cx.env(x), env, r, v):
  match e:
    case Dr.Ent{_, _, _, _}:
      (_, (_, (k, _))) = h
      k

def ent.sorted(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> R.Sorted(Dr.Ent.sort(e), Ac.Ent.at(e), x, i, env, v):
  match e:
    case Dr.Ent{_, _, _, _}:
      (_, (_, (_, (s, _)))) = h
      s
