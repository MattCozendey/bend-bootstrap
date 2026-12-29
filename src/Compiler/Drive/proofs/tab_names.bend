# Drive: symbols and tables of names
# ==================================

import Base
import ../../../Shared/tree_nat.bend as Tn
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_view.bend as Tv
import ./tab_less.bend as L
# the laws of other packages that the proofs use are filled in these files
import ./val_den.bend as Vd
import ./val_imm.bend as Vi

# Symbols
# -------

def T.sym.grow(kd, r, p, g, s, v, h):
  L.sym(kd, r, p, L.less.grown(r, p, g), s, v, h)

def T.syms.grow(kd, r, p, g, ss, xs, h):
  L.syms(kd, r, p, L.less.grown(r, p, g), ss, xs, h)

def T.frs.grow(kd, r, p, g, fs, kf, gs, h):
  L.frs(kd, r, p, L.less.grown(r, p, g), fs, kf, gs, h)

# Entries
# -------
#
# What an entry says stays right when names stand for more, and when the code binds more.

def vals.grow(m: Maybe<&2, Fl.Val>, -m2: Maybe<&2, Fl.Val>, -E: D.Env, -v: Cd.Val, f: @-y: Fl.Val -> {m == Some{y} : Maybe<&2, Fl.Val>} -> {m2 == Some{y} : Maybe<&2, Fl.Val>}, h: R.Is(D.Vals.den(m, E), v)) ->
  R.Is(D.Vals.den(m2, E), v):
  match m:
    case Some{y}:
      %Equal.sym(Maybe<&2, Fl.Val>, m2, Some{y}, f(y, {==})) : R.Is(D.Vals.den(_, E), v)
      h
    case None{}:
      K.no(R.Is(D.Vals.den(m2, E), v), v, h)

def built.grow(at: Maybe<&2, Fl.Atom>, -nd: Dr.Node, -E: D.Env, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), -v: Cd.Val, h: R.Built(at, nd, E, env, v)) -> R.Built(at, nd, E, env2, v):
  match at:
    case None{}:
      h
    case Some{Fl.Atom.loc{+j}}:
      vals.grow(Fl.Val.at(env, j), Fl.Val.at(env2, j), E, v, y => e => K.at.grow(env, env2, j, y, m, e), h)
    case Some{Fl.Atom.imm{_}}:
      h

def rest.none(i: Nat) -> {R.K.rest(i, None{}) == None{} : Maybe<&2, Cd.Val>}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def rest.less(+kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), +i: Nat, +s: Dr.Sym, -v: Cd.Val, h: R.Is(R.K.rest(i, D.Sym.den(kd, p, s)), v)) -> R.Is(R.K.rest(i, D.Sym.den(kd, q, s)), v):
  K.lift(m => R.K.rest(i, m), D.Sym.den(kd, p, s), D.Sym.den(kd, q, s), v, rest.none(i), y => e => L.sym(kd, p, q, l, s, y, e), h)

def other.less(j: Maybe<&2, Nat>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -v: Cd.Val, h: R.Other(j, p, v)) -> R.Other(j, q, v):
  match j:
    case Some{i}:
      L.less.at(p, q, i, v, l, h)
    case None{}:
      h

def known.grow(nd: Dr.Node, +E: D.Env, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -v: Cd.Val, h: R.Known(nd, E, env, p, v)) -> R.Known(nd, E, env2, q, v):
  match nd:
    case Dr.Node.any{}:
      h
    case Dr.Node.norm{Fl.Atom.imm{_}}:
      h
    case Dr.Node.norm{Fl.Atom.loc{j}}:
      (y, (e, n)) = h
      (y, (K.at.grow(env, env2, j, y, m, e), n))
    case Dr.Node.view{k, as}:
      (xs, (d, w)) = h
      (xs, (L.syms(D.Env.defs(E), p, q, l, as, xs, d), w))
    case Dr.Node.two{+a, +b, +c}:
      (k, (x, (y, (e, (da, (db, dc)))))) = h
      (k, (x, (y, (e, (L.sym(D.Env.defs(E), p, q, l, a, Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(k))}, da), (L.sym(D.Env.defs(E), p, q, l, b, x, db), L.sym(D.Env.defs(E), p, q, l, c, y, dc)))))))
    case Dr.Node.part{+s, +f, +j}:
      (k, (x, (y, (ds, (dead, (e, o)))))) = h
      (k, (x, (y, (L.sym(D.Env.defs(E), p, q, l, s, Cd.Val.tup{k, x, y}, ds), (dead, (e, other.less(j, p, q, l, R.K.part(Bool.not(f), x, y), o)))))))
    case Dr.Node.rest{+s, +i}:
      rest.less(D.Env.defs(E), p, q, l, i, s, v, h)
    case Dr.Node.tail{_, _, Nil{}}:
      h
    case Dr.Node.tail{+s, +i, Con{+a, +as}}:
      (d, (xs, (e, f))) = h
      (rest.less(D.Env.defs(E), p, q, l, i, s, v, d), (xs, (L.syms(D.Env.defs(E), p, q, l, Con{a, as}, xs, e), f)))
    case Dr.Node.open{_}:
      h
    case Dr.Node.prim{_, +a, +b}:
      (x, (y, (z, (da, (db, r))))) = h
      (x, (y, (z, (L.sym(D.Env.defs(E), p, q, l, a, D.K.num(x), da), (L.sym(D.Env.defs(E), p, q, l, b, D.K.num(y), db), r)))))
    case Dr.Node.pick{_, +a, +b, +s, +t}:
      (x, (y, (+c, (da, (db, (r, (d, (k, (w, o))))))))) = h
      (x, (y, (c, (L.sym(D.Env.defs(E), p, q, l, a, D.K.num(x), da), (L.sym(D.Env.defs(E), p, q, l, b, D.K.num(y), db), (r, (L.sym(D.Env.defs(E), p, q, l, R.K.pick(c, s, t), v, d),
        (k, (w, L.sym(D.Env.defs(E), p, q, l, R.K.pick(Bool.not(c), s, t), w, o))))))))))
    case Dr.Node.tup{k, a, b}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.tup{k, a, b}, v, h)
    case Dr.Node.row{as}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.row{as}, v, h)
    case Dr.Node.ctor{k, as}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.ctor{k, as}, v, h)
    case Dr.Node.fun{d, f, xs}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.fun{d, f, xs}, v, h)
    case Dr.Node.pap{k, d, a}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.pap{k, d, a}, v, h)
    case Dr.Node.exp{f, xs}:
      L.node(D.Env.defs(E), p, q, l, Dr.Node.exp{f, xs}, v, h)

def stored.grow(at: Maybe<&2, Fl.Atom>, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), -z: Nt.Number, h: R.Stored(at, env, z)) -> R.Stored(at, env2, z):
  match at:
    case Some{a}:
      K.atom.grow(a, env, env2, Fl.Number.val(z), m, h)
    case None{}:
      h

def sorted.grow(so: Dr.Sort, at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), -v: Cd.Val, h: R.Sorted(so, at, x, i, env, v)) -> R.Sorted(so, at, x, i, env2, v):
  match so:
    case Dr.Sort.any{}:
      h
    case Dr.Sort.free{}:
      h
    case Dr.Sort.data{}:
      h
    case Dr.Sort.num{t}:
      (z, (a, (b, (c, d)))) = h
      (z, (a, (b, (stored.grow(at, env, env2, m, z, c), d))))

def up.less(up: Maybe<&2, Nat>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), h: R.Up(up, p)) -> R.Up(up, q):
  match up:
    case Some{i}:
      (v, e) = h
      (v, L.less.at(p, q, i, v, l, e))
    case None{}:
      h

def picked.grow(at: Maybe<&2, Fl.Atom>, nd: Dr.Node, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), h: R.Picked(at, nd, env)) -> R.Picked(at, nd, env2):
  match at nd:
    case None{} _:
      Unit{}
    case Some{a} Dr.Node.pick{_, _, _, Dr.Sym.imm{x}, Dr.Sym.imm{y}}:
      (+c, e) = h
      (c, K.atom.grow(a, env, env2, R.Val.pick(c, x, y), m, e))
    case Some{_} Dr.Node.any{}:
      Unit{}
    case Some{_} Dr.Node.tup{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.row{_}:
      Unit{}
    case Some{_} Dr.Node.ctor{_, _}:
      Unit{}
    case Some{_} Dr.Node.norm{_}:
      Unit{}
    case Some{_} Dr.Node.view{_, _}:
      Unit{}
    case Some{_} Dr.Node.two{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.fun{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.pap{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.exp{_, _}:
      Unit{}
    case Some{_} Dr.Node.part{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.rest{_, _}:
      Unit{}
    case Some{_} Dr.Node.tail{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.open{_}:
      Unit{}
    case Some{_} Dr.Node.prim{_, _, _}:
      Unit{}
    case Some{_} Dr.Node.pick{_, _, _, Dr.Sym.nam{_}, _}:
      Unit{}
    case Some{_} Dr.Node.pick{_, _, _, Dr.Sym.con{_, _}, _}:
      Unit{}
    case Some{_} Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.nam{_}}:
      Unit{}
    case Some{_} Dr.Node.pick{_, _, _, Dr.Sym.imm{_}, Dr.Sym.con{_, _}}:
      Unit{}

def ent.grow(e: Dr.Ent, +x: R.Cx, -i: Nat, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -v: Cd.Val, h: R.EntOk(e, x, i, env, p, v)) -> R.EntOk(e, x, i, env2, q, v):
  match e:
    case Dr.Ent{+at, +nd, so, up}:
      (c, (b, (k, (s, (u, w))))) = h
      (c, (built.grow(at, nd, R.Cx.env(x), env, env2, m, v, b), (known.grow(nd, R.Cx.env(x), env, env2, m, p, q, l, v, k),
        (sorted.grow(so, at, x, i, env, env2, m, v, s), (up.less(up, p, q, l, u), picked.grow(at, nd, env, env2, m, w))))))

def T.ent.grow(e, x, i, env, env2, l, r, p, g, v, h):
  (vs, q) = l
  ent.grow(e, x, i, env, env2, (%Equal.sym(Fl.Val, env2, Fl.Val.append(env, vs), q) : K.More(env, _); K.more.append(env, vs)), r, p, L.less.grown(r, p, g), v, h)

# Tables
# ------

def name.grow(w: Maybe<&2, Cd.Val>, e: Dr.Ent, +x: R.Cx, -i: Nat, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), h: R.NameOk(w, e, x, i, env, p)) -> R.NameOk(w, e, x, i, env2, q):
  match w:
    case Some{v}:
      ent.grow(e, x, i, env, env2, m, p, q, l, v, h)
    case None{}:
      h

# the entry of a name that stands for v
def name.use(-m: Maybe<&2, Cd.Val>, -e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, q: R.Is(m, v), h: R.NameOk(m, e, x, i, env, r)) -> R.EntOk(e, x, i, env, r, v):
  %q : R.NameOk(_, e, x, i, env, r)
  h

def name.mk(-m: Maybe<&2, Cd.Val>, -e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, q: R.Is(m, v), h: R.EntOk(e, x, i, env, r, v)) -> R.NameOk(m, e, x, i, env, r):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{v}, q) : R.NameOk(_, e, x, i, env, r)
  h

def ents.grow(es: List<&2, Dr.Ent>, +x: R.Cx, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +r: D.Rho(), h: R.EntsOk(es, x, env, r)) -> R.EntsOk(es, x, env2, r):
  match es:
    case Nil{}:
      h
    case Con{e, +rest}:
      (a, b) = h
      (name.grow(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, env2, m, r, r, L.less.refl(r), a), ents.grow(rest, x, env, env2, m, r, b))

def length.at(r: D.Rho(), i: Nat, -v: Cd.Val, h: R.Is(D.Rho.at(r, i), v)) -> R.True(Nat.is_lt(i, D.Rho.length(r))):
  match r i:
    case Nil{} _:
      K.no(R.True(Nat.is_lt(i, 0n)), v, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, s} 1n+j:
      length.at(s, j, v, h)

def Entry.of(es: List<&2, Dr.Ent>, k: Nat) -> Dr.Ent:
  Maybe.default(&2, Dr.Ent, List.get(&2, Dr.Ent, es, k), Dr.Ent.none())

# the entry of the name i, which is the last one or not
def ents.at.if(-e: Dr.Ent, +rest: List<&2, Dr.Ent>, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -i: Nat, -v: Cd.Val, q: R.Is(D.Rho.at(r, i), v), h: R.NameOk(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, r),
  s: Sigma<&2, &2, Bool, b => K.Spot(b, List.length(&2, Dr.Ent, rest), i)>,
  f: R.True(Nat.is_lt(i, List.length(&2, Dr.Ent, rest))) -> R.EntOk(Entry.of(rest, Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i)), x, i, env, r, v)) ->
  R.EntOk(Entry.of(Con{e, rest}, Nat.sub(List.length(&2, Dr.Ent, rest), i)), x, i, env, r, v):
  match s:
    case (True{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(List.length(&2, Dr.Ent, rest), i), 0n, b) : R.EntOk(Entry.of(Con{e, rest}, _), x, i, env, r, v)
      name.use(D.Rho.at(r, i), e, x, i, env, r, v, q, (%Equal.sym(Nat, i, List.length(&2, Dr.Ent, rest), a) : R.NameOk(D.Rho.at(r, _), e, x, _, env, r); h))
    case (False{}, (a, b)):
      %Equal.sym(Nat, Nat.sub(List.length(&2, Dr.Ent, rest), i), 1n+Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i), a) : R.EntOk(Entry.of(Con{e, rest}, _), x, i, env, r, v)
      f(b)

def ents.at(es: List<&2, Dr.Ent>, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), +i: Nat, -v: Cd.Val, h: R.EntsOk(es, x, env, r), +q: R.Is(D.Rho.at(r, i), v), l: R.True(Nat.is_lt(i, List.length(&2, Dr.Ent, es)))) ->
  R.EntOk(Entry.of(es, Nat.sub(List.length(&2, Dr.Ent, es), 1n+i)), x, i, env, r, v):
  match es:
    case Nil{}:
      K.lt.zero(R.EntOk(Entry.of(Nil{}, Nat.sub(0n, 1n+i)), x, i, env, r, v), i, l)
    case Con{e, +rest}:
      (a, b) = h
      ents.at.if(e, rest, x, env, r, i, v, q, a, K.spot(List.length(&2, Dr.Ent, rest), i, l), m => ents.at(rest, x, env, r, i, v, b, q, m))

# the table of the list es of m names is right
def Ok(-es: List<&2, Dr.Ent>, -m: Nat, -n: Nat, -x: R.Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  R.P4({m == List.length(&2, Dr.Ent, es) : Nat}, {m == D.Rho.length(r) : Nat}, {n == Fl.Val.length(env) : Nat}, R.EntsOk(es, x, env, r))

def at.list(es: List<&2, Dr.Ent>, +m: Nat, -n: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: Ok(es, m, n, x, env, r), +i: Nat, +v: Cd.Val, +e: R.Is(D.Rho.at(r, i), v)) -> R.EntOk(Entry.of(es, Nat.sub(m, 1n+i)), x, i, env, r, v):
  (+a, (b, (_, d))) = h
  %Equal.sym(Nat, m, List.length(&2, Dr.Ent, es), a) : R.EntOk(Entry.of(es, Nat.sub(_, 1n+i)), x, i, env, r, v)
  ents.at(es, x, env, r, i, v, d, e, (%a : R.True(Nat.is_lt(i, _)); (%Equal.sym(Nat, m, D.Rho.length(r), b) : R.True(Nat.is_lt(i, _)); length.at(r, i, v, e))))

def tab.at(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +e: R.Is(D.Rho.at(r, i), v)) -> R.EntOk(Dr.Tab.at(t, i), x, i, env, r, v):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (+a, (+b, (c, d))) = h
      +lt = {(%Equal.sym(Nat, m, D.Rho.length(r), b) : R.True(Nat.is_lt(i, _)); length.at(r, i, v, e)) : R.True(Nat.is_lt(i, m))}
      %Equal.sym(Dr.Ent, Dr.Tab.at(Dr.Tab{es, m, n}, i), Entry.of(D.Ix.list(es, m), Nat.sub(m, 1n+i)), Tv.tab.at(es, m, n, i, lt)) : R.EntOk(_, x, i, env, r, v)
      at.list(D.Ix.list(es, m), m, n, x, env, r, (a, (b, (c, d))), i, v, e)

def T.tab.at(t, x, env, r, h, i, v, e):
  tab.at(t, x, env, r, h, i, v, e)

# What the optimizer sees of a symbol
# -----------------------------------

# a name whose value is a constant is that constant; else it is the name
def look.of(e: Dr.Ent, +i: Nat, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, q: R.Is(D.Rho.at(r, i), v), h: R.EntOk(e, x, i, env, r, v)) -> T.Look.is(Dr.Look.of(i, e), Dr.Sym.nam{i}, x, env, r, v):
  match e:
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.any{}, _, _}:
      (_, (b, _)) = h
      b
    case Dr.Ent{None{}, nd, so, up}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.loc{j}}, nd, so, up}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.tup{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.row{_}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.ctor{_, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.norm{_}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.view{_, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.two{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.fun{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.pap{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.exp{_, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.part{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.rest{_, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.tail{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.open{_}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.prim{_, _, _}, _, _}:
      ({==}, (q, h))
    case Dr.Ent{Some{Fl.Atom.imm{_}}, Dr.Node.pick{_, _, _, _, _}, _, _}:
      ({==}, (q, h))

def con.look(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -v: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, n), v)) -> Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(m, y), R.Is(n, z))>>:
  match m n:
    case Some{+y} Some{+z}:
      (y, (z, (K.some.inj(Cd.Val, v, Cd.Val.con{y, z}, Equal.sym(Maybe<&2, Cd.Val>, Some{Cd.Val.con{y, z}}, Some{v}, h)), ({==}, {==}))))
    case Some{y} None{}:
      K.no(Sigma<&2, &2, Cd.Val, y2 => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y2, z} : Cd.Val}, R.Is(Some{y}, y2), R.Is(None{}, z))>>, v, h)
    case None{} n0:
      K.no(Sigma<&2, &2, Cd.Val, y => Sigma<&2, &2, Cd.Val, z => R.P3({v == Cd.Val.con{y, z} : Cd.Val}, R.Is(None{}, y), R.Is(n0, z))>>, v, h)

def look(s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val, +e: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v)) -> T.Look.is(Dr.Tab.look(t, s), s, x, env, r, v):
  match s:
    case Dr.Sym.nam{+i}:
      look.of(Dr.Tab.at(t, i), i, x, env, r, v, e, tab.at(t, x, env, r, h, i, v, e))
    case Dr.Sym.imm{_}:
      e
    case Dr.Sym.con{+a, +b}:
      con.look(D.Sym.den(R.Cx.defs(x), r, a), D.Sym.den(R.Cx.defs(x), r, b), v, e)

def T.look.ok(t, x, env, r, h, s, v, e):
  look(s, t, x, env, r, h, v, e)

# New tables
# ----------

def rho.snoc.length(r: D.Rho(), -y: Maybe<&2, Cd.Val>) -> {D.Rho.length(D.Rho.snoc(r, y)) == 1n+D.Rho.length(r) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{_, +s}:
      Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.snoc(s, y)), 1n+D.Rho.length(s), rho.snoc.length(s, y))

# the new name, and the ones before it
def rho.last(r: D.Rho(), -y: Maybe<&2, Cd.Val>) -> {D.Rho.at(D.Rho.snoc(r, y), D.Rho.length(r)) == y : Maybe<&2, Cd.Val>}:
  match r:
    case Nil{}:
      {==}
    case Con{_, s}:
      rho.last(s, y)

def rho.old(r: D.Rho(), -y: Maybe<&2, Cd.Val>, i: Nat, h: R.True(Nat.is_lt(i, D.Rho.length(r)))) -> {D.Rho.at(D.Rho.snoc(r, y), i) == D.Rho.at(r, i) : Maybe<&2, Cd.Val>}:
  match r i:
    case Nil{} 0n:
      K.ff({y == None{} : Maybe<&2, Cd.Val>}, h)
    case Nil{} 1n+j:
      K.ff({D.Rho.at(Nil{}, j) == None{} : Maybe<&2, Cd.Val>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, s} 1n+j:
      rho.old(s, y, j, h)

def rho.snoc.append(r: D.Rho(), +y: Maybe<&2, Cd.Val>) -> {D.Rho.snoc(r, y) == List.append(&2, Maybe<&2, Cd.Val>, r, [y]) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+a, +s}:
      Equal.cong(D.Rho(), D.Rho(), q => Con{a, q}, D.Rho.snoc(s, y), List.append(&2, Maybe<&2, Cd.Val>, s, [y]), rho.snoc.append(s, y))

def less.snoc(+r: D.Rho(), +y: Maybe<&2, Cd.Val>) -> L.Less(r, D.Rho.snoc(r, y)):
  %Equal.sym(D.Rho(), D.Rho.snoc(r, y), List.append(&2, Maybe<&2, Cd.Val>, r, [y]), rho.snoc.append(r, y)) : L.Less(r, _)
  L.less.append(r, [y])

def le.pred(a: Nat, b: Nat, h: R.True(Nat.is_le(1n+a, b))) -> R.True(Nat.is_le(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+a1 1n+b1:
      le.pred(a1, b1, h)

def lt.of_le(a: Nat, b: Nat, h: R.True(Nat.is_le(1n+a, b))) -> R.True(Nat.is_lt(a, b)):
  match a b:
    case 0n 0n:
      h
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+a1 1n+b1:
      lt.of_le(a1, b1, h)

def le.refl(a: Nat) -> R.True(Nat.is_le(a, a)):
  match a:
    case 0n:
      {==}
    case 1n+b:
      le.refl(b)

# one name more
def ents.more(es: List<&2, Dr.Ent>, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +y: Maybe<&2, Cd.Val>, +l: R.True(Nat.is_le(List.length(&2, Dr.Ent, es), D.Rho.length(r))), h: R.EntsOk(es, x, env, r)) -> R.EntsOk(es, x, env, D.Rho.snoc(r, y)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      (a, b) = h
      ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(D.Rho.snoc(r, y), List.length(&2, Dr.Ent, rest)), D.Rho.at(r, List.length(&2, Dr.Ent, rest)),
          rho.old(r, y, List.length(&2, Dr.Ent, rest), lt.of_le(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l))) : R.NameOk(_, e, x, List.length(&2, Dr.Ent, rest), env, D.Rho.snoc(r, y));
        name.grow(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, env, K.more.refl(env), r, D.Rho.snoc(r, y), less.snoc(r, y), a)),
        ents.more(rest, x, env, r, y, le.pred(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l), b))

def add.list(+es: List<&2, Dr.Ent>, +m: Nat, -n: Nat, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: Ok(es, m, n, x, env, r), +e: Dr.Ent, +v: Cd.Val, k: R.EntOk(e, x, D.Rho.length(r), env, D.Rho.snoc(r, Some{v}), v)) ->
  Ok(Con{e, es}, 1n+m, n, x, env, D.Rho.snoc(r, Some{v})):
  (+a, (+b, (c, d))) = h
  +q = {Equal.trans(Nat, List.length(&2, Dr.Ent, es), m, D.Rho.length(r), Equal.sym(Nat, m, List.length(&2, Dr.Ent, es), a), b) : {List.length(&2, Dr.Ent, es) == D.Rho.length(r) : Nat}}
  (Equal.cong(Nat, Nat, i => 1n+i, m, List.length(&2, Dr.Ent, es), a),
    (Equal.trans(Nat, 1n+m, 1n+D.Rho.length(r), D.Rho.length(D.Rho.snoc(r, Some{v})), Equal.cong(Nat, Nat, i => 1n+i, m, D.Rho.length(r), b),
        Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{v})), 1n+D.Rho.length(r), rho.snoc.length(r, Some{v}))),
      (c,
        ((%Equal.sym(Nat, List.length(&2, Dr.Ent, es), D.Rho.length(r), q) : R.NameOk(D.Rho.at(D.Rho.snoc(r, Some{v}), _), e, x, _, env, D.Rho.snoc(r, Some{v}));
          name.mk(D.Rho.at(D.Rho.snoc(r, Some{v}), D.Rho.length(r)), e, x, D.Rho.length(r), env, D.Rho.snoc(r, Some{v}), v, rho.last(r, Some{v}), k)),
          ents.more(es, x, env, r, Some{v}, (%Equal.sym(Nat, List.length(&2, Dr.Ent, es), D.Rho.length(r), q) : R.True(Nat.is_le(_, D.Rho.length(r))); le.refl(D.Rho.length(r))), d)))))

def tab.add(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +e: Dr.Ent, +v: Cd.Val, k: R.EntOk(e, x, D.Rho.length(r), env, D.Rho.snoc(r, Some{v}), v)) ->
  R.TabOk(Dr.Tab.add(t, e), x, env, D.Rho.snoc(r, Some{v})):
  match t:
    case Dr.Tab{+es, +m, +n}:
      %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, m, e), 1n+m), Con{e, D.Ix.list(es, m)}, Tv.list.push(es, m, e)) : Ok(_, 1n+m, n, x, env, D.Rho.snoc(r, Some{v}))
      add.list(D.Ix.list(es, m), m, n, x, env, r, h, e, v, k)

def T.tab.add(t, x, env, r, h, e, v, k):
  tab.add(t, x, env, r, h, e, v, k)

# another entry for a name
def set.length(es: List<&2, Dr.Ent>, k: Nat, +e: Dr.Ent) -> {List.length(&2, Dr.Ent, List.set(&2, Dr.Ent, es, k, e)) == List.length(&2, Dr.Ent, es) : Nat}:
  match es k:
    case Nil{} _:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+j):
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Dr.Ent, List.set(&2, Dr.Ent, rest, j, e)), List.length(&2, Dr.Ent, rest), set.length(rest, j, e))

def ents.set.if(+e0: Dr.Ent, +rest: List<&2, Dr.Ent>, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), +i: Nat, +e: Dr.Ent, -v: Cd.Val, q: R.Is(D.Rho.at(r, i), v), k: R.EntOk(e, x, i, env, r, v), h: R.EntsOk(Con{e0, rest}, x, env, r),
  s: Sigma<&2, &2, Bool, b => K.Spot(b, List.length(&2, Dr.Ent, rest), i)>,
  f: R.True(Nat.is_lt(i, List.length(&2, Dr.Ent, rest))) -> R.EntsOk(rest, x, env, r) -> R.EntsOk(List.set(&2, Dr.Ent, rest, Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i), e), x, env, r)) ->
  R.EntsOk(List.set(&2, Dr.Ent, Con{e0, rest}, Nat.sub(List.length(&2, Dr.Ent, rest), i), e), x, env, r):
  match h:
    case (o, d):
      match s:
        case (True{}, (a, b)):
          %Equal.sym(Nat, Nat.sub(List.length(&2, Dr.Ent, rest), i), 0n, b) : R.EntsOk(List.set(&2, Dr.Ent, Con{e0, rest}, _, e), x, env, r)
          ((%a : R.NameOk(D.Rho.at(r, _), e, x, _, env, r); name.mk(D.Rho.at(r, i), e, x, i, env, r, v, q, k)), d)
        case (False{}, (a, b)):
          %Equal.sym(Nat, Nat.sub(List.length(&2, Dr.Ent, rest), i), 1n+Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i), a) : R.EntsOk(List.set(&2, Dr.Ent, Con{e0, rest}, _, e), x, env, r)
          ((%Equal.sym(Nat, List.length(&2, Dr.Ent, List.set(&2, Dr.Ent, rest, Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i), e)), List.length(&2, Dr.Ent, rest), set.length(rest, Nat.sub(List.length(&2, Dr.Ent, rest), 1n+i), e))
              : R.NameOk(D.Rho.at(r, _), e0, x, _, env, r); o), f(b, d))

def ents.set(es: List<&2, Dr.Ent>, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), +i: Nat, +e: Dr.Ent, -v: Cd.Val, +q: R.Is(D.Rho.at(r, i), v), +k: R.EntOk(e, x, i, env, r, v), h: R.EntsOk(es, x, env, r),
  l: R.True(Nat.is_lt(i, List.length(&2, Dr.Ent, es)))) -> R.EntsOk(List.set(&2, Dr.Ent, es, Nat.sub(List.length(&2, Dr.Ent, es), 1n+i), e), x, env, r):
  match es:
    case Nil{}:
      h
    case Con{+e0, +rest}:
      ents.set.if(e0, rest, x, env, r, i, e, v, q, k, h, K.spot(List.length(&2, Dr.Ent, rest), i, l), m => d => ents.set(rest, x, env, r, i, e, v, q, k, d, m))

def set.list(+es: List<&2, Dr.Ent>, +m: Nat, -n: Nat, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: Ok(es, m, n, x, env, r), +i: Nat, +e: Dr.Ent, -v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), k: R.EntOk(e, x, i, env, r, v)) ->
  Ok(List.set(&2, Dr.Ent, es, Nat.sub(m, 1n+i), e), m, n, x, env, r):
  (+a, (+b, (c, d))) = h
  (Equal.trans(Nat, m, List.length(&2, Dr.Ent, es), List.length(&2, Dr.Ent, List.set(&2, Dr.Ent, es, Nat.sub(m, 1n+i), e)), a,
      Equal.sym(Nat, List.length(&2, Dr.Ent, List.set(&2, Dr.Ent, es, Nat.sub(m, 1n+i), e)), List.length(&2, Dr.Ent, es), set.length(es, Nat.sub(m, 1n+i), e))),
    (b, (c,
      (%Equal.sym(Nat, m, List.length(&2, Dr.Ent, es), a) : R.EntsOk(List.set(&2, Dr.Ent, es, Nat.sub(_, 1n+i), e), x, env, r);
        ents.set(es, x, env, r, i, e, v, g, k, d, (%a : R.True(Nat.is_lt(i, _)); (%Equal.sym(Nat, m, D.Rho.length(r), b) : R.True(Nat.is_lt(i, _)); length.at(r, i, v, g))))))))

def tab.set(t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +i: Nat, +e: Dr.Ent, -v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), k: R.EntOk(e, x, i, env, r, v)) -> R.TabOk(Dr.Tab.set(t, i, e), x, env, r):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (+a, (+b, (c, d))) = h
      +lt = {(%Equal.sym(Nat, m, D.Rho.length(r), b) : R.True(Nat.is_lt(i, _)); length.at(r, i, v, g)) : R.True(Nat.is_lt(i, m))}
      %Equal.sym(Dr.Tab, Dr.Tab.set(Dr.Tab{es, m, n}, i, e), Dr.Tab{Tn.Tree.nat.add(~Dr.Ent, es, i, e), m, n}, Tv.tab.set(es, m, n, i, e, lt)) : R.TabOk(_, x, env, r)
      %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Tn.Tree.nat.add(~Dr.Ent, es, i, e), m), List.set(&2, Dr.Ent, D.Ix.list(es, m), Nat.sub(m, 1n+i), e), Tv.list.set(es, m, i, e, lt)) : Ok(_, m, n, x, env, r)
      set.list(D.Ix.list(es, m), m, n, x, env, r, (a, (b, (c, d))), i, e, v, g, k)

def T.tab.set(t, x, env, r, h, i, e, v, g, k):
  tab.set(t, x, env, r, h, i, e, v, g, k)

# the code binds one value more
def T.tab.bind(t, x, env, r, h, u):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (a, (b, (c, d))) = h
      (a, (b, (Equal.trans(Nat, 1n+n, 1n+Fl.Val.length(env), Fl.Val.length(Fl.Val.snoc(env, u)), Equal.cong(Nat, Nat, i => 1n+i, n, Fl.Val.length(env), c),
          Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(env, u)), 1n+Fl.Val.length(env), K.snoc.length(env, u))),
        ents.grow(D.Ix.list(es, m), x, env, Fl.Val.snoc(env, u), K.snoc.more(env, u), r, d))))

# States
# ------

def words.same(m: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Step, -s: Cd.Step, f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y), h: L.StepIs(D.Step.map(m, F), s)) -> {R.Maybe.words(m) == R.Maybe.words(m2) : Nat}:
  match m:
    case Some{+y}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : {R.Maybe.words(Some{y}) == R.Maybe.words(_) : Nat}
      {==}
    case None{}:
      L.no.step({0n == R.Maybe.words(m2) : Nat}, s, h)

def words.same2(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -m2: Maybe<&2, Cd.Val>, -n2: Maybe<&2, Cd.Val>, -F: Cd.Val -> Cd.Val -> Cd.Step, -s: Cd.Step, f: @y: Cd.Val -> R.Is(m, y) -> R.Is(m2, y),
  g: @y: Cd.Val -> R.Is(n, y) -> R.Is(n2, y), h: L.StepIs(D.Step.map2(m, n, F), s)) -> {Nat.add(R.Maybe.words(m), R.Maybe.words(n)) == Nat.add(R.Maybe.words(m2), R.Maybe.words(n2)) : Nat}:
  match m n:
    case Some{+y} Some{+z}:
      %Equal.sym(Maybe<&2, Cd.Val>, m2, Some{y}, f(y, {==})) : {Nat.add(R.Maybe.words(Some{y}), R.Maybe.words(Some{z})) == Nat.add(R.Maybe.words(_), R.Maybe.words(n2)) : Nat}
      %Equal.sym(Maybe<&2, Cd.Val>, n2, Some{z}, g(z, {==})) : {Nat.add(R.Maybe.words(Some{y}), R.Maybe.words(Some{z})) == Nat.add(R.Maybe.words(Some{y}), R.Maybe.words(_)) : Nat}
      {==}
    case Some{y} None{}:
      L.no.step({Nat.add(R.Maybe.words(Some{y}), 0n) == Nat.add(R.Maybe.words(m2), R.Maybe.words(n2)) : Nat}, s, h)
    case None{} n0:
      L.no.step({Nat.add(0n, R.Maybe.words(n0)) == Nat.add(R.Maybe.words(m2), R.Maybe.words(n2)) : Nat}, s, h)

# the words that r hands on
def run.same(r: Dr.Run, +kd: List<&2, Cd.Def>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -kf: List<&2, Cd.Frame>, -s: Cd.Step, h: L.StepIs(D.Run.pos(r, kd, p, kf), s)) -> {R.Run.words(r, kd, p) == R.Run.words(r, kd, q) : Nat}:
  match r:
    case Dr.Run.code{_, _}:
      {==}
    case Dr.Run.val{+x}:
      words.same(D.Sym.den(kd, p, x), D.Sym.den(kd, q, x), v => Cd.Step.ret(v, kf), s, y => i => L.sym(kd, p, q, l, x, y, i), h)
    case Dr.Run.app{d, +f, +x}:
      words.same2(D.Sym.den(kd, p, f), D.Sym.den(kd, p, x), D.Sym.den(kd, q, f), D.Sym.den(kd, q, x), g => y => Cd.Step.app(kd, d, g, y, kf), s, y => i => L.sym(kd, p, q, l, f, y, i), y => i => L.sym(kd, p, q, l, x, y, i), h)
    case Dr.Run.args{k, +a}:
      words.same(D.Sym.den(kd, p, a), D.Sym.den(kd, q, a), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf), s, y => i => L.sym(kd, p, q, l, a, y, i), h)

def kept.less(ev: Maybe<&2, List<&2, Dr.Sym>>, +fs: List<&2, Dr.Fr>, +x: R.Cx, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -n: Nat, h: R.Kept(ev, fs, x, p, n)) -> R.Kept(ev, fs, x, q, n):
  match ev:
    case Some{e}:
      (xs, (gs, (a, (b, c)))) = h
      (xs, (gs, (L.syms(R.Cx.defs(x), p, q, l, e, xs, a), (L.frs(R.Cx.defs(x), p, q, l, fs, R.Cx.frames(x), gs, b), c))))
    case None{}:
      h

# what a state that hands on values holds
def Holds(-r: Dr.Run, -fs: List<&2, Dr.Fr>, -x: R.Cx, -p: D.Rho(), -n: Nat, -c: Nat) -> Data:
  Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
    R.P2({D.Frs.den(R.Cx.defs(x), p, fs, R.Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, R.Held(x, n, c, Nat.add(R.Run.words(r, R.Cx.defs(x), p), Sp.Frames.words(gs))))>

def holds.less(+r: Dr.Run, +fs: List<&2, Dr.Fr>, +x: R.Cx, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -n: Nat, -c: Nat, -s: Cd.Step, k: L.StepIs(D.Frames.then(D.Frs.den(R.Cx.defs(x), p, fs, R.Cx.frames(x)), gs => D.Run.pos(r, R.Cx.defs(x), p, gs)), s),
  h: Holds(r, fs, x, p, n, c)) -> Holds(r, fs, x, q, n, c):
  (gs, (a, b)) = h
  (gs, (L.frs(R.Cx.defs(x), p, q, l, fs, R.Cx.frames(x), gs, a),
    (%L.then.use(D.Frs.den(R.Cx.defs(x), p, fs, R.Cx.frames(x)), g => D.Run.pos(r, R.Cx.defs(x), p, g), s, {R.Run.words(r, R.Cx.defs(x), p) == R.Run.words(r, R.Cx.defs(x), q) : Nat}, k,
        g => e => i => run.same(r, R.Cx.defs(x), p, q, l, g, s, i)) : R.Held(x, n, c, Nat.add(_, Sp.Frames.words(gs))); b)))

def room.less(r: Dr.Run, +fs: List<&2, Dr.Fr>, ev: Maybe<&2, List<&2, Dr.Sym>>, +x: R.Cx, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), -n: Nat, -s: Cd.Step,
  k: L.StepIs(D.Frames.then(D.Frs.den(R.Cx.defs(x), p, fs, R.Cx.frames(x)), gs => D.Run.pos(r, R.Cx.defs(x), p, gs)), s), h: R.Room(r, fs, ev, x, p, n)) -> R.Room(r, fs, ev, x, q, n):
  match r:
    case Dr.Run.code{_, _}:
      kept.less(ev, fs, x, p, q, l, n, h)
    case Dr.Run.val{y}:
      holds.less(Dr.Run.val{y}, fs, x, p, q, l, n, 4n, s, k, h)
    case Dr.Run.app{d, f, y}:
      holds.less(Dr.Run.app{d, f, y}, fs, x, p, q, l, n, 0n, s, k, h)
    case Dr.Run.args{d, a}:
      holds.less(Dr.Run.args{d, a}, fs, x, p, q, l, n, 2n, s, k, h)

def tasks.less(tk: List<&2, Nat>, +p: D.Rho(), +q: D.Rho(), +l: L.Less(p, q), h: R.Tasks(tk, p)) -> R.Tasks(tk, q):
  match tk:
    case Nil{}:
      h
    case Con{i, rest}:
      ((v, e), b) = h
      ((v, L.less.at(p, q, i, v, l, e)), tasks.less(rest, p, q, l, b))

def st.names(s: Dr.St, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +t: Dr.Tab, -env2: Fl.Val, +p: D.Rho(), +l: L.Less(r, p), k: R.TabOk(t, x, env2, p)) -> R.StOk(Dr.St.names(s, t), x, env2, p, n):
  match s:
    case Dr.St{+u, +fs, +t0, Dr.Mode{tk, +sh, +no, +sl, +pl, +go, +ev}}:
      (_, (+at, (w, (m, (ts, e))))) = h
      (k, (L.pos(u, fs, t0, t, Dr.Mode{tk, sh, no, sl, pl, go, ev}, Dr.Mode{tk, sh, no, sl, pl, go, ev}, R.Cx.defs(x), r, p, l, R.Cx.frames(x), R.Cx.at(x, n), at),
        (w, (room.less(u, fs, ev, x, r, p, l, n, R.Cx.at(x, n), at, m), (tasks.less(tk, r, p, l, ts), e)))))

def T.st.names(s, x, env, r, n, h, t, env2, p, g, k):
  st.names(s, x, env, r, n, h, t, env2, p, L.less.grown(r, p, g), k)

def T.st.task(s, x, env, r, n, h, i, k):
  match s:
    case Dr.St{u, fs, t, Dr.Mode{tk, sh, no, sl, pl, go, ev}}:
      (a, (b, (c, (d, (e, f))))) = h
      (a, (b, (c, (d, ((k, e), f)))))

# Atoms
# -----

def clean.term(v: Cd.Val, h: R.True(Ks.Val.is_clean(v))) -> R.True(Ks.Val.is_term(v)):
  match v:
    case Cd.Val.nil{}:
      h
    case Cd.Val.con{_, _}:
      h
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}

# the value y is at the atom a, and it is no list
def At(-a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -y: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, u => R.P3({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y), R.True(Ks.Val.is_term(y)))>

# the same for the atom of one symbol
def One(g: Dr.Got, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -y: Cd.Val) -> Data:
  match g:
    case Dr.Got.ok{Con{a, Nil{}}}:
      At(a, x, env, y)
    case Dr.Got.ok{_}:
      Empty
    case Dr.Got.miss{i}:
      R.Named(r, i)
    case Dr.Got.no{}:
      Unit

def vals.at(m: Maybe<&2, Fl.Val>, -E: D.Env, -y: Cd.Val, h: R.Is(D.Vals.den(m, E), y)) -> Sigma<&2, &2, Fl.Val, u => R.P2({m == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y))>:
  match m:
    case Some{u}:
      (u, ({==}, h))
    case None{}:
      K.no(Sigma<&2, &2, Fl.Val, u => R.P2({None{} == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(E, u), y))>, y, h)

def at.mk(-a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -y: Cd.Val, c: R.True(Ks.Val.is_term(y)), h: Sigma<&2, &2, Fl.Val, u => R.P2({Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), u), y))>) -> At(a, x, env, y):
  (u, (e, d)) = h
  (u, (e, (d, c)))

def imm.den(clo: Bool, +E: D.Env, +u: Fl.Val, +y: Cd.Val, h: R.Imm.is(clo, E, u, y)) -> R.Is(D.Val.den(E, u), y):
  match clo:
    case True{}:
      h
    case False{}:
      V.val.imm(E, u, y, h)

def imm.one(+v: Fl.Val, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: R.Is(D.Imm.den(R.Cx.defs(x), v), y), t: R.True(Fl.Val.is_term(v))) -> At(Fl.Atom.imm{v}, x, env, y):
  +d = {V.val.imm(R.Cx.env(x), v, y, h) : R.Is(D.Val.den(R.Cx.env(x), v), y)}
  (v, ({==}, (d, (%V.val.term(R.Cx.env(x), v, y, d) : R.True(_); t))))

def look.one(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, +env: Fl.Val, -r: D.Rho(), +y: Cd.Val, h: T.Look.is(l, s, x, env, r, y)) -> One(Dr.Look.atom(l), x, env, r, y):
  match l:
    case Dr.Look.imm{Fl.Val.lab{+k}}:
      imm.one(Fl.Val.lab{k}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.rfl{}}:
      imm.one(Fl.Val.rfl{}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.opq{}}:
      imm.one(Fl.Val.opq{}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.tup{+q, +a, +b}}:
      imm.one(Fl.Val.tup{q, a, b}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.ctor{+k, +vs}}:
      imm.one(Fl.Val.ctor{k, vs}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.nat{+n}}:
      imm.one(Fl.Val.nat{n}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.u32{+z}}:
      imm.one(Fl.Val.u32{z}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.word{+n, +w}}:
      imm.one(Fl.Val.word{n, w}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.fun{+f, +vs}}:
      imm.one(Fl.Val.fun{f, vs}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.exp{+f, +vs}}:
      imm.one(Fl.Val.exp{f, vs}, x, env, r, y, h, {==})
    case Dr.Look.imm{Fl.Val.nil{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.odd{+k}}:
      K.no(At(Fl.Atom.imm{Fl.Val.odd{k}}, x, env, y), y, h)
    case Dr.Look.imm{Fl.Val.con{+a, +b}}:
      K.no(At(Fl.Atom.imm{Fl.Val.con{a, b}}, x, env, y), y, h)
    case Dr.Look.nam{i, Dr.Ent{Some{Fl.Atom.loc{+j}}, _, _, _}}:
      (_, (_, (c, (b, _)))) = h
      at.mk(Fl.Atom.loc{j}, x, env, y, clean.term(y, c), vals.at(Fl.Val.at(env, j), R.Cx.env(x), y, b))
    case Dr.Look.nam{i, Dr.Ent{Some{Fl.Atom.imm{+u}}, nd, _, _}}:
      (_, (_, (c, (b, _)))) = h
      (u, ({==}, (imm.den(R.Node.is_closure(nd), R.Cx.env(x), u, y, b), clean.term(y, c))))
    case Dr.Look.nam{i, Dr.Ent{None{}, _, _, _}}:
      (_, (q, _)) = h
      (y, q)
    case Dr.Look.con{_, _}:
      Unit{}

# the values at some atoms, and one more before them
def vals.con(-a: Fl.Atom, -bs: List<&2, Fl.Atom>, -x: R.Cx, -env: Fl.Val, -y: Cd.Val, -ys: Cd.Val, h: At(a, x, env, y), g: Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(R.Cx.env(x), env, bs, vs, ys)>) ->
  Sigma<&2, &2, Fl.Val, vs => R.Atoms.are(R.Cx.env(x), env, Con{a, bs}, vs, Cd.Val.con{y, ys})>:
  (+u, (e, (d, _))) = h
  (+us, (e2, d2)) = g
  (Fl.Val.con{u, us},
    ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{u}, e) : {Fl.Atom.vals.con(_, Fl.Atom.vals(env, bs)) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>};
        (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, bs), Some{us}, e2) : {Fl.Atom.vals.con(Some{u}, _) == Some{Fl.Val.con{u, us}} : Maybe<&2, Fl.Val>}; {==})),
      (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), u), Some{y}, d) : R.Is(Cd.Atom.vals.con(_, D.Val.den(R.Cx.env(x), us)), Cd.Val.con{y, ys});
        (%Equal.sym(Maybe<&2, Cd.Val>, D.Val.den(R.Cx.env(x), us), Some{ys}, d2) : R.Is(Cd.Atom.vals.con(Some{y}, _), Cd.Val.con{y, ys}); {==}))))

def at.term(-a: Fl.Atom, -x: R.Cx, -env: Fl.Val, -y: Cd.Val, h: At(a, x, env, y)) -> R.True(Ks.Val.is_term(y)):
  (_, (_, (_, c))) = h
  c

def got.then(g: Dr.Got, n: Dr.Got, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), +y: Cd.Val, -ys: Cd.Val, +h: One(g, x, env, r, y), k: T.Got.is(n, x, env, r, ys)) -> T.Got.is(Dr.Got.then(g, u => n), x, env, r, Cd.Val.con{y, ys}):
  match g n:
    case Dr.Got.ok{Con{+a, Nil{}}} Dr.Got.ok{+bs}:
      (v, t) = k
      (vals.con(a, bs, x, env, y, ys, h, v), K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(ys), at.term(a, x, env, y, h), t))
    case Dr.Got.ok{Con{_, Nil{}}} Dr.Got.miss{_}:
      k
    case Dr.Got.ok{Con{_, Nil{}}} Dr.Got.no{}:
      k
    case Dr.Got.ok{Nil{}} n0:
      Empty.absurd(T.Got.is(Dr.Got.append(Nil{}, n0), x, env, r, Cd.Val.con{y, ys}), h)
    case Dr.Got.ok{Con{a, Con{b, c}}} n0:
      Empty.absurd(T.Got.is(Dr.Got.append(Con{a, Con{b, c}}, n0), x, env, r, Cd.Val.con{y, ys}), h)
    case Dr.Got.miss{_} _:
      h
    case Dr.Got.no{} _:
      Unit{}

# a list of values, taken apart
def cons.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -v: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, n), v), f: @+y: Cd.Val -> @+z: Cd.Val -> R.Is(m, y) -> R.Is(n, z) -> G(Cd.Val.con{y, z})) -> G(v):
  match m n:
    case Some{+y} Some{+z}:
      %K.some.inj(Cd.Val, Cd.Val.con{y, z}, v, h) : G(_)
      f(y, z, {==}, {==})
    case Some{_} None{}:
      K.no(G(v), v, h)
    case None{} _:
      K.no(G(v), v, h)

def atoms(ss: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +xs: Cd.Val, e: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), xs)) -> T.Got.is(Dr.Tab.atoms(t, ss), x, env, r, xs):
  match ss:
    case Nil{}:
      (%K.some.inj(Cd.Val, Cd.Val.nil{}, xs, e) : T.Got.is(Dr.Got.ok{Nil{}}, x, env, r, _); ((Fl.Val.nil{}, ({==}, {==})), {==}))
    case Con{+s, +rest}:
      cons.use(D.Sym.den(R.Cx.defs(x), r, s), D.Syms.den(R.Cx.defs(x), r, rest), v => T.Got.is(Dr.Tab.atoms(t, Con{s, rest}), x, env, r, v), xs, e,
        y => ys => a => b => got.then(Dr.Look.atom(Dr.Tab.look(t, s)), Dr.Tab.atoms(t, rest), x, env, r, y, ys, look.one(Dr.Tab.look(t, s), s, x, env, r, y, look(s, t, x, env, r, h, y, a)), atoms(rest, t, x, env, r, h, ys, b)))

def T.atoms.ok(t, x, env, r, h, ss, xs, e):
  atoms(ss, t, x, env, r, h, xs, e)
