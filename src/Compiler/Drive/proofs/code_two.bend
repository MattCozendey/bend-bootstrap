# Drive, codes: names for the components of a pair
# ================================================
#
# The program takes the pair of the name i apart: the code binds its components, which get
# the next two names (Dr.Tab.two).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./tab_kit.bend as Tk
import ./tab_less.bend as L
import ./name_pair.bend as Np
import ./test_ent.bend as En
import ./test_fields.bend as Fd
import ./test_hit.bend as Hi
import ./code_kit.bend as Ki
import ./code_name.bend as Na
import ./code_act.bend as Ac

# One name more for one value more
# --------------------------------

def last.at(+env: Fl.Val, +u: Fl.Val) -> {Fl.Val.at(Fl.Val.snoc(env, u), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  %Tk.snoc.append(env, u) : {Fl.Val.at(_, Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}
  Hi.vals.at(env, u, Fl.Val.nil{})

def last.den(+env: Fl.Val, +u: Fl.Val, +n: Nat, -E: D.Env, -v: Cd.Val, e: {n == Fl.Val.length(env) : Nat}, d: V.Is(E, u, v)) -> R.Is(D.Vals.den(Fl.Val.at(Fl.Val.snoc(env, u), n), E), v):
  Hi.vals.den(Fl.Val.at(Fl.Val.snoc(env, u), n), u, E, v,
    (%Equal.sym(Nat, n, Fl.Val.length(env), e) : {Fl.Val.at(Fl.Val.snoc(env, u), _) == Some{u} : Maybe<&2, Fl.Val>}; last.at(env, u)), d)

# the code binds the value u, which stands for v and is of the sort so
def new.ok(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +so: Dr.Sort, +u: Fl.Val, +v: Cd.Val, d: V.Is(R.Cx.env(x), u, v), c: R.True(Ks.Val.is_clean(v)),
  s: R.Sorted(so, Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, x, D.Rho.length(r), Fl.Val.snoc(env, u), v)) -> R.TabOk(Dr.Tab.new(t, Dr.Node.any{}, so, None{}), x, Fl.Val.snoc(env, u), D.Rho.snoc(r, Some{v})):
  match t:
    case Dr.Tab{+es, +m, +n}:
      T.tab.add(Dr.Tab.bind(Dr.Tab{es, m, n}), x, Fl.Val.snoc(env, u), r, T.tab.bind(Dr.Tab{es, m, n}, x, env, r, tb, u), Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, so, None{}}, v,
        (c, (last.den(env, u, n, R.Cx.env(x), v, Na.vals.of(Dr.Tab{es, m, n}, x, env, r, tb), d), (Unit{}, (s, (Unit{}, Unit{}))))))

def new.names(t: Dr.Tab, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>) -> {Dr.Tab.names(Dr.Tab.new(t, nd, so, up)) == 1n+Dr.Tab.names(t) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      {==}

# the name of the next value
def new.den(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +v: Cd.Val) -> R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), Dr.Tab.names(t)), v):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Na.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(D.Rho.snoc(r, Some{v}), _), v)
  Na.rho.last(r, Some{v})

# Two of them
# -----------

# the names stand for y and z too
def more(r: D.Rho(), y: Cd.Val, z: Cd.Val) -> D.Rho():
  D.Rho.snoc(D.Rho.snoc(r, Some{y}), Some{z})

def more.grown(+r: D.Rho(), +y: Cd.Val, +z: Cd.Val) -> R.Grown(r, more(r, y, z)):
  Np.grown.trans(r, D.Rho.snoc(r, Some{y}), more(r, y, z), Na.grown.snoc(r, Some{y}), Na.grown.snoc(D.Rho.snoc(r, Some{y}), Some{z}))

def binds(env: Fl.Val, u: Fl.Val, w: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Fl.Val.snoc(env, u), w)

def binds.more(+env: Fl.Val, +u: Fl.Val, +w: Fl.Val) -> Tk.More(env, binds(env, u, w)):
  %Tk.snoc.append(Fl.Val.snoc(env, u), w) : Tk.More(env, _)
  %Hi.vals.snoc(env, u, Fl.Val.con{w, Fl.Val.nil{}}) : Tk.More(env, _)
  Tk.more.append(env, Fl.Val.con{u, Fl.Val.con{w, Fl.Val.nil{}}})

# the first component is Data when the pair is, if it is live (d says so)
def when.sorted(d: Bool, +so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -q: Bk.Quan, -y: Cd.Val, -z: Cd.Val, h: Fd.Datas(so, Cd.Val.tup{q, y, z}), l: {Bool.and(d, Cd.Quan.is_dead(q)) == False{} : Bool},
  g: @k: {Cd.Quan.is_dead(q) == False{} : Bool} -> @h: R.True(Cd.Val.is_data(Cd.Val.tup{q, y, z})) -> R.True(Cd.Val.is_data(y))) -> R.Sorted(Dr.Sort.when(d, Dr.Sort.part(so)), at, x, i, env, y):
  match d:
    case True{}:
      Fd.part.sorted(so, at, x, i, env, y, Fd.datas.map(so, Cd.Val.tup{q, y, z}, y, h, k => g(l, k)))
    case False{}:
      Unit{}

# the table once the code has bound the components, as u and w
def two.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +i: Nat, +e: Dr.Ent, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +k: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z}), +en: R.EntOk(e, x, i, env, r, Cd.Val.tup{q, y, z}),
  +c: {R.Node.is_closure(Dr.Ent.node(e)) == False{} : Bool}, +l: Dr.Sym, +d: Bool, +live: {Bool.and(d, Cd.Quan.is_dead(q)) == False{} : Bool}, +u: Fl.Val, +w: Fl.Val, +d1: V.Is(R.Cx.env(x), u, y), +d2: V.Is(R.Cx.env(x), w, z),
  +lb: R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), l), Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))})) -> R.TabOk(Dr.Tab.two(t, i, e, l, d), x, binds(env, u, w), more(r, y, z)):
  +so = Dr.Ent.sort(e)
  +t1 = Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.when(d, Dr.Sort.part(so)), None{})
  +cl = En.ent.clean(e, x, i, env, r, Cd.Val.tup{q, y, z}, en)
  +dt = Hi.sort.datas(so, Ac.Ent.at(e), x, i, env, Cd.Val.tup{q, y, z}, En.ent.sorted(e, x, i, env, r, Cd.Val.tup{q, y, z}, en))
  +b1 = new.ok(t, x, env, r, tb, Dr.Sort.when(d, Dr.Sort.part(so)), u, y, d1, K.and.l(Ks.Val.is_clean(y), Ks.Val.is_clean(z), cl),
    when.sorted(d, so, Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, x, D.Rho.length(r), Fl.Val.snoc(env, u), q, y, z, dt, live, k => h => Fd.live.data(Cd.Quan.is_dead(q), Cd.Val.is_data(y), Cd.Val.is_data(z), k, h)))
  +r2 = more(r, y, z)
  +g = more.grown(r, y, z)
  T.tab.set(Dr.Tab.new(t1, Dr.Node.any{}, Dr.Sort.part(so), None{}), x, binds(env, u, w), r2,
    new.ok(t1, x, Fl.Val.snoc(env, u), D.Rho.snoc(r, Some{y}), b1, Dr.Sort.part(so), w, z, d2, K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z), cl),
      Fd.part.sorted(so, Some{Fl.Atom.loc{Dr.Tab.vals(t1)}}, x, D.Rho.length(D.Rho.snoc(r, Some{y})), binds(env, u, w), z,
        Fd.datas.map(so, Cd.Val.tup{q, y, z}, z, dt, h => K.and.r(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(y)), Cd.Val.is_data(z), h)))),
    i, Dr.Ent.with(e, Dr.Node.two{l, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}}), Cd.Val.tup{q, y, z}, T.sym.grow(R.Cx.defs(x), r, r2, g, Dr.Sym.nam{i}, Cd.Val.tup{q, y, z}, k),
    En.with.ok(e, Dr.Node.two{l, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}}, x, i, env, binds(env, u, w), binds.more(env, u, w), r, r2, L.less.grown(r, r2, g), Cd.Val.tup{q, y, z}, en, c, {==},
      (q, (y, (z, ({==}, (lb, (T.sym.grow(R.Cx.defs(x), D.Rho.snoc(r, Some{y}), r2, Na.grown.snoc(D.Rho.snoc(r, Some{y}), Some{z}), Dr.Sym.nam{Dr.Tab.names(t)}, y, new.den(t, x, env, r, tb, y)),
        (%new.names(t, Dr.Node.any{}, Dr.Sort.when(d, Dr.Sort.part(so)), None{}) : R.Is(D.Rho.at(r2, _), z); new.den(t1, x, Fl.Val.snoc(env, u), D.Rho.snoc(r, Some{y}), b1, z))))))))))

# the two names stand for the components
def first.den(+t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, +z: Cd.Val) -> R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), Dr.Sym.nam{Dr.Tab.names(t)}), y):
  T.sym.grow(R.Cx.defs(x), D.Rho.snoc(r, Some{y}), more(r, y, z), Na.grown.snoc(D.Rho.snoc(r, Some{y}), Some{z}), Dr.Sym.nam{Dr.Tab.names(t)}, y, new.den(t, x, env, r, h, y))

def length.snoc(r: D.Rho(), -w: Maybe<&2, Cd.Val>) -> {D.Rho.length(D.Rho.snoc(r, w)) == 1n+D.Rho.length(r) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.snoc(rest, w)), 1n+D.Rho.length(rest), length.snoc(rest, w))

def second.den(+t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, +z: Cd.Val) -> R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), Dr.Sym.nam{1n+Dr.Tab.names(t)}), z):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Na.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(more(r, y, z), 1n+_), z)
  %length.snoc(r, Some{y}) : R.Is(D.Rho.at(more(r, y, z), _), z)
  Na.rho.last(D.Rho.snoc(r, Some{y}), Some{z})
