# Drive, codes: names for the components of a pair
# ================================================
#
# The program takes the pair of the name i apart: the code binds its components, which get
# the next two names (Dr.Tab.two).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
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
import ./code_name.bend as Na
import ./code_act.bend as Ac
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./name_rest.bend as Sname_r
import ./tab_names.bend as Stab_na
import ./name_build.bend as Sname_b
import ../../Select/proofs/terms.bend as Te
import ./terms.bend as Te2

# One name more for one value more
# --------------------------------

def last.at(+env: Fl.Val, +u: Fl.Val) -> {Fl.Val.at(Fl.Val.snoc(env, u), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  %Tk.snoc.append(env, u) : {Fl.Val.at(_, Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}
  Hi.vals.at(env, u, Fl.Val.nil{})

def last.den(+env: Fl.Val, +u: Fl.Val, +n: Nat, -E: D.Env, -v: Cd.Val, e: {n == Fl.Val.length(env) : Nat}, d: V.Is(E, u, v)) -> R.Is(D.Vals.den(Fl.Val.at(Fl.Val.snoc(env, u), n), E), v):
  Hi.vals.den(Fl.Val.at(Fl.Val.snoc(env, u), n), u, E, v,
    (%Equal.sym(Nat, n, Fl.Val.length(env), e) : {Fl.Val.at(Fl.Val.snoc(env, u), _) == Some{u} : Maybe<&2, Fl.Val>}; last.at(env, u)), d)

# the code binds the value u, which stands for v and is of the sort so
def new.ok(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +so: Dr.Sort, +u: Fl.Val, +v: Cd.Val, d: V.Is(R.Cx.env(x), u, v), c: K1.Yes(Ks.Val.is_clean(v)),
  s: R.Sorted(so, Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, x, D.Rho.length(r), Fl.Val.snoc(env, u), v)) -> R.TabOk(Dr.Tab.new(t, Dr.Node.any{}, so, None{}), x, Fl.Val.snoc(env, u), D.Rho.snoc(r, Some{v})):
  match t:
    case Dr.Tab{+es, +m, +n}:
      T.tab.add(Dr.Tab.bind(t), x, Fl.Val.snoc(env, u), r, T.tab.bind(t, x, env, r, tb, u), Te2.Ent.loc(n, so), v,
        (c, (last.den(env, u, n, R.Cx.env(x), v, Na.vals.of(t, x, env, r, tb), d), (Unit{}, (s, (Unit{}, Unit{}))))))

def new.names(t: Dr.Tab, -nd: Dr.Node, -so: Dr.Sort, -up: Maybe<&2, Nat>) -> {Dr.Tab.names(Dr.Tab.new(t, nd, so, up)) == 1n+Dr.Tab.names(t) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      {==}

# the name of the next value

# Two of them
# -----------

# the names stand for y and z too
def more(r: D.Rho(), y: Cd.Val, z: Cd.Val) -> D.Rho():
  D.Rho.snoc(D.Rho.snoc(r, Some{y}), Some{z})

def more.grown(+r: D.Rho(), +y: Cd.Val, +z: Cd.Val) -> R.Grown(r, more(r, y, z)):
  Np.grown.trans(r, D.Rho.snoc(r, Some{y}), more(r, y, z), Na.grown.snoc(r, Some{y}), Na.grown.snoc(D.Rho.snoc(r, Some{y}), Some{z}))

def binds(env: Fl.Val, u: Fl.Val, w: Fl.Val) -> Fl.Val:
  Te.snoc.snoc(env, u, w)

# the table once the code has bound the components, as u and w
def two.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +tb: R.TabOk(t, x, env, r), +i: Nat, +e: Dr.Ent, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, +k: R.Is(D.Rho.at(r, i), Cd.Val.tup{q, y, z}), +en: R.EntOk(e, x, i, env, r, Cd.Val.tup{q, y, z}),
  +c: R.no.is_closure(e), +l: Dr.Sym, +d: Bool, +live: K1.No(Bool.and(d, Cd.Quan.is_dead(q))), +u: Fl.Val, +w: Fl.Val, +d1: V.Is(R.Cx.env(x), u, y), +d2: V.Is(R.Cx.env(x), w, z),
  +lb: R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), l), Te2.lab.quan(q))) -> R.TabOk(Dr.Tab.two(t, i, e, l, d), x, binds(env, u, w), more(r, y, z)):
  +t6: Dr.Node = Dr.Node.two{l, Dr.Sym.nam{Dr.Tab.names(t)}, Dr.Sym.nam{1n+Dr.Tab.names(t)}}
  +t5 = Fl.Val.snoc(env, u)
  +t3 = D.Rho.snoc(r, Some{y})
  +t2: Cd.Val = Cd.Val.tup{q, y, z}
  +so = Dr.Ent.sort(e)
  +t4 = Dr.Sort.part(so)
  +t1 = Dr.Tab.new(t, Dr.Node.any{}, Dr.Sort.when(d, t4), None{})
  +cl = En.ent.clean(e, x, i, env, r, t2, en)
  +dt = Hi.sort.datas(so, Ac.Ent.at(e), x, i, env, t2, En.ent.sorted(e, x, i, env, r, t2, en))
  +b1 = new.ok(t, x, env, r, tb, Dr.Sort.when(d, t4), u, y, d1, K1.and.l(Ks.Val.is_clean(y), Ks.Val.is_clean(z), cl),
    By.bool(d, d3 => @l2: K1.No(Bool.and(d3, Cd.Quan.is_dead(q))) -> R.Sorted(Dr.Sort.when(d3, t4), Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, x, D.Rho.length(r), t5, y), l2 => Fd.part.sorted(so, Some{Fl.Atom.loc{Dr.Tab.vals(t)}}, x, D.Rho.length(r), t5, y, Fd.datas.map(so, t2, y, dt, k2 => Fd.live.data(Cd.Quan.is_dead(q), Cd.Val.is_data(y), Cd.Val.is_data(z), l2, k2))), l2 => Unit{})(live))
  +r2 = more(r, y, z)
  +g = more.grown(r, y, z)
  T.tab.set(Dr.Tab.new(t1, Dr.Node.any{}, t4, None{}), x, binds(env, u, w), r2,
    new.ok(t1, x, t5, t3, b1, t4, w, z, d2, K1.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z), cl),
      Fd.part.sorted(so, Some{Fl.Atom.loc{Dr.Tab.vals(t1)}}, x, D.Rho.length(t3), binds(env, u, w), z,
        Fd.datas.map(so, t2, z, dt, h => K1.and.r(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(y)), Cd.Val.is_data(z), h)))),
    i, Dr.Ent.with(e, t6), t2, T.sym.grow(R.Cx.defs(x), r, r2, g, Dr.Sym.nam{i}, t2, k),
    En.with.ok(e, t6, x, i, env, binds(env, u, w), (%Tk.snoc.append(t5, w) : Tk.More(env, _); %Hi.vals.snoc(env, u, Fl.Val.con{w, Fl.Val.nil{}}) : Tk.More(env, _); Tk.more.append(env, Te.con.con(u, w))), r, r2, L.less.grown(r, r2, g), t2, en, c, {==},
      (q, (y, (z, ({==}, (lb, (T.sym.grow(R.Cx.defs(x), t3, r2, Na.grown.snoc(t3, Some{z}), Dr.Sym.nam{Dr.Tab.names(t)}, y, Sname_r.new.last(t, x, env, r, tb, y)),
        (%new.names(t, Dr.Node.any{}, Dr.Sort.when(d, t4), None{}) : R.Is(D.Rho.at(r2, _), z); Sname_r.new.last(t1, x, t5, t3, b1, z))))))))))

# the two names stand for the components
def first.den(+t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, +z: Cd.Val) -> R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), Dr.Sym.nam{Dr.Tab.names(t)}), y):
  T.sym.grow(R.Cx.defs(x), D.Rho.snoc(r, Some{y}), more(r, y, z), Na.grown.snoc(D.Rho.snoc(r, Some{y}), Some{z}), Dr.Sym.nam{Dr.Tab.names(t)}, y, Sname_r.new.last(t, x, env, r, h, y))

def second.den(+t: Dr.Tab, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +y: Cd.Val, +z: Cd.Val) -> R.Is(D.Sym.den(R.Cx.defs(x), more(r, y, z), Dr.Sym.nam{1n+Dr.Tab.names(t)}), z):
  %Equal.sym(Nat, Dr.Tab.names(t), D.Rho.length(r), Sname_b.names.of(t, x, env, r, h)) : R.Is(D.Rho.at(more(r, y, z), 1n+_), z)
  %Stab_na.rho.snoc.length(r, Some{y}) : R.Is(D.Rho.at(more(r, y, z), _), z)
  Stab_na.rho.last(D.Rho.snoc(r, Some{y}), Some{z})
