# Drive: a name that is a component of a pair
# ===========================================
#
# St.build takes the pair apart with one instruction. The code binds both components;
# the name gets the place of its one, and so does the name of the other one, if any.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_kit.bend as Tk
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./code_look.bend as Lo
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_num.bend as Nu

# The values that the code binds
# ------------------------------

def binds(env: Fl.Val, u: Fl.Val, w: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Fl.Val.snoc(env, u), w)

def at.den(-env: Fl.Val, -n: Nat, -u: Fl.Val, +E: D.Env, -v: Cd.Val, e: {Fl.Val.at(env, n) == Some{u} : Maybe<&2, Fl.Val>}, d: R.Is(D.Val.den(E, u), v)) -> R.Is(D.Vals.den(Fl.Val.at(env, n), E), v):
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Val.at(env, n), Some{u}, e) : R.Is(D.Vals.den(_, E), v)
  d

# The tables
# ----------

def half.bind(t: Dr.Tab, j: Maybe<&2, Nat>, -a: Fl.Atom) -> {Dr.Tab.half(Dr.Tab.bind(t), j, a) == Dr.Tab.bind(Dr.Tab.half(t, j, a)) : Dr.Tab}:
  match t j:
    case Dr.Tab{_, _, _} Some{_}:
      {==}
    case Dr.Tab{_, _, _} None{}:
      {==}

# the name j, if any, stands for v, which is the n-th value
def half.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), j: Maybe<&2, Nat>, +n: Nat, +v: Cd.Val, +o: R.Other(j, r, v), d: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), v)) -> R.TabOk(Dr.Tab.half(t, j, Fl.Atom.loc{n}), x, env, r):
  match j:
    case None{}:
      h
    case Some{+j0}:
      T.tab.set(t, x, env, r, h, j0, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(t, j0))), None{}}, v, o, {\{Dr.Ent: +at => _ => +so => _ => \{Tuple: c => \{Tuple: _ => \{Tuple: _ => \{Tuple: s => _ => (c, (d, (Unit{}, ({\{Dr.Sort.data: h2 => h2; \{Dr.Sort.num: _ => \{Tuple: +z => \{Tuple: e2 => _ => (%Equal.sym(Cd.Val, v, D.K.num(z), e2) : R.True(Cd.Val.is_data(_)); V.num.data(z)); \{}}; \{}}; \{Dr.Sort.any: h2 => Unit{}; \{Dr.Sort.free: h2 => Unit{}; \{}}}}} : @so2: Dr.Sort -> @h2: R.Sorted(so2, at, x, j0, env, v) -> R.Sorted(Dr.Sort.part(so2), Some{Fl.Atom.loc{n}}, x, j0, env, v)}(so, s), (Unit{}, Unit{}))))); \{}}; \{}}; \{}}; \{}}; \{}} : @e3: Dr.Ent -> @h3: R.EntOk(e3, x, j0, env, r, v) -> R.EntOk(Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(e3)), None{}}, x, j0, env, r, v)}(Dr.Tab.at(t, j0), T.tab.at(t, x, env, r, h, j0, v, o)))

# both components have their names
def halves.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +n: Nat, +y: Cd.Val, +z: Cd.Val, hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)),
  dy: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), y), dz: R.Is(D.Vals.den(Fl.Val.at(env, 1n+n), R.Cx.env(x)), z)) -> R.TabOk(Dr.Tab.halves(t, fst, i, j, n), x, env, r):
  match fst:
    case True{}:
      half.ok(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n}), x, env, r, half.ok(t, x, env, r, h, Some{i}, n, y, hi, dy), j, 1n+n, z, hj, dz)
    case False{}:
      half.ok(Dr.Tab.half(t, j, Fl.Atom.loc{n}), x, env, r, half.ok(t, x, env, r, h, j, n, y, hj, dy), Some{i}, 1n+n, z, hi, dz)

def halves.bind(+t: Dr.Tab, fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +n: Nat) -> {Dr.Tab.halves(Dr.Tab.bind(t), fst, i, j, n) == Dr.Tab.bind(Dr.Tab.halves(t, fst, i, j, n)) : Dr.Tab}:
  match fst:
    case True{}:
      Equal.trans(Dr.Tab, Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n})), j, Fl.Atom.loc{1n+n}), Dr.Tab.bind(Dr.Tab.halves(t, fst, i, j, n)),
        Equal.cong(Dr.Tab, Dr.Tab, a => Dr.Tab.half(a, j, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(t), Some{i}, Fl.Atom.loc{n}), Dr.Tab.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n})), half.bind(t, Some{i}, Fl.Atom.loc{n})),
        half.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n}))
    case False{}:
      Equal.trans(Dr.Tab, Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n})), Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.bind(Dr.Tab.halves(t, fst, i, j, n)),
        Equal.cong(Dr.Tab, Dr.Tab, a => Dr.Tab.half(a, Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(t), j, Fl.Atom.loc{n}), Dr.Tab.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n})), half.bind(t, j, Fl.Atom.loc{n})),
        half.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n}))

# The act
# -------

def quan.of(v: Cd.Val, d: Bk.Quan) -> Bk.Quan:
  match v:
    case Cd.Val.tup{q, _, _}:
      q
    case _:
      d

def fst.of(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, a, _}:
      a
    case _:
      d

def snd.of(v: Cd.Val, d: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{_, _, b}:
      b
    case _:
      d

# the state once the pair is apart
def Part.next(+s: Dr.St, fst: Bool, i: Nat, j: Maybe<&2, Nat>) -> Dr.St:
  Dr.St.done(s, Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))))))

# the name i is a component of the pair p, and so is the name j, if any
def part.ok(+p: Dr.Sym, +fst: Bool, +j: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), k: R.Known(Dr.Node.part{p, fst, j}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.part(Dr.Tab.atoms(Dr.St.tab(s), [p]), s, i, fst, j), x, env):
  match k:
    case (+q, (+y, (+z, (dp, (live, (e, hj)))))):
      {\{Dr.Got.ok: \{Con: +b => +rest => \{Tuple: c => _ => {\{Tuple: +b2 => \{Tuple: +bs => \{Tuple: +w => \{Tuple: e4 => \{Tuple: +ew => \{Tuple: +dw => _ => (%Equal.sym(Fl.Atom, b, b2, Equal.cong(List<&2, Fl.Atom>, Fl.Atom, as => Nu.head(as, b), Con{b, rest}, Con{b2, bs}, e4)) : R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, _}, Part.next(s, fst, i, j)}, x, env); ((%Lo.ran.split(False{}, b2, env, w, ew, Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(Cd.Val.tup{q, y, z}), True{}, V.val.term(R.Cx.env(x), w, Cd.Val.tup{q, y, z}, dw), {==})) : R.Ran.is(_, x, Part.next(s, fst, i, j)); {\{Some: \{Fl.Two: +q2 => +u => +w2 => \{Tuple: +y2 => \{Tuple: +z2 => \{Tuple: du => \{Tuple: dw2 => e0 => (+e3 = {e0 : {Cd.Val.tup{q, y, z} == Cd.Val.tup{q2, y2, z2} : Cd.Val}}; %Equal.trans(Bool, False{}, Cd.Quan.is_dead(q), Cd.Quan.is_dead(q2), Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, live), Equal.cong(Cd.Val, Bool, v2 => Cd.Quan.is_dead(quan.of(v2, q)), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e3)) : R.Ran.is(R.Ran.step(Fl.Step.if(Nt.Bool.is_eq(False{}, _), Fl.State{Fl.Code.stuck{}, binds(env, u, w2), Nil{}})), x, Part.next(s, fst, i, j)); (r, (n, O.done.ok(s, x, env, r, n, h, Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))))), binds(env, u, w2), r, N.grown.refl(r), (%halves.bind(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))) : R.TabOk(Dr.Tab.bind(_), x, binds(env, u, w2), r); %halves.bind(Dr.Tab.bind(Dr.St.tab(s)), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))) : R.TabOk(_, x, binds(env, u, w2), r); %Equal.sym(Nat, Dr.Tab.vals(Dr.St.tab(s)), Fl.Val.length(env), {\{Dr.Tab: _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: e2 => _ => e2; \{}}; \{}}; \{}}; \{}} : @t2: Dr.Tab -> @h2: R.TabOk(t2, x, env, r) -> {Dr.Tab.vals(t2) == Fl.Val.length(env) : Nat}}(Dr.St.tab(s), O.tab.of(s, x, env, r, n, h))) : R.TabOk(Dr.Tab.halves(Dr.Tab.bind(Dr.Tab.bind(Dr.St.tab(s))), fst, i, j, _), x, binds(env, u, w2), r); halves.ok(Dr.Tab.bind(Dr.Tab.bind(Dr.St.tab(s))), x, binds(env, u, w2), r, T.tab.bind(Dr.Tab.bind(Dr.St.tab(s)), x, Fl.Val.snoc(env, u), r, T.tab.bind(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), u), w2), fst, i, j, Fl.Val.length(env), y, z, (%e : R.Is(D.Rho.at(r, i), _); hi), hj, at.den(binds(env, u, w2), Fl.Val.length(env), u, R.Cx.env(x), y, Tk.at.grow(Fl.Val.snoc(env, u), binds(env, u, w2), Fl.Val.length(env), u, Tk.snoc.more(Fl.Val.snoc(env, u), w2), O.env.last(env, u)), (%Equal.sym(Cd.Val, y, y2, Equal.cong(Cd.Val, Cd.Val, v2 => fst.of(v2, y), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e3)) : R.Is(D.Val.den(R.Cx.env(x), u), _); du)), at.den(binds(env, u, w2), 1n+Fl.Val.length(env), w2, R.Cx.env(x), z, (%Tk.snoc.length(env, u) : {Fl.Val.at(binds(env, u, w2), _) == Some{w2} : Maybe<&2, Fl.Val>}; O.env.last(Fl.Val.snoc(env, u), w2)), (%Equal.sym(Cd.Val, z, z2, Equal.cong(Cd.Val, Cd.Val, v2 => snd.of(v2, z), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e3)) : R.Is(D.Val.den(R.Cx.env(x), w2), _); dw2)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{None: l2 => K.ft(R.Ran.is(R.Ran.step(Fl.Step.split(False{}, None{}, Fl.Code.stuck{}, env, Nil{})), x, Part.next(s, fst, i, j)), l2); \{}}} : @m2: Maybe<&2, Fl.Two> -> @l2: V.Two.is(m2, R.Cx.env(x), Cd.Val.tup{q, y, z}) -> R.Ran.is(R.Ran.step(Fl.Step.split(False{}, m2, Fl.Code.stuck{}, env, Nil{})), x, Part.next(s, fst, i, j))}(Fl.Val.two(w), V.val.two(R.Cx.env(x), w, Cd.Val.tup{q, y, z}, dw))), O.ever.none(x))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c2: O.Cons(Con{b, rest}, R.Cx.env(x), env, Cd.Val.tup{q, y, z}, Cd.Val.nil{}) -> R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, b}, Part.next(s, fst, i, j)}, x, env)}(O.atoms.con(Con{b, rest}, R.Cx.env(x), env, Cd.Val.tup{q, y, z}, Cd.Val.nil{}, c)); \{}}; \{Nil: a2 => Unit{}; \{}}}; \{Dr.Got.miss: +k2 => a2 => O.task.ok(s, x, env, r, n, h, k2, a2); \{Dr.Got.no: a2 => Unit{}; \{}}}} : @g2: Dr.Got -> @a2: T.Got.is(g2, x, env, r, D.K.one(Cd.Val.tup{q, y, z})) -> R.Act.is(Dr.St.build.part(g2, s, i, fst, j), x, env)}(Dr.Tab.atoms(Dr.St.tab(s), [p]), T.atoms.ok(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), [p], D.K.one(Cd.Val.tup{q, y, z}), K.con.mk(D.Sym.den(R.Cx.defs(x), r, p), Some{Cd.Val.nil{}}, Cd.Val.tup{q, y, z}, Cd.Val.nil{}, dp, {==})))
