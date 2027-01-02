# Drive: a name that is a component of a pair
# ===========================================
#
# St.build takes the pair apart with one instruction. The code binds both components;
# the name gets the place of its one, and so does the name of the other one, if any.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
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
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K1
import ./code_sym.bend as Scode_s
import ./code_act.bend as Scode_a
import ./run_kit.bend as Srun_ki
import ./tab_tpl.bend as Stab_tp
import ../../Select/proofs/terms.bend as Te

# The values that the code binds
# ------------------------------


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
      T.tab.set(t, x, env, r, h, j0, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(t, j0))), None{}}, v, o, {\{Dr.Ent: at => _ => so => _ => \{Tuple: c => \{Tuple: _ => \{Tuple: _ => \{Tuple: s => _ => (c, (d, (Unit{}, ({\{Dr.Sort.data: h2 => h2; \{Dr.Sort.num: _ => \{Tuple: +z => \{Tuple: e2 => _ => (%Equal.sym(Cd.Val, v, D.K.num(z), e2) : K1.Yes(Cd.Val.is_data(_)); V.num.data(z)); \{}}; \{}}; \{Dr.Sort.any: h2 => Unit{}; \{Dr.Sort.free: h2 => Unit{}; \{}}}}} : @so2: Dr.Sort -> @h2: R.Sorted(so2, at, x, j0, env, v) -> R.Sorted(Dr.Sort.part(so2), Some{Fl.Atom.loc{n}}, x, j0, env, v)}(so, s), (Unit{}, Unit{}))))); \{}}; \{}}; \{}}; \{}}; \{}} : @e3: Dr.Ent -> @h3: R.EntOk(e3, x, j0, env, r, v) -> R.EntOk(Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(e3)), None{}}, x, j0, env, r, v)}(Dr.Tab.at(t, j0), T.tab.at(t, x, env, r, h, j0, v, o)))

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
      -t1 = Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n})
      %half.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n}) : {t1 == _ : Dr.Tab}
      %half.bind(t, Some{i}, Fl.Atom.loc{n}) : {t1 == Dr.Tab.half(_, j, Fl.Atom.loc{1n+n}) : Dr.Tab}
      {==}
    case False{}:
      -t2 = Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n})
      %half.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n}) : {t2 == _ : Dr.Tab}
      %half.bind(t, j, Fl.Atom.loc{n}) : {t2 == Dr.Tab.half(_, Some{i}, Fl.Atom.loc{1n+n}) : Dr.Tab}
      {==}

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

# the name i is a component of the pair p, and so is the name j, if any
def part.ok(+p: Dr.Sym, +fst: Bool, +j: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), k: R.Known(Dr.Node.part{p, fst, j}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.part(Dr.Tab.atoms(Dr.St.tab(s), [p]), s, i, fst, j), x, env):
  match k:
    case (+q, (+y, (+z, (dp, (live, (e, hj)))))):
      +t7 = O.tab.of(s, x, env, r, n, h)
      +t5 = Dr.Tab.bind(Dr.St.tab(s))
      -t4 = Dr.St.done(s, Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))))))
      +t1: Cd.Val = Cd.Val.tup{q, y, z}
      {\{Dr.Got.ok: \{Con: +b => +rest => \{Tuple: c => _ => {\{Tuple: +b2 => \{Tuple: bs => \{Tuple: +w => \{Tuple: e4 => \{Tuple: ew => \{Tuple: +dw => _ => (%Equal.sym(Fl.Atom, b, b2, (%e4 : {Nu.head(Con{b, rest}, b) == Nu.head(_, b) : Fl.Atom}; {==})) : R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, _}, t4}, x, env); ((%Lo.ran.split(False{}, b2, env, w, ew, Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(t1), True{}, V.val.term(R.Cx.env(x), w, t1, dw), {==})) : R.Ran.is(_, x, t4); {\{Some: \{Fl.Two: +q2 => +u => +w2 => (+t6 = Fl.Val.snoc(env, u); (+t3 = Te.snoc.snoc(env, u, w2); \{Tuple: +y2 => \{Tuple: +z2 => \{Tuple: du => \{Tuple: dw2 => e0 => (+e3 = {e0 : {t1 == Cd.Val.tup{q2, y2, z2} : Cd.Val}}; %Equal.trans(Bool, False{}, Cd.Quan.is_dead(q), Cd.Quan.is_dead(q2), Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, live), (%e3 : {Cd.Quan.is_dead(quan.of(t1, q)) == Cd.Quan.is_dead(quan.of(_, q)) : Bool}; {==})) : R.Ran.is(R.Ran.step(Fl.Step.if(Sd.Bool.is_eq(False{}, _), Fl.State{Fl.Code.stuck{}, t3, Nil{}})), x, t4); (r, (n, O.done.ok(s, x, env, r, n, h, Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))))), t3, r, N.grown.refl(r), (%halves.bind(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))) : R.TabOk(Dr.Tab.bind(_), x, t3, r); %halves.bind(t5, fst, i, j, Dr.Tab.vals(Dr.St.tab(s))) : R.TabOk(_, x, t3, r); %Equal.sym(Nat, Dr.Tab.vals(Dr.St.tab(s)), Fl.Val.length(env), {\{Dr.Tab: _ => _ => _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: e2 => _ => e2; \{}}; \{}}; \{}}; \{}} : @t2: Dr.Tab -> @h2: R.TabOk(t2, x, env, r) -> {Dr.Tab.vals(t2) == Fl.Val.length(env) : Nat}}(Dr.St.tab(s), t7)) : R.TabOk(Dr.Tab.halves(Dr.Tab.bind(t5), fst, i, j, _), x, t3, r); halves.ok(Dr.Tab.bind(t5), x, t3, r, T.tab.bind(t5, x, t6, r, T.tab.bind(Dr.St.tab(s), x, env, r, t7, u), w2), fst, i, j, Fl.Val.length(env), y, z, (%e : R.Is(D.Rho.at(r, i), _); hi), hj, at.den(t3, Fl.Val.length(env), u, R.Cx.env(x), y, Tk.at.grow(t6, t3, Fl.Val.length(env), u, Tk.snoc.more(t6, w2), Stab_tp.at.last(env, u)), (%Equal.sym(Cd.Val, y, y2, (%e3 : {fst.of(t1, y) == fst.of(_, y) : Cd.Val}; {==})) : R.Is(D.Val.den(R.Cx.env(x), u), _); du)), at.den(t3, 1n+Fl.Val.length(env), w2, R.Cx.env(x), z, (%Tk.snoc.length(env, u) : {Fl.Val.at(t3, _) == Some{w2} : Maybe<&2, Fl.Val>}; Stab_tp.at.last(t6, w2)), (%Equal.sym(Cd.Val, z, z2, (%e3 : {snd.of(t1, z) == snd.of(_, z) : Cd.Val}; {==})) : R.Is(D.Val.den(R.Cx.env(x), w2), _); dw2)))))))); \{}}; \{}}; \{}}; \{}})); \{}}; \{None: l2 => K1.ft(R.Ran.is(R.Ran.step(Fl.Step.split(False{}, None{}, Fl.Code.stuck{}, env, Nil{})), x, t4), l2); \{}}} : @m2: Maybe<&2, Fl.Two> -> @l2: V.Two.is(m2, R.Cx.env(x), t1) -> R.Ran.is(R.Ran.step(Fl.Step.split(False{}, m2, Fl.Code.stuck{}, env, Nil{})), x, t4)}(Fl.Val.two(w), V.val.two(R.Cx.env(x), w, t1, dw))), Srun_ki.ever.zero(x))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @c2: O.Cons(Con{b, rest}, R.Cx.env(x), env, t1, Cd.Val.nil{}) -> R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, b}, t4}, x, env)}(O.atoms.con(Con{b, rest}, R.Cx.env(x), env, t1, Cd.Val.nil{}, c)); \{}}; \{Nil: a2 => Unit{}; \{}}}; \{Dr.Got.miss: k2 => a2 => Scode_a.task.act(s, x, env, r, n, h, k2, a2); \{Dr.Got.no: a2 => Unit{}; \{}}}} : @g2: Dr.Got -> @a2: T.Got.is(g2, x, env, r, D.K.one(t1)) -> R.Act.is(Dr.St.build.part(g2, s, i, fst, j), x, env)}(Dr.Tab.atoms(Dr.St.tab(s), [p]), T.atoms.ok(Dr.St.tab(s), x, env, r, t7, [p], D.K.one(t1), Scode_s.con.mk(D.Sym.den(R.Cx.defs(x), r, p), Some{Cd.Val.nil{}}, t1, Cd.Val.nil{}, dp, {==})))
