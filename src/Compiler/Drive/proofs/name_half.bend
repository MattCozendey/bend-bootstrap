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
import ./name_ops.bend as Os
import ./name_num.bend as Nu

# The values that the code binds
# ------------------------------

def binds(env: Fl.Val, u: Fl.Val, w: Fl.Val) -> Fl.Val:
  Fl.Val.snoc(Fl.Val.snoc(env, u), w)

def binds.fst(+env: Fl.Val, +u: Fl.Val, +w: Fl.Val) -> {Fl.Val.at(binds(env, u, w), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  Tk.at.grow(Fl.Val.snoc(env, u), binds(env, u, w), Fl.Val.length(env), u, Tk.snoc.more(Fl.Val.snoc(env, u), w), O.env.last(env, u))

def binds.snd(+env: Fl.Val, +u: Fl.Val, +w: Fl.Val) -> {Fl.Val.at(binds(env, u, w), 1n+Fl.Val.length(env)) == Some{w} : Maybe<&2, Fl.Val>}:
  %Tk.snoc.length(env, u) : {Fl.Val.at(binds(env, u, w), _) == Some{w} : Maybe<&2, Fl.Val>}
  O.env.last(Fl.Val.snoc(env, u), w)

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

# the value v of the sort so has the sort of a part
def part.same(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -b: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(so, at, x, i, env, v)) -> R.Sorted(Dr.Sort.part(so), b, x, i, env, v):
  match so:
    case Dr.Sort.data{}:
      h
    case Dr.Sort.num{+t}:
      (+z, h1) = h
      (e, _) = h1
      %Equal.sym(Cd.Val, v, D.K.num(z), e) : R.True(Cd.Val.is_data(_))
      V.num.data(z)
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}

def half.ent(e: Dr.Ent, +n: Nat, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v), d: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), v)) ->
  R.EntOk(Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(e)), None{}}, x, i, env, r, v):
  match e:
    case Dr.Ent{+at, +nd, +so, +up}:
      match h:
        case (c, (_, (_, (s, _)))):
          (c, (d, (Unit{}, (part.same(so, at, Some{Fl.Atom.loc{n}}, x, i, env, v, s), (Unit{}, Unit{})))))

def half.set(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +j: Nat, +n: Nat, +v: Cd.Val, +o: R.Is(D.Rho.at(r, j), v), d: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), v)) ->
  R.TabOk(Dr.Tab.set(t, j, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(t, j))), None{}}), x, env, r):
  T.tab.set(t, x, env, r, h, j, Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(Dr.Ent.sort(Dr.Tab.at(t, j))), None{}}, v, o, half.ent(Dr.Tab.at(t, j), n, x, j, env, r, v, T.tab.at(t, x, env, r, h, j, v, o), d))

# the name j, if any, stands for v, which is the n-th value
def half.ok(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), j: Maybe<&2, Nat>, +n: Nat, +v: Cd.Val, o: R.Other(j, r, v), d: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), v)) -> R.TabOk(Dr.Tab.half(t, j, Fl.Atom.loc{n}), x, env, r):
  match j:
    case None{}:
      h
    case Some{+j0}:
      half.set(t, x, env, r, h, j0, n, v, o, d)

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
      Equal.trans(Dr.Tab, Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n})), j, Fl.Atom.loc{1n+n}), Dr.Tab.bind(Dr.Tab.halves(t, True{}, i, j, n)),
        Equal.cong(Dr.Tab, Dr.Tab, a => Dr.Tab.half(a, j, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(t), Some{i}, Fl.Atom.loc{n}), Dr.Tab.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n})), half.bind(t, Some{i}, Fl.Atom.loc{n})),
        half.bind(Dr.Tab.half(t, Some{i}, Fl.Atom.loc{n}), j, Fl.Atom.loc{1n+n}))
    case False{}:
      Equal.trans(Dr.Tab, Dr.Tab.half(Dr.Tab.half(Dr.Tab.bind(t), j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n})), Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.bind(Dr.Tab.halves(t, False{}, i, j, n)),
        Equal.cong(Dr.Tab, Dr.Tab, a => Dr.Tab.half(a, Some{i}, Fl.Atom.loc{1n+n}), Dr.Tab.half(Dr.Tab.bind(t), j, Fl.Atom.loc{n}), Dr.Tab.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n})), half.bind(t, j, Fl.Atom.loc{n})),
        half.bind(Dr.Tab.half(t, j, Fl.Atom.loc{n}), Some{i}, Fl.Atom.loc{1n+n}))

def vals.of(t: Dr.Tab, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), h: R.TabOk(t, x, env, r)) -> {Dr.Tab.vals(t) == Fl.Val.length(env) : Nat}:
  match t:
    case Dr.Tab{+es, +m, +n}:
      match h:
        case (_, (_, (e, _))):
          e

# the table once the code has bound the components y and z, as u and w
def halves.two(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +y: Cd.Val, +z: Cd.Val, +u: Fl.Val, +w: Fl.Val, hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)),
  du: R.Is(D.Val.den(R.Cx.env(x), u), y), dw: R.Is(D.Val.den(R.Cx.env(x), w), z)) -> R.TabOk(Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(t, fst, i, j, Dr.Tab.vals(t)))), x, binds(env, u, w), r):
  %halves.bind(t, fst, i, j, Dr.Tab.vals(t)) : R.TabOk(Dr.Tab.bind(_), x, binds(env, u, w), r)
  %halves.bind(Dr.Tab.bind(t), fst, i, j, Dr.Tab.vals(t)) : R.TabOk(_, x, binds(env, u, w), r)
  %Equal.sym(Nat, Dr.Tab.vals(t), Fl.Val.length(env), vals.of(t, x, env, r, h)) : R.TabOk(Dr.Tab.halves(Dr.Tab.bind(Dr.Tab.bind(t)), fst, i, j, _), x, binds(env, u, w), r)
  halves.ok(Dr.Tab.bind(Dr.Tab.bind(t)), x, binds(env, u, w), r, T.tab.bind(Dr.Tab.bind(t), x, Fl.Val.snoc(env, u), r, T.tab.bind(t, x, env, r, h, u), w), fst, i, j, Fl.Val.length(env), y, z, hi, hj,
    at.den(binds(env, u, w), Fl.Val.length(env), u, R.Cx.env(x), y, binds.fst(env, u, w), du), at.den(binds(env, u, w), 1n+Fl.Val.length(env), w, R.Cx.env(x), z, binds.snd(env, u, w), dw))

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

# m: the pair that the program finds
def part.two(m: Maybe<&2, Fl.Two>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, live: {Cd.Quan.is_dead(q) == False{} : Bool},
  hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)), l: V.Two.is(m, R.Cx.env(x), Cd.Val.tup{q, y, z})) -> R.Ran.is(R.Ran.step(Fl.Step.split(False{}, m, Fl.Code.stuck{}, env, Nil{})), x, Part.next(s, fst, i, j)):
  match m:
    case Some{Fl.Two{+q2, +u, +w}}:
      match l:
        case (+y2, (+z2, (du, (dw, e0)))):
          +e = {e0 : {Cd.Val.tup{q, y, z} == Cd.Val.tup{q2, y2, z2} : Cd.Val}}
          %Equal.trans(Bool, False{}, Cd.Quan.is_dead(q), Cd.Quan.is_dead(q2), Equal.sym(Bool, Cd.Quan.is_dead(q), False{}, live),
            Equal.cong(Cd.Val, Bool, v => Cd.Quan.is_dead(quan.of(v, q)), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e)) : R.Ran.is(R.Ran.step(Fl.Step.if(Nt.Bool.is_eq(False{}, _), Fl.State{Fl.Code.stuck{}, binds(env, u, w), Nil{}})), x, Part.next(s, fst, i, j))
          (r, (n, O.done.ok(s, x, env, r, n, h, Dr.Tab.bind(Dr.Tab.bind(Dr.Tab.halves(Dr.St.tab(s), fst, i, j, Dr.Tab.vals(Dr.St.tab(s))))), binds(env, u, w), r, N.grown.refl(r),
            halves.two(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), fst, i, j, y, z, u, w, hi, hj,
              (%Equal.sym(Cd.Val, y, y2, Equal.cong(Cd.Val, Cd.Val, v => fst.of(v, y), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e)) : R.Is(D.Val.den(R.Cx.env(x), u), _); du),
              (%Equal.sym(Cd.Val, z, z2, Equal.cong(Cd.Val, Cd.Val, v => snd.of(v, z), Cd.Val.tup{q, y, z}, Cd.Val.tup{q2, y2, z2}, e)) : R.Is(D.Val.den(R.Cx.env(x), w), _); dw)))))
    case None{}:
      K.ft(R.Ran.is(R.Ran.step(Fl.Step.split(False{}, None{}, Fl.Code.stuck{}, env, Nil{})), x, Part.next(s, fst, i, j)), l)

# the pair is at the atom a, as w
def part.act(+a: Fl.Atom, +w: Fl.Val, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, live: {Cd.Quan.is_dead(q) == False{} : Bool},
  hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)), e: {Fl.Atom.val(env, a) == Some{w} : Maybe<&2, Fl.Val>}, +d: R.Is(D.Val.den(R.Cx.env(x), w), Cd.Val.tup{q, y, z})) ->
  R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, a}, Part.next(s, fst, i, j)}, x, env):
  ((%Lo.ran.split(False{}, a, env, w, e, Equal.trans(Bool, Fl.Val.is_term(w), Ks.Val.is_term(Cd.Val.tup{q, y, z}), True{}, V.val.term(R.Cx.env(x), w, Cd.Val.tup{q, y, z}, d), {==})) : R.Ran.is(_, x, Part.next(s, fst, i, j));
    part.two(Fl.Val.two(w), s, x, env, r, n, h, fst, i, j, q, y, z, live, hi, hj, V.val.two(R.Cx.env(x), w, Cd.Val.tup{q, y, z}, d))), O.ever.none(x))

def part.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, live: {Cd.Quan.is_dead(q) == False{} : Bool},
  hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)), c: O.Cons(Con{a, rest}, R.Cx.env(x), env, Cd.Val.tup{q, y, z}, Cd.Val.nil{})) -> R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, a}, Part.next(s, fst, i, j)}, x, env):
  match c:
    case (+b, (+bs, (+w, (e, (+ew, (+dw, _)))))):
      %Equal.sym(Fl.Atom, a, b, Equal.cong(List<&2, Fl.Atom>, Fl.Atom, as => Nu.head(as, a), Con{a, rest}, Con{b, bs}, e)) : R.Act.is(Dr.Act.bind{Dr.Bind.split{False{}, _}, Part.next(s, fst, i, j)}, x, env)
      part.act(b, w, s, x, env, r, n, h, fst, i, j, q, y, z, live, hi, hj, ew, dw)

def part.got(g: Dr.Got, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +fst: Bool, +i: Nat, +j: Maybe<&2, Nat>, +q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, live: {Cd.Quan.is_dead(q) == False{} : Bool},
  hi: R.Is(D.Rho.at(r, i), R.K.part(fst, y, z)), hj: R.Other(j, r, R.K.part(Bool.not(fst), y, z)), a: T.Got.is(g, x, env, r, D.K.one(Cd.Val.tup{q, y, z}))) -> R.Act.is(Dr.St.build.part(g, s, i, fst, j), x, env):
  match g:
    case Dr.Got.ok{Con{+b, +rest}}:
      match a:
        case (c, _):
          part.con(b, rest, s, x, env, r, n, h, fst, i, j, q, y, z, live, hi, hj, O.atoms.con(Con{b, rest}, R.Cx.env(x), env, Cd.Val.tup{q, y, z}, Cd.Val.nil{}, c))
    case Dr.Got.ok{Nil{}}:
      Unit{}
    case Dr.Got.miss{+k}:
      O.task.ok(s, x, env, r, n, h, k, a)
    case Dr.Got.no{}:
      Unit{}

# the name i is a component of the pair p, and so is the name j, if any
def part.ok(+p: Dr.Sym, +fst: Bool, +j: Maybe<&2, Nat>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), k: R.Known(Dr.Node.part{p, fst, j}, R.Cx.env(x), env, r, v)) ->
  R.Act.is(Dr.St.build.part(Dr.Tab.atoms(Dr.St.tab(s), [p]), s, i, fst, j), x, env):
  match k:
    case (+q, (+y, (+z, (dp, (live, (e, hj)))))):
      part.got(Dr.Tab.atoms(Dr.St.tab(s), [p]), s, x, env, r, n, h, fst, i, j, q, y, z, live, (%e : R.Is(D.Rho.at(r, i), _); hi), hj,
        T.atoms.ok(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), [p], D.K.one(Cd.Val.tup{q, y, z}), K.con.mk(D.Sym.den(R.Cx.defs(x), r, p), Some{Cd.Val.nil{}}, Cd.Val.tup{q, y, z}, Cd.Val.nil{}, dp, {==})))
