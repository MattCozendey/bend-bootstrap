# Drive, tests: names for the fields of a constructor
# ===================================================
#
# When a test finds a constructor, the code binds its fields. The table gets a name for
# each of them, and one for the constructor itself (Dr.Tab.hit.of). A field says which
# constructor it is a part of, so the entries of these names are only right together:
# p is what all names stand for in the end.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./tab_kit.bend as K
import ./tab_less.bend as L
import ./tab_names.bend as N
import ./code_sym.bend as Sy
import ./val_fields.bend as F
import ./test_fields.bend as Fd
import ../../shared/wasm/kit.bend as Q

# Lists
# -----

def append.snoc(r: D.Rho(), +u: Maybe<&2, Cd.Val>, +q: D.Rho()) -> {List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}) == List.append(&2, Maybe<&2, Cd.Val>, D.Rho.snoc(r, u), q) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      Equal.cong(D.Rho(), D.Rho(), z => Con{w, z}, List.append(&2, Maybe<&2, Cd.Val>, rest, Con{u, q}), List.append(&2, Maybe<&2, Cd.Val>, D.Rho.snoc(rest, u), q), append.snoc(rest, u, q))

def append.at(r: D.Rho(), -u: Maybe<&2, Cd.Val>, -q: D.Rho()) -> {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}), D.Rho.length(r)) == u : Maybe<&2, Cd.Val>}:
  match r:
    case Nil{}:
      {==}
    case Con{_, rest}:
      append.at(rest, u, q)

def append.length(r: D.Rho(), -q: D.Rho()) -> {D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, r, q)) == Nat.add(D.Rho.length(r), D.Rho.length(q)) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, rest, q)), Nat.add(D.Rho.length(rest), D.Rho.length(q)), append.length(rest, q))

# the values env of a block, one more, and the others
def vals.snoc(env: Fl.Val, +u: Fl.Val, +vs: Fl.Val) -> {Fl.Val.append(env, Fl.Val.con{u, vs}) == Fl.Val.append(Fl.Val.snoc(env, u), vs) : Fl.Val}:
  match env:
    case Fl.Val.con{+a, +b}:
      Equal.cong(Fl.Val, Fl.Val, z => Fl.Val.con{a, z}, Fl.Val.append(b, Fl.Val.con{u, vs}), Fl.Val.append(Fl.Val.snoc(b, u), vs), vals.snoc(b, u, vs))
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
    case Fl.Val.nil{}:
      {==}

def vals.at(env: Fl.Val, -u: Fl.Val, -vs: Fl.Val) -> {Fl.Val.at(Fl.Val.append(env, Fl.Val.con{u, vs}), Fl.Val.length(env)) == Some{u} : Maybe<&2, Fl.Val>}:
  match env:
    case Fl.Val.con{_, b}:
      vals.at(b, u, vs)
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
    case Fl.Val.nil{}:
      {==}

def vals.length(env: Fl.Val, +vs: Fl.Val) -> {Fl.Val.length(Fl.Val.append(env, vs)) == Nat.add(Fl.Val.length(env), Fl.Val.length(vs)) : Nat}:
  match env:
    case Fl.Val.con{_, +b}:
      Equal.cong(Nat, Nat, n => 1n+n, Fl.Val.length(Fl.Val.append(b, vs)), Nat.add(Fl.Val.length(b), Fl.Val.length(vs)), vals.length(b, vs))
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
    case Fl.Val.nil{}:
      {==}

# New names for values of the code
# --------------------------------

# the table t has m names and n values, and its entries are right once the names stand
# for p
def Part(t: Dr.Tab, -m: Nat, -n: Nat, -x: R.Cx, -env: Fl.Val, -p: D.Rho()) -> Data:
  match t:
    case Dr.Tab{es, m2, n2}:
      R.P4({m2 == List.length(&2, Dr.Ent, es) : Nat}, {m2 == m : Nat}, {n2 == n : Nat}, R.EntsOk(es, x, env, p))

# a new name for the value y, which the code bound as its value n
def new.entry(-es: List<&2, Dr.Ent>, -x: R.Cx, -env: Fl.Val, -p: D.Rho(), +m: Nat, +n: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +y: Cd.Val, a: {m == List.length(&2, Dr.Ent, es) : Nat}, g: R.Is(D.Rho.at(p, m), y),
  c: R.True(Ks.Val.is_clean(y)), b: R.Is(D.Vals.den(Fl.Val.at(env, n), R.Cx.env(x)), y), d: Fd.Datas(so, y), u: R.Up(up, p)) ->
  R.NameOk(D.Rho.at(p, List.length(&2, Dr.Ent, es)), Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, x, List.length(&2, Dr.Ent, es), env, p):
  %a : R.NameOk(D.Rho.at(p, _), Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, x, _, env, p)
  N.name.mk(D.Rho.at(p, m), Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, x, m, env, p, y, g, (c, (b, (Unit{}, (Fd.part.sorted(so, Some{Fl.Atom.loc{n}}, x, m, env, y, d), (u, Unit{}))))))

def part.succ(-t: Dr.Tab, +l: Nat, +m: Nat, +n: Nat, -x: R.Cx, -env: Fl.Val, -p: D.Rho(), h: Part(t, Nat.add(l, 1n+m), Nat.add(l, 1n+n), x, env, p)) -> Part(t, 1n+Nat.add(l, m), 1n+Nat.add(l, n), x, env, p):
  %Q.add.succ(l, m) : Part(t, _, 1n+Nat.add(l, n), x, env, p)
  %Q.add.succ(l, n) : Part(t, Nat.add(l, 1n+m), _, x, env, p)
  h

# the value that the name after those of r stands for
def next.at(-p: D.Rho(), +r: D.Rho(), -u: Maybe<&2, Cd.Val>, -q: D.Rho(), +m: Nat, e: {p == List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}) : D.Rho()}, b: {m == D.Rho.length(r) : Nat}) -> {D.Rho.at(p, m) == u : Maybe<&2, Cd.Val>}:
  %Equal.sym(D.Rho(), p, List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}), e) : {D.Rho.at(_, m) == u : Maybe<&2, Cd.Val>}
  %Equal.sym(Nat, m, D.Rho.length(r), b) : {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}), _) == u : Maybe<&2, Cd.Val>}
  append.at(r, u, q)

# the value after those of env
def next.val(-env2: Fl.Val, +env: Fl.Val, -u: Fl.Val, -vs: Fl.Val, +n: Nat, e: {env2 == Fl.Val.append(env, Fl.Val.con{u, vs}) : Fl.Val}, b: {n == Fl.Val.length(env) : Nat}) -> {Fl.Val.at(env2, n) == Some{u} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Fl.Val, env2, Fl.Val.append(env, Fl.Val.con{u, vs}), e) : {Fl.Val.at(_, n) == Some{u} : Maybe<&2, Fl.Val>}
  %Equal.sym(Nat, n, Fl.Val.length(env), b) : {Fl.Val.at(Fl.Val.append(env, Fl.Val.con{u, vs}), _) == Some{u} : Maybe<&2, Fl.Val>}
  vals.at(env, u, vs)

def vals.den(-m: Maybe<&2, Fl.Val>, -u: Fl.Val, -E: D.Env, -y: Cd.Val, e: {m == Some{u} : Maybe<&2, Fl.Val>}, h: S.Is(E, u, y)) -> R.Is(D.Vals.den(m, E), y):
  %Equal.sym(Maybe<&2, Fl.Val>, m, Some{u}, e) : R.Is(D.Vals.den(_, E), y)
  h

# the entry for the value v of the code, y in K, and the ones before it
def news.entry(+es: List<&2, Dr.Ent>, +x: R.Cx, +env2: Fl.Val, +p: D.Rho(), +m: Nat, +n: Nat, +so: Dr.Sort, +up: Maybe<&2, Nat>, +y: Cd.Val, a: {m == List.length(&2, Dr.Ent, es) : Nat}, g: R.Is(D.Rho.at(p, m), y),
  cd: R.P2(R.True(Ks.Val.is_clean(y)), Fd.Datas(so, y)), b: R.Is(D.Vals.den(Fl.Val.at(env2, n), R.Cx.env(x)), y), u: R.Up(up, p), h: R.EntsOk(es, x, env2, p)) ->
  R.EntsOk(Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, es}, x, env2, p):
  (c, d) = cd
  (new.entry(es, x, env2, p, m, n, so, up, y, a, g, c, b, d, u), h)

# the names for the values vs, which are ys in K. r and env: what is there before them;
# q: what comes after them
def news.ok(vs: Fl.Val, +ys: Cd.Val, +x: R.Cx, +env2: Fl.Val, +p: D.Rho(), +so: Dr.Sort, +up: Maybe<&2, Nat>, +u: R.Up(up, p), +hv: S.Is(R.Cx.env(x), vs, ys), hs: Fd.Each(ys, so),
  +es: List<&2, Dr.Ent>, +m: Nat, +n: Nat, +r: D.Rho(), +env: Fl.Val, +q: D.Rho(), +ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(ys), q)) : D.Rho()},
  +ee: {env2 == Fl.Val.append(env, vs) : Fl.Val}, +a: {m == List.length(&2, Dr.Ent, es) : Nat}, +b: {m == D.Rho.length(r) : Nat}, +c: {n == Fl.Val.length(env) : Nat}, +h: R.EntsOk(es, x, env2, p)) ->
  Part(Dr.Tab.news(Fl.Val.length(vs), Dr.Tab{es, m, n}, Dr.Sort.part(so), up), Nat.add(Fl.Val.length(vs), m), Nat.add(Fl.Val.length(vs), n), x, env2, p):
  match vs:
    case Fl.Val.con{+v, +vs2}:
      Sy.con.use(D.Val.den(R.Cx.env(x), v), D.Val.den(R.Cx.env(x), vs2),
        w => Fd.Each(w, so) -> @+ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(w), q)) : D.Rho()} ->
          Part(Dr.Tab.news(1n+Fl.Val.length(vs2), Dr.Tab{es, m, n}, Dr.Sort.part(so), up), 1n+Nat.add(Fl.Val.length(vs2), m), 1n+Nat.add(Fl.Val.length(vs2), n), x, env2, p), ys, hv,
        +y => +z => +i => +j => +hs => +ep => part.succ(Dr.Tab.news(Fl.Val.length(vs2), Dr.Tab{Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, es}, 1n+m, 1n+n}, Dr.Sort.part(so), up), Fl.Val.length(vs2), m, n, x, env2, p,
          news.ok(vs2, z, x, env2, p, so, up, u, j, Fd.Each.rest(y, z, so, hs), Con{Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}, es}, 1n+m, 1n+n, D.Rho.snoc(r, Some{y}), Fl.Val.snoc(env, v), q,
            Equal.trans(D.Rho(), p, List.append(&2, Maybe<&2, Cd.Val>, r, Con{Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)}), List.append(&2, Maybe<&2, Cd.Val>, D.Rho.snoc(r, Some{y}), List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)), ep,
              append.snoc(r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q))),
            Equal.trans(Fl.Val, env2, Fl.Val.append(env, Fl.Val.con{v, vs2}), Fl.Val.append(Fl.Val.snoc(env, v), vs2), ee, vals.snoc(env, v, vs2)),
            Equal.cong(Nat, Nat, k => 1n+k, m, List.length(&2, Dr.Ent, es), a),
            Equal.trans(Nat, 1n+m, 1n+D.Rho.length(r), D.Rho.length(D.Rho.snoc(r, Some{y})), Equal.cong(Nat, Nat, k => 1n+k, m, D.Rho.length(r), b), Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{y})), 1n+D.Rho.length(r), N.rho.snoc.length(r, Some{y}))),
            Equal.trans(Nat, 1n+n, 1n+Fl.Val.length(env), Fl.Val.length(Fl.Val.snoc(env, v)), Equal.cong(Nat, Nat, k => 1n+k, n, Fl.Val.length(env), c), Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(env, v)), 1n+Fl.Val.length(env), K.snoc.length(env, v))),
            news.entry(es, x, env2, p, m, n, so, up, y, a, next.at(p, r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q), m, ep, b), Fd.Each.first(y, z, so, hs),
              vals.den(Fl.Val.at(env2, n), v, R.Cx.env(x), y, next.val(env2, env, v, vs2, n, ee, c), i), u, h))))(hs, ep)
    case Fl.Val.lab{_}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.rfl{}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.opq{}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.tup{_, _, _}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.ctor{_, _}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.nat{_}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.u32{_}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.word{_, _}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.odd{_}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.fun{_, _}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.exp{_, _}:
      (a, ({==}, ({==}, h)))
    case Fl.Val.nil{}:
      (a, ({==}, ({==}, h)))

# The table after a hit
# ---------------------

def rho.old(r: D.Rho(), -q: D.Rho(), i: Nat, h: R.True(Nat.is_lt(i, D.Rho.length(r)))) -> {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, q), i) == D.Rho.at(r, i) : Maybe<&2, Cd.Val>}:
  match r i:
    case Nil{} 0n:
      K.ff({D.Rho.at(q, 0n) == None{} : Maybe<&2, Cd.Val>}, h)
    case Nil{} 1n+j:
      K.ff({D.Rho.at(q, 1n+j) == None{} : Maybe<&2, Cd.Val>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, s} 1n+j:
      rho.old(s, q, j, h)

# the old entries, when the code has bound more and there are more names
def ents.grown(es: List<&2, Dr.Ent>, +x: R.Cx, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +r: D.Rho(), +q: D.Rho(), +l: R.True(Nat.is_le(List.length(&2, Dr.Ent, es), D.Rho.length(r))), h: R.EntsOk(es, x, env, r)) ->
  R.EntsOk(es, x, env2, List.append(&2, Maybe<&2, Cd.Val>, r, q)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      (a, b) = h
      ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, q), List.length(&2, Dr.Ent, rest)), D.Rho.at(r, List.length(&2, Dr.Ent, rest)),
          rho.old(r, q, List.length(&2, Dr.Ent, rest), N.lt.of_le(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l))) : R.NameOk(_, e, x, List.length(&2, Dr.Ent, rest), env2, List.append(&2, Maybe<&2, Cd.Val>, r, q));
        N.name.grow(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, env2, m, r, List.append(&2, Maybe<&2, Cd.Val>, r, q), L.less.append(r, q), a)),
        ents.grown(rest, x, env, env2, m, r, q, N.le.pred(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l), b))

# the new names stand for the values ys
def nams.den(ys: Cd.Val, -so: Dr.Sort, +kd: List<&2, Cd.Def>, +p: D.Rho(), +m: Nat, +r: D.Rho(), +q: D.Rho(), hs: Fd.Each(ys, so), +ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(ys), q)) : D.Rho()}, +b: {m == D.Rho.length(r) : Nat}) ->
  R.Is(D.Syms.den(kd, p, Dr.Sym.nams(F.Val.length(ys), m)), ys):
  match ys:
    case Cd.Val.con{+y, +z}:
      Sy.con.mk(D.Rho.at(p, m), D.Syms.den(kd, p, Dr.Sym.nams(F.Val.length(z), 1n+m)), y, z, next.at(p, r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q), m, ep, b),
        nams.den(z, so, kd, p, 1n+m, D.Rho.snoc(r, Some{y}), q, Fd.Each.rest(y, z, so, hs),
          Equal.trans(D.Rho(), p, List.append(&2, Maybe<&2, Cd.Val>, r, Con{Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)}), List.append(&2, Maybe<&2, Cd.Val>, D.Rho.snoc(r, Some{y}), List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)), ep,
            append.snoc(r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q))),
          Equal.trans(Nat, 1n+m, 1n+D.Rho.length(r), D.Rho.length(D.Rho.snoc(r, Some{y})), Equal.cong(Nat, Nat, k => 1n+k, m, D.Rho.length(r), b), Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{y})), 1n+D.Rho.length(r), N.rho.snoc.length(r, Some{y})))))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.rfl{}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.opq{}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.exp{_, _}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(R.Is(Some{Cd.Val.nil{}}, ys), hs)
