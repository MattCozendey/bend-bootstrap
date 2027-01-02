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
import ./tab_view.bend as Tv
import ./code_sym.bend as Sy
import ./val_fields.bend as F
import ./test_fields.bend as Fd
import ./test_ent.bend as En
import ./code_act.bend as Ac
import ./val_kit.bend as Vk
import ./val_norm.bend as No
import ../../../Shared/proofs/kit.bend as Q

# Lists
# -----

def Ent.loc(n: Nat, so: Dr.Sort, up: Maybe<&2, Nat>) -> Dr.Ent:
  Dr.Ent{Some{Fl.Atom.loc{n}}, Dr.Node.any{}, Dr.Sort.part(so), up}

def append.snoc(r: D.Rho(), +u: Maybe<&2, Cd.Val>, +q: D.Rho()) -> {List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}) == List.append(&2, Maybe<&2, Cd.Val>, D.Rho.snoc(r, u), q) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      %append.snoc(rest, u, q) : {Con{w, List.append(&2, Maybe<&2, Cd.Val>, rest, Con{u, q})} == Con{w, _} : D.Rho()}
      {==}

def append.at(r: D.Rho(), -u: Maybe<&2, Cd.Val>, -q: D.Rho()) -> {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}), D.Rho.length(r)) == u : Maybe<&2, Cd.Val>}:
  match r:
    case Nil{}:
      {==}
    case Con{_, rest}:
      append.at(rest, u, q)

# the values env of a block, one more, and the others
def vals.snoc(env: Fl.Val, +u: Fl.Val, +vs: Fl.Val) -> {Fl.Val.append(env, Fl.Val.con{u, vs}) == Fl.Val.append(Fl.Val.snoc(env, u), vs) : Fl.Val}:
  match env:
    case Fl.Val.con{+a, +b}:
      %vals.snoc(b, u, vs) : {Fl.Val.con{a, Fl.Val.append(b, Fl.Val.con{u, vs})} == Fl.Val.con{a, _} : Fl.Val}
      {==}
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
      %vals.length(b, vs) : {1n+Fl.Val.length(Fl.Val.append(b, vs)) == 1n+_ : Nat}
      {==}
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
    case Dr.Tab{es, +m2, n2}:
      Q.P4({m2 == D.length.of2(es, m2) : Nat}, {m2 == m : Nat}, {n2 == n : Nat}, R.EntsOk(D.Ix.list(es, m2), x, env, p))

# the value that the name after those of r stands for
def next.at(-p: D.Rho(), +r: D.Rho(), -u: Maybe<&2, Cd.Val>, -q: D.Rho(), +m: Nat, e: {p == List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q}) : D.Rho()}, b: {m == D.Rho.length(r) : Nat}) -> {D.Rho.at(p, m) == u : Maybe<&2, Cd.Val>}:
  -t1 = List.append(&2, Maybe<&2, Cd.Val>, r, Con{u, q})
  %Equal.sym(D.Rho(), p, t1, e) : {D.Rho.at(_, m) == u : Maybe<&2, Cd.Val>}
  %Equal.sym(Nat, m, D.Rho.length(r), b) : {D.Rho.at(t1, _) == u : Maybe<&2, Cd.Val>}
  append.at(r, u, q)

def vals.den(-m: Maybe<&2, Fl.Val>, -u: Fl.Val, -E: D.Env, -y: Cd.Val, e: {m == Some{u} : Maybe<&2, Fl.Val>}, h: S.Is(E, u, y)) -> R.Is(D.Vals.den(m, E), y):
  %Equal.sym(Maybe<&2, Fl.Val>, m, Some{u}, e) : R.Is(D.Vals.den(_, E), y)
  h

# the names for the values vs, which are ys in K. r and env: what is there before them;
# q: what comes after them
def news.ok(vs: Fl.Val, +ys: Cd.Val, +x: R.Cx, +env2: Fl.Val, +p: D.Rho(), +so: Dr.Sort, +up: Maybe<&2, Nat>, +u: R.Up(up, p), +hv: S.Is(R.Cx.env(x), vs, ys), hs: Fd.Each(ys, so),
  +es: Dr.Ix, +m: Nat, +n: Nat, +r: D.Rho(), +env: Fl.Val, +q: D.Rho(), +ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(ys), q)) : D.Rho()},
  +ee: {env2 == Fl.Val.append(env, vs) : Fl.Val}, +a: {m == D.length.of2(es, m) : Nat}, +b: {m == D.Rho.length(r) : Nat}, +c: {n == Fl.Val.length(env) : Nat}, +h: R.EntsOk(D.Ix.list(es, m), x, env2, p)) ->
  Part(Dr.Tab.news(Fl.Val.length(vs), Dr.Tab{es, m, n}, Dr.Sort.part(so), up), Nat.add(Fl.Val.length(vs), m), Nat.add(Fl.Val.length(vs), n), x, env2, p):
  match vs:
    case Fl.Val.con{+v, +vs2}:
      Sy.con.use(D.Val.den(R.Cx.env(x), v), D.Val.den(R.Cx.env(x), vs2),
        w => Fd.Each(w, so) -> @+ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(w), q)) : D.Rho()} ->
          Part(Dr.Tab.news(1n+Fl.Val.length(vs2), Dr.Tab{es, m, n}, Dr.Sort.part(so), up), 1n+Nat.add(Fl.Val.length(vs2), m), 1n+Nat.add(Fl.Val.length(vs2), n), x, env2, p), ys, hv,
        +y => +z => i => j => +hs => +ep => (%Q.add.succ(Fl.Val.length(vs2), m) : Part(Dr.Tab.news(Fl.Val.length(vs2), Dr.Tab{Dr.Ix.set(es, m, Ent.loc(n, so, up)), 1n+m, 1n+n}, Dr.Sort.part(so), up), _, 1n+Nat.add(Fl.Val.length(vs2), n), x, env2, p); %Q.add.succ(Fl.Val.length(vs2), n) : Part(Dr.Tab.news(Fl.Val.length(vs2), Dr.Tab{Dr.Ix.set(es, m, Ent.loc(n, so, up)), 1n+m, 1n+n}, Dr.Sort.part(so), up), Nat.add(Fl.Val.length(vs2), 1n+m), _, x, env2, p); news.ok(vs2, z, x, env2, p, so, up, u, j, Fd.Each.rest(y, z, so, hs), Dr.Ix.set(es, m, Ent.loc(n, so, up)), 1n+m, 1n+n, D.Rho.snoc(r, Some{y}), Fl.Val.snoc(env, v), q, (%append.snoc(r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)) : {p == _ : D.Rho()}; ep), (%vals.snoc(env, v, vs2) : {env2 == _ : Fl.Val}; ee), Tv.list.length(Dr.Ix.set(es, m, Ent.loc(n, so, up)), 1n+m), (%Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{y})), 1n+D.Rho.length(r), N.rho.snoc.length(r, Some{y})) : {1n+m == _ : Nat}; %b : {1n+m == 1n+_ : Nat}; {==}), (%Equal.sym(Nat, Fl.Val.length(Fl.Val.snoc(env, v)), 1n+Fl.Val.length(env), K.snoc.length(env, v)) : {1n+n == _ : Nat}; %c : {1n+n == 1n+_ : Nat}; {==}), (%Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(es, m, Ent.loc(n, so, up)), 1n+m), Con{Ent.loc(n, so, up), D.Ix.list(es, m)}, Tv.list.push(es, m, Ent.loc(n, so, up))) : R.EntsOk(_, x, env2, p); {\{Tuple: c2 => d => ((%a : R.NameOk(D.Rho.at(p, _), Ent.loc(n, so, up), x, _, env2, p); N.name.mk(D.Rho.at(p, m), Ent.loc(n, so, up), x, m, env2, p, y, next.at(p, r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q), m, ep, b), (c2, (vals.den(Fl.Val.at(env2, n), v, R.Cx.env(x), y, (%Equal.sym(Fl.Val, env2, Fl.Val.append(env, Fl.Val.con{v, vs2}), ee) : {Fl.Val.at(_, n) == Some{v} : Maybe<&2, Fl.Val>}; %Equal.sym(Nat, n, Fl.Val.length(env), c) : {Fl.Val.at(Fl.Val.append(env, Fl.Val.con{v, vs2}), _) == Some{v} : Maybe<&2, Fl.Val>}; vals.at(env, v, vs2)), i), (Unit{}, (Fd.part.sorted(so, Some{Fl.Atom.loc{n}}, x, m, env2, y, d), (u, Unit{}))))))), h); \{}} : @cd2: Q.P2(Q.Yes(Ks.Val.is_clean(y)), Fd.Datas(so, y)) -> R.EntsOk(Con{Ent.loc(n, so, up), D.Ix.list(es, m)}, x, env2, p)}(Fd.Each.first(y, z, so, hs))))))(hs, ep)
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

# Old and new names
# -----------------

def rho.old(r: D.Rho(), -q: D.Rho(), i: Nat, h: Q.Yes(Nat.is_lt(i, D.Rho.length(r)))) -> {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, q), i) == D.Rho.at(r, i) : Maybe<&2, Cd.Val>}:
  match r i:
    case Nil{} 0n:
      Q.ff({D.Rho.at(q, 0n) == None{} : Maybe<&2, Cd.Val>}, h)
    case Nil{} 1n+j:
      Q.ff({D.Rho.at(q, 1n+j) == None{} : Maybe<&2, Cd.Val>}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, s} 1n+j:
      rho.old(s, q, j, h)

# the old entries, when the code has bound more and there are more names
def ents.grown(es: List<&2, Dr.Ent>, +x: R.Cx, +env: Fl.Val, +env2: Fl.Val, +m: K.More(env, env2), +r: D.Rho(), +q: D.Rho(), +l: Q.Yes(Nat.is_le(List.length(&2, Dr.Ent, es), D.Rho.length(r))), h: R.EntsOk(es, x, env, r)) ->
  R.EntsOk(es, x, env2, List.append(&2, Maybe<&2, Cd.Val>, r, q)):
  match es:
    case Nil{}:
      h
    case Con{+e, +rest}:
      (a, b) = h
      ((%Equal.sym(Maybe<&2, Cd.Val>, D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, q), List.length(&2, Dr.Ent, rest)), D.Rho.at(r, List.length(&2, Dr.Ent, rest)),
          rho.old(r, q, List.length(&2, Dr.Ent, rest), Q.le.lt(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l))) : R.NameOk(_, e, x, List.length(&2, Dr.Ent, rest), env2, List.append(&2, Maybe<&2, Cd.Val>, r, q));
        N.name.grow(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, env2, m, r, List.append(&2, Maybe<&2, Cd.Val>, r, q), L.less.append(r, q), a)),
        ents.grown(rest, x, env, env2, m, r, q, Q.le.pred(List.length(&2, Dr.Ent, rest), D.Rho.length(r), l), b))

# the new names stand for the values ys
def nams.den(ys: Cd.Val, -so: Dr.Sort, +kd: List<&2, Cd.Def>, +p: D.Rho(), +m: Nat, +r: D.Rho(), +q: D.Rho(), hs: Fd.Each(ys, so), +ep: {p == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(ys), q)) : D.Rho()}, +b: {m == D.Rho.length(r) : Nat}) ->
  R.Is(D.Syms.den(kd, p, Dr.Sym.nams(F.Val.length(ys), m)), ys):
  match ys:
    case Cd.Val.con{+y, +z}:
      Sy.con.mk(D.Rho.at(p, m), D.Syms.den(kd, p, Dr.Sym.nams(F.Val.length(z), 1n+m)), y, z, next.at(p, r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q), m, ep, b),
        nams.den(z, so, kd, p, 1n+m, D.Rho.snoc(r, Some{y}), q, Fd.Each.rest(y, z, so, hs),
          (%append.snoc(r, Some{y}, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(z), q)) : {p == _ : D.Rho()}; ep),
          (%Equal.sym(Nat, D.Rho.length(D.Rho.snoc(r, Some{y})), 1n+D.Rho.length(r), N.rho.snoc.length(r, Some{y})) : {1n+m == _ : Nat}; %b : {1n+m == 1n+_ : Nat}; {==})))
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

# the last name of all
def last.at(r: D.Rho(), +u: D.Rho(), +c: Maybe<&2, Cd.Val>) -> {D.Rho.at(List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, u, [c])), Nat.add(D.Rho.length(r), D.Rho.length(u))) == c : Maybe<&2, Cd.Val>}:
  match r:
    case Nil{}:
      append.at(u, c, r)
    case Con{_, rest}:
      last.at(rest, u, c)

def last.one(u: D.Rho(), -c: Maybe<&2, Cd.Val>) -> {D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, u, [c])) == 1n+D.Rho.length(u) : Nat}:
  match u:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %last.one(rest, c) : {1n+D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, rest, [c])) == 1n+_ : Nat}
      {==}

def last.length(r: D.Rho(), +u: D.Rho(), +c: Maybe<&2, Cd.Val>) -> {D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, u, [c]))) == 1n+Nat.add(D.Rho.length(r), D.Rho.length(u)) : Nat}:
  match r:
    case Nil{}:
      last.one(u, c)
    case Con{_, +rest}:
      %last.length(rest, u, c) : {1n+D.Rho.length(List.append(&2, Maybe<&2, Cd.Val>, rest, List.append(&2, Maybe<&2, Cd.Val>, u, [c]))) == 1n+_ : Nat}
      {==}

# one entry more, for the last name
def part.add(t: Dr.Tab, +m: Nat, +n: Nat, -x: R.Cx, -env: Fl.Val, -p: D.Rho(), h: Part(t, m, n, x, env, p), +e: Dr.Ent, k: R.NameOk(D.Rho.at(p, m), e, x, m, env, p), lp: {D.Rho.length(p) == 1n+m : Nat}, lv: {Fl.Val.length(env) == n : Nat}) ->
  R.TabOk(Dr.Tab.add(t, e), x, env, p):
  match t:
    case Dr.Tab{+es, +m2, +n2}:
      (+a, (+b, (c, d))) = h
      +ls = D.Ix.list(es, m2)
      %Equal.sym(List<&2, Dr.Ent>, D.Ix.list(Dr.Ix.set(es, m2, e), 1n+m2), Con{e, ls}, Tv.list.push(es, m2, e)) :
        Q.P4({1n+m2 == List.length(&2, Dr.Ent, _) : Nat}, {1n+m2 == D.Rho.length(p) : Nat}, {n2 == Fl.Val.length(env) : Nat}, R.EntsOk(_, x, env, p))
      (Equal.cong(Nat, Nat, i => 1n+i, m2, List.length(&2, Dr.Ent, ls), a),
        (Equal.trans(Nat, 1n+m2, 1n+m, D.Rho.length(p), (%b : {1n+m2 == 1n+_ : Nat}; {==}), Equal.sym(Nat, D.Rho.length(p), 1n+m, lp)),
          (Equal.trans(Nat, n2, n, Fl.Val.length(env), c, Equal.sym(Nat, Fl.Val.length(env), n, lv)),
            ((%a : R.NameOk(D.Rho.at(p, _), e, x, _, env, p); %Equal.sym(Nat, m2, m, b) : R.NameOk(D.Rho.at(p, _), e, x, _, env, p); k), d))))

# what the names stand for after a hit: the old ones, one for each field, and one for the
# constructor
def Hit.rho(r: D.Rho(), k: List<&2, Word(8n)>, +xs: Cd.Val) -> D.Rho():
  List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(xs), [Some{D.K.ctor(k, xs)}]))

def hit.grown(+r: D.Rho(), +k: List<&2, Word(8n)>, +xs: Cd.Val) -> R.Grown(r, Hit.rho(r, k, xs)):
  (List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(xs), [Some{D.K.ctor(k, xs)}]), {==})

# The entries after a hit
# -----------------------

def nams.length(l: Nat, +m: Nat) -> {List.length(&2, Dr.Sym, Dr.Sym.nams(l, m)) == l : Nat}:
  match l:
    case 0n:
      {==}
    case 1n+(+p):
      %nams.length(p, 1n+m) : {1n+List.length(&2, Dr.Sym, Dr.Sym.nams(p, 1n+m)) == 1n+_ : Nat}
      {==}

# what the sort of an entry says of its value
def sort.datas(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(so, at, x, i, env, v)) -> Fd.Datas(so, v):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      h
    case Dr.Sort.num{_}:
      (+z, (a, _)) = h
      %Equal.sym(Cd.Val, v, D.K.num(z), a) : Q.Yes(Cd.Val.is_data(_))
      S.num.data(z)

# the value v of the name i is the constructor at the atom j0 with the fields vs, which are
# xs in K. The code has bound them
def hit.tab(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e: Dr.Ent, +ke: R.EntOk(e, x, i, env, r, v), c: R.no.is_closure(e),
  +j0: Nat, +k: List<&2, Word(8n)>, +vs: Fl.Val, +xs: Cd.Val, +hv: S.Is(R.Cx.env(x), vs, xs), +w: R.View(v, k, Fl.Val.length(vs), xs), +ca: R.Is(D.Vals.den(Fl.Val.at(env, j0), R.Cx.env(x)), D.K.ctor(k, xs))) ->
  Q.P2(R.TabOk(Dr.Tab.hit.of(Fl.Val.length(vs), t, Fl.Atom.loc{j0}, i, k, e, Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), x, Fl.Val.append(env, vs), Hit.rho(r, k, xs)), R.Is(D.Syms.den(R.Cx.defs(x), Hit.rho(r, k, xs), Dr.Sym.nams(Fl.Val.length(vs), Dr.Tab.names(t))), xs)):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (+a1, (+b1, (+c1, d1))) = h
      -t8 = Nat.add(D.Rho.length(r), D.Rho.length(D.Rho.of(xs)))
      +t6 = Dr.Sym.nams(Fl.Val.length(vs), m)
      +t5 = D.K.ctor(k, xs)
      +t4 = Hit.rho(r, k, xs)
      -t10 = D.Rho.at(t4, Nat.add(Fl.Val.length(vs), m))
      +t3 = Dr.Ent.sort(e)
      +t7 = Dr.Tab.news(Fl.Val.length(vs), Dr.Tab{es, m, n}, Dr.Sort.part(t3), Some{Nat.add(Fl.Val.length(vs), m)})
      +t2 = Fl.Val.append(env, vs)
      +t1: Dr.Ent = Dr.Ent{Some{Fl.Atom.loc{j0}}, Dr.Node.ctor{k, t6}, Dr.Sort.part(t3), None{}}
      +hs = {Fd.view.each(v, k, Fl.Val.length(vs), xs, t3, w, En.ent.clean(e, x, i, env, r, v, ke), sort.datas(t3, Ac.Ent.at(e), x, i, env, v, En.ent.sorted(e, x, i, env, r, v, ke))) : Fd.Each(xs, t3)}
      +t9 = {(%No.length.same(vs, R.Cx.env(x), xs, hv) : R.Is(D.Syms.den(R.Cx.defs(x), Hit.rho(r, k, xs), Dr.Sym.nams(_, m)), xs); nams.den(xs, t3, R.Cx.defs(x), Hit.rho(r, k, xs), m, r, [Some{D.K.ctor(k, xs)}], hs, {==}, b1)) : R.Is(D.Syms.den(R.Cx.defs(x), Hit.rho(r, k, xs), Dr.Sym.nams(Fl.Val.length(vs), m)), xs)}
      +ss = {t9 : R.Is(D.Syms.den(R.Cx.defs(x), t4, t6), xs)}
      (T.tab.set(Dr.Tab.add(t7, t1), x, t2, t4, (+em = {(%Equal.sym(Nat, D.Rho.length(D.Rho.of(xs)), Fl.Val.length(vs), (%No.length.same(vs, R.Cx.env(x), xs, hv) : {D.Rho.length(D.Rho.of(xs)) == _ : Nat}; Fd.Each.length(xs, t3, hs))) : {Nat.add(Fl.Val.length(vs), m) == Nat.add(D.Rho.length(r), _) : Nat}; %b1 : {Nat.add(Fl.Val.length(vs), m) == Nat.add(_, Fl.Val.length(vs)) : Nat}; Q.add.comm(Fl.Val.length(vs), m)) : {Nat.add(Fl.Val.length(vs), m) == t8 : Nat}}; +at = {(%Equal.sym(Nat, Nat.add(Fl.Val.length(vs), m), t8, em) : {D.Rho.at(t4, _) == Some{t5} : Maybe<&2, Cd.Val>}; last.at(r, D.Rho.of(xs), Some{t5})) : R.Is(t10, t5)}; part.add(t7, Nat.add(Fl.Val.length(vs), m), Nat.add(Fl.Val.length(vs), n), x, t2, t4, news.ok(vs, xs, x, t2, t4, t3, Some{Nat.add(Fl.Val.length(vs), m)}, (t5, at), hv, hs, es, m, n, r, env, [Some{t5}], {==}, {==}, a1, b1, c1, ents.grown(D.Ix.list(es, m), x, env, t2, K.more.append(env, vs), r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(xs), [Some{t5}]), (%b1 : Q.Yes(Nat.is_le(D.length.of2(es, m), _)); (%a1 : Q.Yes(Nat.is_le(_, m)); Q.le.refl(m))), d1)), t1, N.name.mk(t10, t1, x, Nat.add(Fl.Val.length(vs), m), t2, t4, t5, at, (Q.and.i(True{}, Ks.Val.is_clean(D.K.row(xs)), {==}, Fd.Each.clean(xs, t3, hs)), (N.vals.grow(Fl.Val.at(env, j0), Fl.Val.at(t2, j0), R.Cx.env(x), t5, y => e2 => K.at.grow(env, t2, j0, y, K.more.append(env, vs), e2), ca), (Vk.ctor.mk(k, D.Syms.den(R.Cx.defs(x), t4, t6), xs, t9, Fd.Each.terms(xs, t3, hs)), (Fd.part.sorted(t3, Some{Fl.Atom.loc{j0}}, x, Nat.add(Fl.Val.length(vs), m), t2, t5, Fd.datas.map(t3, D.K.row(xs), t5, Fd.Each.data(xs, t3, hs), z => Q.and.i(True{}, Cd.Val.is_data(D.K.row(xs)), {==}, z))), (Unit{}, Unit{})))))), (%Equal.sym(Nat, Nat.add(Fl.Val.length(vs), m), t8, em) : {D.Rho.length(t4) == 1n+_ : Nat}; last.length(r, D.Rho.of(xs), Some{t5})), Equal.trans(Nat, Fl.Val.length(t2), Nat.add(Fl.Val.length(env), Fl.Val.length(vs)), Nat.add(Fl.Val.length(vs), n), vals.length(env, vs), (%c1 : {Nat.add(_, Fl.Val.length(vs)) == Nat.add(Fl.Val.length(vs), n) : Nat}; Q.add.comm(n, Fl.Val.length(vs)))))), i, Dr.Ent.with(e, Dr.Node.view{k, t6}), v, L.less.at(r, t4, i, v, L.less.append(r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(xs), [Some{t5}])), g), En.with.ok(e, Dr.Node.view{k, t6}, x, i, env, t2, K.more.append(env, vs), r, t4, L.less.append(r, List.append(&2, Maybe<&2, Cd.Val>, D.Rho.of(xs), [Some{t5}])), v, ke, c, {==}, (xs, (ss, (%Equal.sym(Nat, List.length(&2, Dr.Sym, t6), Fl.Val.length(vs), nams.length(Fl.Val.length(vs), m)) : R.View(v, k, _, xs); w))))), ss)
