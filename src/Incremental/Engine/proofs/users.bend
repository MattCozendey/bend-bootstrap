# The engine: the users of a name
# ===============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../impl.bend as Eg
import ./sets.bend as St
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# whether the def k is one of the users of j
def Reg(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  Sd.Names.has(Eg.Users.get(us, j), k)

def set.same(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> {Eg.Users.get(Eg.Users.set(j, ks, us), j) == ks : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, Eg.Users.set(j, ks, us)), Eg.Users.list(ks), Np.get.same(List<&2, List<&2, Word(8n)>>, j, Eg.Users.list(ks), us)) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == ks : List<&2, List<&2, Word(8n)>>}
  {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ks2: List<&2, List<&2, Word(8n)>> -> {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Eg.Users.list(ks2), Nil{}) == ks2 : List<&2, List<&2, Word(8n)>>}}(ks)

def set.other(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, n: K1.No(Sd.Name.is_eq(j, i))) ->
  {Eg.Users.get(Eg.Users.set(j, ks, us), i) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, Eg.Users.set(j, ks, us)), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, us),
    Np.get.other(List<&2, List<&2, Word(8n)>>, i, j, Eg.Users.list(ks), us, Np.name.sym(j, i, n))) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}
  {==}

def set.keep(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  k: K1.Yes(Reg(us, j, x)) -> K1.Yes(Sd.Names.has(ks, x)), +h: K1.Yes(Reg(us, i, x))) -> K1.Yes(Reg(Eg.Users.set(j, ks, us), i, x)):
  -t1 = Eg.Users.set(j, ks, us)
  By.bool.of(Sd.Name.is_eq(j, i), b => K1.Yes(Reg(t1, i, x)), +e => (%Np.name.eq(j, i, e) : K1.Yes(Reg(t1, _, x)); %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(t1, j), ks, set.same(j, ks, us)) : K1.Yes(Sd.Names.has(_, x)); k((%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : K1.Yes(Reg(us, _, x)); h : K1.Yes(Reg(us, j, x))))), e => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(t1, i), Eg.Users.get(us, i), set.other(j, ks, us, i, e)) : K1.Yes(Sd.Names.has(_, x)); h))

# Add
# ---

def con.keep(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: K1.Yes(Reg(us, i, x))) -> K1.Yes(Reg(Te.set.get(j, k, us), i, x)):
  set.keep(j, Con{k, Eg.Users.get(us, j)}, us, i, x, r => St.in.there(k, Eg.Users.get(us, j), x, r), h)

def add.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: K1.Yes(Reg(us, i, x))) -> K1.Yes(Reg(Eg.Users.add(js, k, us), i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      add.keep(rest, k, Te.set.get(j, k, us), i, x, con.keep(j, k, us, i, x, h))

def con.here(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> K1.Yes(Reg(Te.set.get(j, k, us), j, k)):
  %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Te.set.get(j, k, us), j), Con{k, Eg.Users.get(us, j)}, set.same(j, Con{k, Eg.Users.get(us, j)}, us)) : K1.Yes(Sd.Names.has(_, k))
  St.in.here(k, Eg.Users.get(us, j))

def add.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> K1.Yes(Reg(Eg.Users.add(js, k, us), i, k)):
  match js:
    case Nil{}:
      K1.ff(K1.Yes(Reg(us, i, k)), h)
    case Con{+j, +rest}:
      +t1 = Te.set.get(j, k, us)
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: K1.Yes(Bool.or(b, Sd.Names.has(rest, i))) -> K1.Yes(Reg(Eg.Users.add(rest, k, t1), i, k)), e => h2 => add.keep(rest, k, t1, i, k, (%Np.name.eq(j, i, e) : K1.Yes(Reg(t1, _, k)); con.here(j, k, us) : K1.Yes(Reg(t1, i, k)))), e => h2 => add.here(rest, k, t1, i, h2))(h)

# another name than k stays
def without.keep(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: K1.No(Sd.Name.is_eq(k, x)), h: St.In(ks, x)) -> St.In(Eg.Names.without(ks, k), x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t2 = Sd.Name.is_eq(j, x)
      +t1 = Eg.Names.without(rest, k)
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K1.Yes(Bool.or(t2, Sd.Names.has(rest, x))) -> St.In(Eg.Names.without.if(b, j, t1), x), +e => By.bool.of(t2, c => @h2: K1.Yes(Bool.or(c, Sd.Names.has(rest, x))) -> St.In(Eg.Names.without.if(True{}, j, t1), x), +f => h2 => K1.ft(St.In(t1, x), (%f : {_ == False{} : Bool}; (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : K1.No(Sd.Name.is_eq(_, x)); n : K1.No(t2)))), f => h2 => without.keep(rest, k, x, n, h2)), e => By.bool.of(t2, c => @h2: K1.Yes(Bool.or(c, Sd.Names.has(rest, x))) -> St.In(Eg.Names.without.if(False{}, j, t1), x), +f => h2 => (%Equal.sym(Bool, t2, True{}, f) : K1.Yes(Bool.or(_, Sd.Names.has(t1, x))); {==}), f => h2 => St.in.there(j, t1, x, without.keep(rest, k, x, n, h2))))(h)

def drop.other(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: K1.No(Sd.Name.is_eq(k, x)), h: K1.Yes(Reg(us, i, x))) -> K1.Yes(Reg(Eg.Users.drop(js, k, us), i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.other(rest, k, Te.set.without(j, us, k), i, x, n, set.keep(j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, x, r => without.keep(Eg.Users.get(us, j), k, x, n, r), h))

def drop.miss(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +o: St.Out(js, i), h: K1.Yes(Reg(us, i, x))) -> K1.Yes(Reg(Eg.Users.drop(js, k, us), i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      +t1 = Te.set.without(j, us, k)
      drop.miss(rest, k, t1, i, x, K1.or.r(Sd.Name.is_eq(j, i), Sd.Names.has(rest, i), o),
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(t1, i), Eg.Users.get(us, i), set.other(j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, K1.or.l(Sd.Name.is_eq(j, i), Sd.Names.has(rest, i), o))) : K1.Yes(Sd.Names.has(_, x)); h : K1.Yes(Reg(t1, i, x))))

# after a move, the def k is a user of each name of new
def move.here(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +go: St.Good(old), +gn: St.Good(new), +h: St.In(Eg.Picked.names(new), i),
  r: St.In(Eg.Picked.names(old), i) -> K1.Yes(Reg(us, i, k))) -> K1.Yes(Reg(Eg.Users.move(old, new, k, us), i, k)):
  +t1 = Te.others.names(old, new)
  By.bool.of(Eg.Picked.has(old, i), b => K1.Yes(Reg(Eg.Users.move(old, new, k, us), i, k)), +e => add.keep(Te.others.names(new, old), k, Eg.Users.drop(t1, k, us), i, k, drop.miss(t1, k, us, i, k, St.others.out(Eg.Picked.names(old), new, i, (%h : {Eg.Picked.has(new, i) == _ : Bool}; St.picked.has(new, i, gn))), r((%St.picked.has(old, i, go) : {_ == True{} : Bool}; e)))), e => add.here(Te.others.names(new, old), k, Eg.Users.drop(t1, k, us), i, St.others.in(Eg.Picked.names(new), old, i, e, h)))

# and the other defs are users as before
def move.other(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: K1.No(Sd.Name.is_eq(k, x)), h: K1.Yes(Reg(us, i, x))) ->
  K1.Yes(Reg(Eg.Users.move(old, new, k, us), i, x)):
  add.keep(Te.others.names(new, old), k, Eg.Users.drop(Te.others.names(old, new), k, us), i, x, drop.other(Te.others.names(old, new), k, us, i, x, n, h))

# All users
# ---------

def all.keep(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      all.keep(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, St.adds.keep(Eg.Users.get(us, j), s, k, h))

# the users of a name of js are among all of them
def all.here(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), h: St.In(js, i), +r: K1.Yes(Reg(us, i, k))) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      K1.ff(St.In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      +t1 = Eg.Picked.adds(Eg.Users.get(us, j), s)
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: K1.Yes(Bool.or(b, Sd.Names.has(rest, i))) -> St.In(Eg.Picked.names(Eg.Users.all(rest, us, t1)), k), e => h2 => all.keep(rest, us, t1, k, St.adds.here(Eg.Users.get(us, j), s, k, g, (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : K1.Yes(Reg(us, _, k)); r : K1.Yes(Reg(us, j, k))))), e => h2 => all.here(rest, us, t1, i, k, St.adds.good(Eg.Users.get(us, j), s, g), h2, r))(h)

def look.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +h: K1.Yes(Reg(ws, i, x))) -> K1.Yes(Reg(Eg.Lookers.add(js, k, ws), i, x)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      look.keep(rest, k, Eg.Lookers.if(Bool.or(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Users.get(ws, j), k)), j, k, ws), i, x, By.bool(Bool.or(Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Users.get(ws, j), k)), b => K1.Yes(Reg(Eg.Lookers.if(b, j, k, ws), i, x)), h, con.keep(j, k, ws, i, x, h)))

# i is the name k, or has k among its lookers
def Seen(ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  +j = i
  Bool.or(Sd.Name.is_eq(j, k), Reg(ws, j, k))

def seen.look(+js: List<&2, List<&2, Word(8n)>>, +m: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K1.Yes(Seen(ws, i, k))) -> K1.Yes(Seen(Eg.Lookers.add(js, m, ws), i, k)):
  By.bool(Sd.Name.is_eq(i, k), b => @h2: K1.Yes(Bool.or(b, Reg(ws, i, k))) -> K1.Yes(Bool.or(b, Reg(Eg.Lookers.add(js, m, ws), i, k))), h2 => {==}, h2 => look.keep(js, m, ws, i, k, h2))(h)

def look.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> K1.Yes(Seen(Eg.Lookers.add(js, k, ws), i, k)):
  match js:
    case Nil{}:
      K1.ff(K1.Yes(Seen(ws, i, k)), h)
    case Con{+j, +rest}:
      +t1 = Eg.Lookers.if(Seen(ws, j, k), j, k, ws)
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: K1.Yes(Bool.or(b, Sd.Names.has(rest, i))) -> K1.Yes(Seen(Eg.Lookers.add(rest, k, t1), i, k)), e => h2 => (%Np.name.eq(j, i, e) : K1.Yes(Seen(Eg.Lookers.add(rest, k, t1), _, k)); seen.look(rest, k, t1, j, k, By.bool.of(Seen(ws, j, k), b2 => K1.Yes(Seen(Eg.Lookers.if(b2, j, k, ws), j, k)), e2 => e2, e2 => Bo.or.r(Sd.Name.is_eq(j, k), Reg(Te.set.get(j, k, ws), j, k), con.here(j, k, ws))))), e => h2 => look.here(rest, k, t1, i, h2))(h)

def looks.keep(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: K1.Yes(Seen(ws, i, k))) -> K1.Yes(Seen(Eg.Lookers.adds(js, ds, ws), i, k)):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), i, k, seen.look(Eg.Prims.names(ds, j), j, ws, i, k, h))

# each def k of js is a looker of the names that its answer comes from
def looks.here(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, h: St.In(js, k), +p: St.In(Eg.Prims.names(ds, k), i)) -> K1.Yes(Seen(Eg.Lookers.adds(js, ds, ws), i, k)):
  match js:
    case Nil{}:
      K1.ff(K1.Yes(Seen(ws, i, k)), h)
    case Con{+j, +rest}:
      +t1 = Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> K1.Yes(Seen(Eg.Lookers.adds(rest, ds, t1), i, k)), e => h2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : K1.Yes(Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, _), _, ws)), i, k)); looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, k), k, ws), i, k, look.here(Eg.Prims.names(ds, k), k, ws, i, p))), e => h2 => looks.here(rest, ds, t1, k, i, h2, p))(h)
