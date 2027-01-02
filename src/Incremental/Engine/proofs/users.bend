# The engine: the users of a name
# ===============================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ../../../Shared/proofs/split.bend as By

# whether the def k is one of the users of j
def Reg(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  Eg.Names.has(Eg.Users.get(us, j), k)

def set.same(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> {Eg.Users.get(Eg.Users.set(j, ks, us), j) == ks : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, Eg.Users.set(j, ks, us)), Eg.Users.list(ks), Np.get.same(List<&2, List<&2, Word(8n)>>, j, Eg.Users.list(ks), us)) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == ks : List<&2, List<&2, Word(8n)>>}
  {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ks2: List<&2, List<&2, Word(8n)>> -> {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Eg.Users.list(ks2), Nil{}) == ks2 : List<&2, List<&2, Word(8n)>>}}(ks)

def set.other(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, i) == False{} : Bool}) ->
  {Eg.Users.get(Eg.Users.set(j, ks, us), i) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, Eg.Users.set(j, ks, us)), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, us),
    Np.get.other(List<&2, List<&2, Word(8n)>>, i, j, Eg.Users.list(ks), us, Np.name.sym(j, i, n))) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}
  {==}

def set.keep(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  k: {Reg(us, j, x) == True{} : Bool} -> {Eg.Names.has(ks, x) == True{} : Bool}, +h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.set(j, ks, us), i, x) == True{} : Bool}:
  By.bool.of(Sd.Name.is_eq(j, i), b => {Reg(Eg.Users.set(j, ks, us), i, x) == True{} : Bool}, +e => (%Np.name.eq(j, i, e) : {Reg(Eg.Users.set(j, ks, us), _, x) == True{} : Bool}; %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, ks, us), j), ks, set.same(j, ks, us)) : {Eg.Names.has(_, x) == True{} : Bool}; k((%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Reg(us, _, x) == True{} : Bool}; h : {Reg(us, j, x) == True{} : Bool}))), +e => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, ks, us), i), Eg.Users.get(us, i), set.other(j, ks, us, i, e)) : {Eg.Names.has(_, x) == True{} : Bool}; h))

# Add
# ---

def con.keep(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, x) == True{} : Bool}:
  set.keep(j, Con{k, Eg.Users.get(us, j)}, us, i, x, r => St.in.there(k, Eg.Users.get(us, j), x, r), h)

def add.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.add(js, k, us), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      add.keep(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, x, con.keep(j, k, us, i, x, h))

def con.here(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), j, k) == True{} : Bool}:
  %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), j), Con{k, Eg.Users.get(us, j)}, set.same(j, Con{k, Eg.Users.get(us, j)}, us)) : {Eg.Names.has(_, k) == True{} : Bool}
  St.in.here(k, Eg.Users.get(us, j))

def add.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> {Reg(Eg.Users.add(js, k, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Reg(us, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool} -> {Reg(Eg.Users.add(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us)), i, k) == True{} : Bool}, e => h2 => add.keep(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, k, (%Np.name.eq(j, i, e) : {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), _, k) == True{} : Bool}; con.here(j, k, us) : {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, k) == True{} : Bool})), e => h2 => add.here(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, h2))(h)

# another name than k stays
def without.keep(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: St.In(ks, x)) -> St.In(Eg.Names.without(ks, k), x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: {Bool.or(Sd.Name.is_eq(j, x), Eg.Names.has(rest, x)) == True{} : Bool} -> St.In(Eg.Names.without.if(b, j, Eg.Names.without(rest, k)), x), +e => By.bool.of(Sd.Name.is_eq(j, x), c => @h2: {Bool.or(c, Eg.Names.has(rest, x)) == True{} : Bool} -> St.In(Eg.Names.without.if(True{}, j, Eg.Names.without(rest, k)), x), +f => h2 => K.ft(St.In(Eg.Names.without(rest, k), x), Equal.trans(Bool, True{}, Sd.Name.is_eq(j, x), False{}, Equal.sym(Bool, Sd.Name.is_eq(j, x), True{}, f), (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Sd.Name.is_eq(_, x) == False{} : Bool}; n : {Sd.Name.is_eq(j, x) == False{} : Bool}))), +f => h2 => without.keep(rest, k, x, n, h2)), +e => By.bool.of(Sd.Name.is_eq(j, x), c => @h2: {Bool.or(c, Eg.Names.has(rest, x)) == True{} : Bool} -> St.In(Eg.Names.without.if(False{}, j, Eg.Names.without(rest, k)), x), +f => h2 => (%Equal.sym(Bool, Sd.Name.is_eq(j, x), True{}, f) : {Bool.or(_, Eg.Names.has(Eg.Names.without(rest, k), x)) == True{} : Bool}; {==}), +f => h2 => St.in.there(j, Eg.Names.without(rest, k), x, without.keep(rest, k, x, n, h2))))(h)

def drop.other(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.drop(js, k, us), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.other(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x, n, set.keep(j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, x, r => without.keep(Eg.Users.get(us, j), k, x, n, r), h))

def drop.miss(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +o: St.Out(js, i), h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.drop(js, k, us), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      drop.miss(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x, St.or.no.r(Sd.Name.is_eq(j, i), Eg.Names.has(rest, i), o),
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i), Eg.Users.get(us, i), set.other(j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, St.or.no.l(Sd.Name.is_eq(j, i), Eg.Names.has(rest, i), o))) : {Eg.Names.has(_, x) == True{} : Bool}; h : {Reg(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x) == True{} : Bool}))

# after a move, the def k is a user of each name of new
def move.here(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +go: St.Good(old), +gn: St.Good(new), +h: St.In(Eg.Picked.names(new), i),
  r: St.In(Eg.Picked.names(old), i) -> {Reg(us, i, k) == True{} : Bool}) -> {Reg(Eg.Users.move(old, new, k, us), i, k) == True{} : Bool}:
  By.bool.of(Eg.Picked.has(old, i), b => {Reg(Eg.Users.move(old, new, k, us), i, k) == True{} : Bool}, +e => add.keep(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k, drop.miss(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, k, St.others.out(Eg.Picked.names(old), new, i, Equal.trans(Bool, Eg.Picked.has(new, i), Eg.Names.has(Eg.Picked.names(new), i), True{}, St.picked.has(new, i, gn), h)), r(Equal.trans(Bool, Eg.Names.has(Eg.Picked.names(old), i), Eg.Picked.has(old, i), True{}, Equal.sym(Bool, Eg.Picked.has(old, i), Eg.Names.has(Eg.Picked.names(old), i), St.picked.has(old, i, go)), e)))), +e => add.here(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, St.others.in(Eg.Picked.names(new), old, i, e, h)))

# and the other defs are users as before
def move.other(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: {Reg(us, i, x) == True{} : Bool}) ->
  {Reg(Eg.Users.move(old, new, k, us), i, x) == True{} : Bool}:
  add.keep(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, x, drop.other(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, x, n, h))

# All users
# ---------

def all.keep(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      all.keep(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, St.adds.keep(Eg.Users.get(us, j), s, k, h))

# the users of a name of js are among all of them
def all.here(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), h: St.In(js, i), +r: {Reg(us, i, k) == True{} : Bool}) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool} -> St.In(Eg.Picked.names(Eg.Users.all(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s))), k), e => h2 => all.keep(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, St.adds.here(Eg.Users.get(us, j), s, k, g, (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Reg(us, _, k) == True{} : Bool}; r : {Reg(us, j, k) == True{} : Bool}))), e => h2 => all.here(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), i, k, St.adds.good(Eg.Users.get(us, j), s, g), h2, r))(h)

def look.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +h: {Reg(ws, i, x) == True{} : Bool}) -> {Reg(Eg.Lookers.add(js, k, ws), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      look.keep(rest, k, Eg.Lookers.if(Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Users.get(ws, j), k)), j, k, ws), i, x, By.bool(Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Users.get(ws, j), k)), b => {Reg(Eg.Lookers.if(b, j, k, ws), i, x) == True{} : Bool}, h, con.keep(j, k, ws, i, x, h)))

# i is the name k, or has k among its lookers
def Seen(ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  +j = i
  Bool.or(Sd.Name.is_eq(j, k), Reg(ws, j, k))

def seen.look(+js: List<&2, List<&2, Word(8n)>>, +m: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.add(js, m, ws), i, k) == True{} : Bool}:
  By.bool(Sd.Name.is_eq(i, k), b => @h2: {Bool.or(b, Reg(ws, i, k)) == True{} : Bool} -> {Bool.or(b, Reg(Eg.Lookers.add(js, m, ws), i, k)) == True{} : Bool}, h2 => {==}, h2 => look.keep(js, m, ws, i, k, h2))(h)

def look.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> {Seen(Eg.Lookers.add(js, k, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, i), b => @h2: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool} -> {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws)), i, k) == True{} : Bool}, e => h2 => (%Np.name.eq(j, i, e) : {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws)), _, k) == True{} : Bool}; seen.look(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws), j, k, By.bool.of(Seen(ws, j, k), b2 => {Seen(Eg.Lookers.if(b2, j, k, ws), j, k) == True{} : Bool}, e2 => e2, e2 => St.or.r(Sd.Name.is_eq(j, k), Reg(Eg.Users.set(j, Con{k, Eg.Users.get(ws, j)}, ws), j, k), con.here(j, k, ws))))), e => h2 => look.here(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws), i, h2))(h)

def looks.keep(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), i, k, seen.look(Eg.Prims.names(ds, j), j, ws, i, k, h))

# each def k of js is a looker of the names that its answer comes from
def looks.here(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, h: St.In(js, k), +p: St.In(Eg.Prims.names(ds, k), i)) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)), i, k) == True{} : Bool}, e => h2 => (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, _), _, ws)), i, k) == True{} : Bool}; looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, k), k, ws), i, k, look.here(Eg.Prims.names(ds, k), k, ws, i, p))), e => h2 => looks.here(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), k, i, h2, p))(h)
