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

# whether the def k is one of the users of j
def Reg(us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  Eg.Names.has(Eg.Users.get(us, j), k)

# Set
# ---

def list.get(ks: List<&2, List<&2, Word(8n)>>) -> {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Eg.Users.list(ks), Nil{}) == ks : List<&2, List<&2, Word(8n)>>}:
  match ks:
    case Nil{}:
      {==}
    case Con{head, tail}:
      {==}

def set.same(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> {Eg.Users.get(Eg.Users.set(j, ks, us), j) == ks : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, Eg.Users.set(j, ks, us)), Eg.Users.list(ks), Np.get.same(List<&2, List<&2, Word(8n)>>, j, Eg.Users.list(ks), us)) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == ks : List<&2, List<&2, Word(8n)>>}
  list.get(ks)

def set.other(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, i) == False{} : Bool}) ->
  {Eg.Users.get(Eg.Users.set(j, ks, us), i) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}:
  %Equal.sym(Maybe<&2, List<&2, List<&2, Word(8n)>>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, Eg.Users.set(j, ks, us)), Nm.Trie.get(List<&2, List<&2, Word(8n)>>, i, us),
    Np.get.other(List<&2, List<&2, Word(8n)>>, i, j, Eg.Users.list(ks), us, Np.name.sym(j, i, n))) :
    {Maybe.default(&2, List<&2, List<&2, Word(8n)>>, _, Nil{}) == Eg.Users.get(us, i) : List<&2, List<&2, Word(8n)>>}
  {==}

# a set at j with at least the users before keeps the user x of i
def set.keep.if(b: Bool, +j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool},
  k: {Reg(us, j, x) == True{} : Bool} -> {Eg.Names.has(ks, x) == True{} : Bool}, h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.set(j, ks, us), i, x) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, i, e) : {Reg(Eg.Users.set(j, ks, us), _, x) == True{} : Bool}
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, ks, us), j), ks, set.same(j, ks, us)) : {Eg.Names.has(_, x) == True{} : Bool}
      k((%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Reg(us, _, x) == True{} : Bool}; h : {Reg(us, j, x) == True{} : Bool}))
    case False{}:
      %Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, ks, us), i), Eg.Users.get(us, i), set.other(j, ks, us, i, e)) : {Eg.Names.has(_, x) == True{} : Bool}
      h

def set.keep(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>,
  k: {Reg(us, j, x) == True{} : Bool} -> {Eg.Names.has(ks, x) == True{} : Bool}, h: {Reg(us, i, x) == True{} : Bool}) -> {Reg(Eg.Users.set(j, ks, us), i, x) == True{} : Bool}:
  set.keep.if(Sd.Name.is_eq(j, i), j, ks, us, i, x, {==}, k, h)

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

def add.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool},
  next: St.In(rest, i) -> {Reg(Eg.Users.add(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us)), i, k) == True{} : Bool}) -> {Reg(Eg.Users.add(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      add.keep(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, k, (%Np.name.eq(j, i, e) : {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), _, k) == True{} : Bool}; con.here(j, k, us) : {Reg(Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, k) == True{} : Bool}))
    case False{}:
      next(h)

def add.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> {Reg(Eg.Users.add(js, k, us), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Reg(us, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      add.here.if(Sd.Name.is_eq(j, i), j, rest, k, us, i, {==}, h, x => add.here(rest, k, Eg.Users.set(j, Con{k, Eg.Users.get(us, j)}, us), i, x))

# Drop
# ----

def without.if(b: Bool, c: Bool, +j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, +f: {Sd.Name.is_eq(j, x) == c : Bool}, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: {Bool.or(c, Eg.Names.has(ks, x)) == True{} : Bool},
  next: St.In(ks, x) -> St.In(Eg.Names.without(ks, k), x)) -> St.In(Eg.Names.without.if(b, j, Eg.Names.without(ks, k)), x):
  match b c:
    case True{} True{}:
      K.ft(St.In(Eg.Names.without(ks, k), x), Equal.trans(Bool, True{}, Sd.Name.is_eq(j, x), False{}, Equal.sym(Bool, Sd.Name.is_eq(j, x), True{}, f), (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Sd.Name.is_eq(_, x) == False{} : Bool}; n : {Sd.Name.is_eq(j, x) == False{} : Bool})))
    case True{} False{}:
      next(h)
    case False{} True{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, x), True{}, f) : {Bool.or(_, Eg.Names.has(Eg.Names.without(ks, k), x)) == True{} : Bool}
      {==}
    case False{} False{}:
      St.in.there(j, Eg.Names.without(ks, k), x, next(h))

# another name than k stays
def without.keep(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: St.In(ks, x)) -> St.In(Eg.Names.without(ks, k), x):
  match ks:
    case Nil{}:
      h
    case Con{+j, +rest}:
      without.if(Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, x), j, rest, k, x, {==}, {==}, n, h, y => without.keep(rest, k, x, n, y))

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

# Move
# ----

def move.here.if(b: Bool, +old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +go: St.Good(old), +gn: St.Good(new), +h: St.In(Eg.Picked.names(new), i), +e: {Eg.Picked.has(old, i) == b : Bool},
  r: St.In(Eg.Picked.names(old), i) -> {Reg(us, i, k) == True{} : Bool}) -> {Reg(Eg.Users.move(old, new, k, us), i, k) == True{} : Bool}:
  match b:
    case True{}:
      add.keep(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, k,
        drop.miss(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, k,
          St.others.out(Eg.Picked.names(old), new, i, Equal.trans(Bool, Eg.Picked.has(new, i), Eg.Names.has(Eg.Picked.names(new), i), True{}, St.picked.has(new, i, gn), h)),
          r(Equal.trans(Bool, Eg.Names.has(Eg.Picked.names(old), i), Eg.Picked.has(old, i), True{}, Equal.sym(Bool, Eg.Picked.has(old, i), Eg.Names.has(Eg.Picked.names(old), i), St.picked.has(old, i, go)), e))))
    case False{}:
      add.here(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, St.others.in(Eg.Picked.names(new), old, i, e, h))

# after a move, the def k is a user of each name of new
def move.here(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +go: St.Good(old), +gn: St.Good(new), +h: St.In(Eg.Picked.names(new), i),
  r: St.In(Eg.Picked.names(old), i) -> {Reg(us, i, k) == True{} : Bool}) -> {Reg(Eg.Users.move(old, new, k, us), i, k) == True{} : Bool}:
  move.here.if(Eg.Picked.has(old, i), old, new, k, us, i, go, gn, h, {==}, r)

# and the other defs are users as before
def move.other(+old: Eg.Picked, +new: Eg.Picked, +k: List<&2, Word(8n)>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +n: {Sd.Name.is_eq(k, x) == False{} : Bool}, h: {Reg(us, i, x) == True{} : Bool}) ->
  {Reg(Eg.Users.move(old, new, k, us), i, x) == True{} : Bool}:
  add.keep(Eg.Picked.others(Eg.Picked.names(new), old), k, Eg.Users.drop(Eg.Picked.others(Eg.Picked.names(old), new), k, us), i, x, drop.other(Eg.Picked.others(Eg.Picked.names(old), new), k, us, i, x, n, h))

# All users
# ---------

def all.good(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +g: St.Good(s)) -> St.Good(Eg.Users.all(js, us, s)):
  match js:
    case Nil{}:
      g
    case Con{+j, +rest}:
      all.good(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), St.adds.good(Eg.Users.get(us, j), s, g))

def all.keep(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      all.keep(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, St.adds.keep(Eg.Users.get(us, j), s, k, h))

def all.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool},
  +r: {Reg(us, i, k) == True{} : Bool}, next: St.In(rest, i) -> St.In(Eg.Picked.names(Eg.Users.all(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s))), k)) -> St.In(Eg.Picked.names(Eg.Users.all(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s))), k):
  match b:
    case True{}:
      all.keep(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), k, St.adds.here(Eg.Users.get(us, j), s, k, g, (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {Reg(us, _, k) == True{} : Bool}; r : {Reg(us, j, k) == True{} : Bool})))
    case False{}:
      next(h)

# the users of a name of js are among all of them
def all.here(js: List<&2, List<&2, Word(8n)>>, +us: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), h: St.In(js, i), +r: {Reg(us, i, k) == True{} : Bool}) -> St.In(Eg.Picked.names(Eg.Users.all(js, us, s)), k):
  match js:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      all.here.if(Sd.Name.is_eq(j, i), j, rest, us, s, i, k, g, {==}, h, r, x => all.here(rest, us, Eg.Picked.adds(Eg.Users.get(us, j), s), i, k, St.adds.good(Eg.Users.get(us, j), s, g), x, r))

# Lookers
# -------

def look.keep.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {Reg(ws, i, x) == True{} : Bool}) -> {Reg(Eg.Lookers.if(b, j, k, ws), i, x) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      con.keep(j, k, ws, i, x, h)

def look.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {Reg(ws, i, x) == True{} : Bool}) -> {Reg(Eg.Lookers.add(js, k, ws), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      look.keep(rest, k, Eg.Lookers.if(Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Users.get(ws, j), k)), j, k, ws), i, x, look.keep.if(Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Users.get(ws, j), k)), j, k, ws, i, x, h))

# i is the name k, or has k among its lookers
def Seen(ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  +j = i
  Bool.or(Sd.Name.is_eq(j, k), Reg(ws, j, k))

def seen.keep.if(b: Bool, +vs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Bool.or(b, Reg(vs, i, k)) == True{} : Bool}, f: {Reg(vs, i, k) == True{} : Bool} -> {Reg(ws, i, k) == True{} : Bool}) -> {Bool.or(b, Reg(ws, i, k)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      f(h)

def seen.look(+js: List<&2, List<&2, Word(8n)>>, +m: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.add(js, m, ws), i, k) == True{} : Bool}:
  seen.keep.if(Sd.Name.is_eq(i, k), ws, Eg.Lookers.add(js, m, ws), i, k, h, x => look.keep(js, m, ws, i, k, x))

# the def k was added to the lookers of j, unless it is there or is j
def look.now(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, e: {Seen(ws, j, k) == b : Bool}) -> {Seen(Eg.Lookers.if(b, j, k, ws), j, k) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      St.or.r(Sd.Name.is_eq(j, k), Reg(Eg.Users.set(j, Con{k, Eg.Users.get(ws, j)}, ws), j, k), con.here(j, k, ws))

def look.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool},
  next: St.In(rest, i) -> {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws)), i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, i, e) : {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws)), _, k) == True{} : Bool}
      seen.look(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws), j, k, look.now(Seen(ws, j, k), j, k, ws, {==}))
    case False{}:
      next(h)

def look.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, h: St.In(js, i)) -> {Seen(Eg.Lookers.add(js, k, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      look.here.if(Sd.Name.is_eq(j, i), j, rest, k, ws, i, {==}, h, x => look.here(rest, k, Eg.Lookers.if(Seen(ws, j, k), j, k, ws), i, x))

def looks.keep(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), i, k, seen.look(Eg.Prims.names(ds, j), j, ws, i, k, h))

def looks.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
  +p: St.In(Eg.Prims.names(ds, k), i), next: St.In(rest, k) -> {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)), i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, _), _, ws)), i, k) == True{} : Bool}
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, k), k, ws), i, k, look.here(Eg.Prims.names(ds, k), k, ws, i, p))
    case False{}:
      next(h)

# each def k of js is a looker of the names that its answer comes from
def looks.here(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, h: St.In(js, k), +p: St.In(Eg.Prims.names(ds, k), i)) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      looks.here.if(Sd.Name.is_eq(j, k), j, rest, ds, ws, k, i, {==}, h, p, x => looks.here(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), k, i, x, p))
