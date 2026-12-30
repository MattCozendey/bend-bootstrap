# The engine: the users of a name
# ===============================

import Base
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/proofs/kit.bend as K
import ../core.bend as Eg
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
      drop.miss(rest, k, Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x, Bo.or.f.r(Sd.Name.is_eq(j, i), Eg.Names.has(rest, i), o),
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Eg.Users.get(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i), Eg.Users.get(us, i), set.other(j, Eg.Names.without(Eg.Users.get(us, j), k), us, i, Bo.or.f.l(Sd.Name.is_eq(j, i), Eg.Names.has(rest, i), o))) : {Eg.Names.has(_, x) == True{} : Bool}; h : {Reg(Eg.Users.set(j, Eg.Names.without(Eg.Users.get(us, j), k), us), i, x) == True{} : Bool}))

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

# whether the def k is one of the lookers of j
def LookReg(ws: Nm.Trie<Eg.Picked>, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  Eg.Names.has(Eg.Picked.names(Eg.Lookers.get(ws, j)), k)

def Good.may(m: Maybe<&2, Eg.Picked>) -> Data:
  match m:
    case Some{p}:
      St.Good(p)
    case None{}:
      Unit

def Looks.good(ws: Nm.Trie<Eg.Picked>) -> Data:
  match ws:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, _, v, lo, hi}:
      K.P2(Good.may(v), K.P2(Looks.good(lo), Looks.good(hi)))

def looks.good.empty() -> Looks.good(Nm.Trie.empty{}):
  Unit{}

def good.find.if(has: Bool, zero: Bool, -v: Maybe<&2, Eg.Picked>, -lo: Maybe<&2, Eg.Picked>, -hi: Maybe<&2, Eg.Picked>,
  ev: Good.may(v), el: Good.may(lo), eh: Good.may(hi)) -> Good.may(Nm.Find.if(Eg.Picked, has, zero, v, u => lo, u => hi)):
  match has zero:
    case True{} _:
      ev
    case False{} True{}:
      el
    case False{} False{}:
      eh

def good.find(t: Nm.Trie<Eg.Picked>, +b: U32, +h: U32, +j: List<&2, Word(8n)>, e: Looks.good(t)) -> Good.may(Nm.Trie.find(Eg.Picked, t, b, h, j)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +l, +v, +lo, +hi}:
      (ev, r) = e
      (el, eh) = r
      good.find.if(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), v, Nm.Trie.find(Eg.Picked, lo, U32.shr(b), h, j), Nm.Trie.find(Eg.Picked, hi, U32.shr(b), h, j), ev,
        good.find(lo, U32.shr(b), h, j, el), good.find(hi, U32.shr(b), h, j, eh))

def good.may.get(m: Maybe<&2, Eg.Picked>, e: Good.may(m)) -> St.Good(Maybe.default(&2, Eg.Picked, m, Eg.Picked.empty())):
  match m:
    case Some{p}:
      e
    case None{}:
      St.good.empty()

def good.get(+t: Nm.Trie<Eg.Picked>, +j: List<&2, Word(8n)>, e: Looks.good(t)) -> St.Good(Eg.Lookers.get(t, j)):
  good.may.get(Nm.Trie.get(Eg.Picked, j, t), Np.to.get(Eg.Picked, m => Good.may(m), j, t, good.find(t, Nm.Name.hash(j), Nm.Name.hash(j), j, e)))

def good.put.if(has: Bool, zero: Bool, -i: U32, -l: List<&2, Word(8n)>, -u: Maybe<&2, Eg.Picked>, -v: Maybe<&2, Eg.Picked>,
  -lo: Nm.Trie<Eg.Picked>, -hi: Nm.Trie<Eg.Picked>, -lo2: Nm.Trie<Eg.Picked>, -hi2: Nm.Trie<Eg.Picked>,
  eu: Good.may(u), ev: Good.may(v), el: Looks.good(lo), eh: Looks.good(hi), el2: Looks.good(lo2), eh2: Looks.good(hi2)) ->
  Looks.good(Nm.Put.if(Eg.Picked, has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, lo2, hi}, x => Nm.Trie.node{i, l, u, lo, hi2})):
  match has zero:
    case True{} _:
      (ev, (el, eh))
    case False{} True{}:
      (eu, (el2, eh))
    case False{} False{}:
      (eu, (el, eh2))

def good.put(t: Nm.Trie<Eg.Picked>, +b: U32, +h: U32, +j: List<&2, Word(8n)>, +v: Maybe<&2, Eg.Picked>, +ev: Good.may(v), e: Looks.good(t)) -> Looks.good(Nm.Trie.put(Eg.Picked, t, b, h, j, v)):
  match t:
    case Nm.Trie.empty{}:
      (ev, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      (eu, +r) = e
      +el = K.p2.fst(Looks.good(lo), Looks.good(hi), r)
      +eh = K.p2.snd(Looks.good(lo), Looks.good(hi), r)
      good.put.if(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), i, l, u, v, lo, hi, Nm.Trie.put(Eg.Picked, lo, U32.shr(b), h, j, v), Nm.Trie.put(Eg.Picked, hi, U32.shr(b), h, j, v), eu, ev, el, eh,
        good.put(lo, U32.shr(b), h, j, v, ev, el), good.put(hi, U32.shr(b), h, j, v, ev, eh))

def good.set(+t: Nm.Trie<Eg.Picked>, +j: List<&2, Word(8n)>, +v: Maybe<&2, Eg.Picked>, +ev: Good.may(v), e: Looks.good(t)) -> Looks.good(Nm.Trie.set(Eg.Picked, j, v, t)):
  good.put(t, Nm.Name.hash(j), Nm.Name.hash(j), j, v, ev, e)

def look.get.same(+j: List<&2, Word(8n)>, +p: Eg.Picked, +ws: Nm.Trie<Eg.Picked>) -> {Eg.Lookers.get(Nm.Trie.set(Eg.Picked, j, Some{p}, ws), j) == p : Eg.Picked}:
  %Equal.sym(Maybe<&2, Eg.Picked>, Nm.Trie.get(Eg.Picked, j, Nm.Trie.set(Eg.Picked, j, Some{p}, ws)), Some{p}, Np.get.same(Eg.Picked, j, Some{p}, ws)) :
    {Maybe.default(&2, Eg.Picked, _, Eg.Picked.empty()) == p : Eg.Picked}
  {==}

def look.get.other(+j: List<&2, Word(8n)>, +p: Eg.Picked, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, n: {Sd.Name.is_eq(j, i) == False{} : Bool}) ->
  {Eg.Lookers.get(Nm.Trie.set(Eg.Picked, j, Some{p}, ws), i) == Eg.Lookers.get(ws, i) : Eg.Picked}:
  %Equal.sym(Maybe<&2, Eg.Picked>, Nm.Trie.get(Eg.Picked, i, Nm.Trie.set(Eg.Picked, j, Some{p}, ws)), Nm.Trie.get(Eg.Picked, i, ws),
    Np.get.other(Eg.Picked, i, j, Some{p}, ws, Np.name.sym(j, i, n))) :
    {Maybe.default(&2, Eg.Picked, _, Eg.Picked.empty()) == Eg.Lookers.get(ws, i) : Eg.Picked}
  {==}

def look.good.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws)) -> Looks.good(Eg.Lookers.if(b, j, k, ws)):
  match b:
    case True{}:
      g
    case False{}:
      good.set(ws, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, St.add.good(k, Eg.Lookers.get(ws, j), good.get(ws, j, g)), g)

def look.good.add(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws)) -> Looks.good(Eg.Lookers.add(js, k, ws)):
  match js:
    case Nil{}:
      g
    case Con{+j, +rest}:
      look.good.add(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws), look.good.if(Sd.Name.is_eq(j, k), j, k, ws, g))

def looks.good.adds(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws)) -> Looks.good(Eg.Lookers.adds(js, ds, ws)):
  match js:
    case Nil{}:
      g
    case Con{+j, +rest}:
      looks.good.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), look.good.add(Eg.Prims.names(ds, j), j, ws, g))

def look.all.keep(js: List<&2, List<&2, Word(8n)>>, +ws: Nm.Trie<Eg.Picked>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: St.In(Eg.Picked.names(s), k)) -> St.In(Eg.Picked.names(Eg.Lookers.all(js, ws, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      look.all.keep(rest, ws, Eg.Picked.adds(Eg.Picked.names(Eg.Lookers.get(ws, j)), s), k, St.adds.keep(Eg.Picked.names(Eg.Lookers.get(ws, j)), s, k, h))

def look.all.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ws: Nm.Trie<Eg.Picked>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool},
  +r: {LookReg(ws, i, k) == True{} : Bool}, next: St.In(rest, i) -> St.In(Eg.Picked.names(Eg.Lookers.all(rest, ws, Eg.Picked.adds(Eg.Picked.names(Eg.Lookers.get(ws, j)), s))), k)) -> St.In(Eg.Picked.names(Eg.Lookers.all(rest, ws, Eg.Picked.adds(Eg.Picked.names(Eg.Lookers.get(ws, j)), s))), k):
  match b:
    case True{}:
      look.all.keep(rest, ws, Eg.Picked.adds(Eg.Picked.names(Eg.Lookers.get(ws, j)), s), k, St.adds.here(Eg.Picked.names(Eg.Lookers.get(ws, j)), s, k, g, (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {LookReg(ws, _, k) == True{} : Bool}; r : {LookReg(ws, j, k) == True{} : Bool})))
    case False{}:
      next(h)

def look.all.here(js: List<&2, List<&2, Word(8n)>>, +ws: Nm.Trie<Eg.Picked>, +s: Eg.Picked, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +g: St.Good(s), h: St.In(js, i), +r: {LookReg(ws, i, k) == True{} : Bool}) -> St.In(Eg.Picked.names(Eg.Lookers.all(js, ws, s)), k):
  match js:
    case Nil{}:
      K.ff(St.In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      look.all.here.if(Sd.Name.is_eq(j, i), j, rest, ws, s, i, k, g, {==}, h, r, x => look.all.here(rest, ws, Eg.Picked.adds(Eg.Picked.names(Eg.Lookers.get(ws, j)), s), i, k, St.adds.good(Eg.Picked.names(Eg.Lookers.get(ws, j)), s, g), x, r))

def look.set.keep.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {LookReg(ws, i, x) == True{} : Bool}) ->
  {LookReg(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), i, x) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, i, e) : {LookReg(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), _, x) == True{} : Bool}
      %Equal.sym(Eg.Picked, Eg.Lookers.get(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), j), Eg.Picked.add(k, Eg.Lookers.get(ws, j)), look.get.same(j, Eg.Picked.add(k, Eg.Lookers.get(ws, j)), ws)) : {Eg.Names.has(Eg.Picked.names(_), x) == True{} : Bool}
      St.add.keep(k, Eg.Lookers.get(ws, j), x, (%Equal.sym(List<&2, Word(8n)>, j, i, Np.name.eq(j, i, e)) : {LookReg(ws, _, x) == True{} : Bool}; h : {LookReg(ws, j, x) == True{} : Bool}))
    case False{}:
      %Equal.sym(Eg.Picked, Eg.Lookers.get(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), i), Eg.Lookers.get(ws, i), look.get.other(j, Eg.Picked.add(k, Eg.Lookers.get(ws, j)), ws, i, e)) : {Eg.Names.has(Eg.Picked.names(_), x) == True{} : Bool}
      h

def look.keep.if(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {LookReg(ws, i, x) == True{} : Bool}) -> {LookReg(Eg.Lookers.if(b, j, k, ws), i, x) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      look.set.keep.if(Sd.Name.is_eq(j, i), j, k, ws, i, x, {==}, h)

def look.keep(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +x: List<&2, Word(8n)>, h: {LookReg(ws, i, x) == True{} : Bool}) -> {LookReg(Eg.Lookers.add(js, k, ws), i, x) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      look.keep(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws), i, x, look.keep.if(Sd.Name.is_eq(j, k), j, k, ws, i, x, h))

# i is the name k, or has k among its lookers
def Seen(ws: Nm.Trie<Eg.Picked>, i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>) -> Bool:
  +j = i
  Bool.or(Sd.Name.is_eq(j, k), LookReg(ws, j, k))

def seen.keep.if(b: Bool, +vs: Nm.Trie<Eg.Picked>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Bool.or(b, LookReg(vs, i, k)) == True{} : Bool}, f: {LookReg(vs, i, k) == True{} : Bool} -> {LookReg(ws, i, k) == True{} : Bool}) -> {Bool.or(b, LookReg(ws, i, k)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      f(h)

def seen.look(+js: List<&2, List<&2, Word(8n)>>, +m: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.add(js, m, ws), i, k) == True{} : Bool}:
  seen.keep.if(Sd.Name.is_eq(i, k), ws, Eg.Lookers.add(js, m, ws), i, k, h, x => look.keep(js, m, ws, i, k, x))

def look.set.here(+j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws)) ->
  {LookReg(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), j, k) == True{} : Bool}:
  %Equal.sym(Eg.Picked, Eg.Lookers.get(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), j), Eg.Picked.add(k, Eg.Lookers.get(ws, j)), look.get.same(j, Eg.Picked.add(k, Eg.Lookers.get(ws, j)), ws)) : {Eg.Names.has(Eg.Picked.names(_), k) == True{} : Bool}
  St.add.here(k, Eg.Lookers.get(ws, j), good.get(ws, j, g))

# the def k was added to the lookers of j, unless it is j
def look.now(b: Bool, +j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws), e: {Sd.Name.is_eq(j, k) == b : Bool}) -> {Seen(Eg.Lookers.if(b, j, k, ws), j, k) == True{} : Bool}:
  match b:
    case True{}:
      Bo.or.l(Sd.Name.is_eq(j, k), LookReg(ws, j, k), e)
    case False{}:
      Bo.or.r(Sd.Name.is_eq(j, k), LookReg(Nm.Trie.set(Eg.Picked, j, Some{Eg.Picked.add(k, Eg.Lookers.get(ws, j))}, ws), j, k), look.set.here(j, k, ws, g))

def look.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws), +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, i) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, i)) == True{} : Bool},
  next: St.In(rest, i) -> {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws)), i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, i, e) : {Seen(Eg.Lookers.add(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws)), _, k) == True{} : Bool}
      seen.look(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws), j, k, look.now(Sd.Name.is_eq(j, k), j, k, ws, g, {==}))
    case False{}:
      next(h)

def look.here(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws), +i: List<&2, Word(8n)>, h: St.In(js, i)) -> {Seen(Eg.Lookers.add(js, k, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      look.here.if(Sd.Name.is_eq(j, i), j, rest, k, ws, g, i, {==}, h, x => look.here(rest, k, Eg.Lookers.if(Sd.Name.is_eq(j, k), j, k, ws), look.good.if(Sd.Name.is_eq(j, k), j, k, ws, g), i, x))

def looks.keep(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<Eg.Picked>, +i: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, h: {Seen(ws, i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), i, k, seen.look(Eg.Prims.names(ds, j), j, ws, i, k, h))

def looks.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws), +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
  +p: St.In(Eg.Prims.names(ds, k), i), next: St.In(rest, k) -> {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)), i, k) == True{} : Bool}) -> {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws)), i, k) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Seen(Eg.Lookers.adds(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, _), _, ws)), i, k) == True{} : Bool}
      looks.keep(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, k), k, ws), i, k, look.here(Eg.Prims.names(ds, k), k, ws, g, i, p))
    case False{}:
      next(h)

# each def k of js is a looker of the names that its answer comes from
def looks.here(js: List<&2, List<&2, Word(8n)>>, +ds: Nm.Trie<Bk.Def>, +ws: Nm.Trie<Eg.Picked>, +g: Looks.good(ws), +k: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, h: St.In(js, k), +p: St.In(Eg.Prims.names(ds, k), i)) -> {Seen(Eg.Lookers.adds(js, ds, ws), i, k) == True{} : Bool}:
  match js:
    case Nil{}:
      K.ff({Seen(ws, i, k) == True{} : Bool}, h)
    case Con{+j, +rest}:
      looks.here.if(Sd.Name.is_eq(j, k), j, rest, ds, ws, g, k, i, {==}, h, p, x => looks.here(rest, ds, Eg.Lookers.add(Eg.Prims.names(ds, j), j, ws), look.good.add(Eg.Prims.names(ds, j), j, ws, g), k, i, x, p))
