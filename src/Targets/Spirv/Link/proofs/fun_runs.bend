# A run that ends well went well at each step
# ===========================================
#
# Runs says what a run of edits needs at each step: the name of a new function is new, and there are no more than n pieces.
# When the run ends with a store of n pieces at most, all this was so: a double name never goes away, and no piece does.

import Base
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/backend.bend as Be
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./callers.bend as Cl
import ./cells_row.bend as R
import ./first_row.bend as Fi
import ./first_slots.bend as S
import ./fun_steps.bend as Fu
import ./order.bend as Od
import ./pack_all.bend as Pk
import ./pieces_tree.bend as T
import ./first_moved.bend as M
import ./store_ops.bend as So
import ./store_steps.bend as Sp
import ./trace.bend as Tc

def Fs() -> Data:
  Od.Fns()

def Dn() -> Data:
  Rl.Relocation

# d is a store with at most n pieces
def Good(d: Dn(), +n: Nat) -> Data:
  match d:
    case Rl.Relocation.duplicate{}:
      {True{} == False{} : Bool}
    case Rl.Relocation{Rl.Store{_, _, _, count}, _}:
      {Nat.is_le(count, n) == True{} : Bool}

def good.low(d: Dn(), +n: Nat, h: Good(d, n)) -> Fu.Low(d, n):
  match d h:
    case Rl.Relocation.duplicate{} _:
      Unit{}
    case Rl.Relocation{Rl.Store{_, _, _, _}, _} e:
      e

def gone(-G: Type, h: {True{} == False{} : Bool}) -> G:
  K.ft(G, h)

# One step
# --------

def New(+b: Cd.Body, d: Dn()) -> Dn():
  Rl.Relocation.new(b, Fu.Ps(b), d)

# the first function of the name of x
def Find(d: Dn(), +k: S.Name()) -> Maybe<&2, Rl.Cell>:
  match d:
    case Rl.Relocation.duplicate{}:
      None{}
    case Rl.Relocation{s, _}:
      Rl.Store.find(s, k)

def Gone(+x: Cd.Body, +d: Dn()) -> Dn():
  Rl.Relocation.free(Find(d, Sp.Key(x)), True{}, d)

def Put(+x: Cd.Body, +b: Cd.Body, +d: Dn()) -> Dn():
  Rl.Relocation.put.at(Find(d, Sp.Key(x)), b, Fu.Ps(b), d)

def new.dup(+b: Cd.Body) -> {New(b, Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Dn()}:
  {==}

def write.count(+j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +n: Nat, h: Good(Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl, t, count, js), n)) -> {Nat.is_le(count, n) == True{} : Bool}:
  +c = Tc.Held(j, w, p, b)
  +x : Good(Fi.Store.at(Nm.Trie.set(Nat, Sp.Key(b), Some{j}, names), Tc.Added(b, j, cl), Rl.Table.set.u32(t, U32.from_nat(j), c), count, So.Changed(c, js)), n) = (%So.write.held(j, w, p, b, names, cl, t, count, js) : Good(_, n); h)
  x

def place.good(m: Maybe<&2, Rl.Cell>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +n: Nat, h: Good(Fu.Placed(m, b, names, cl, t, count, js), n)) -> {Nat.is_le(count, n) == True{} : Bool}:
  match m:
    case None{}:
      K.le.trans(count, Nat.add(count, Fu.Ps(b)), n, K.le.add(count, Fu.Ps(b)), Fu.low.end(b, names, cl, t, count, js, n, good.low(Fu.Placed(None{}, b, names, cl, t, count, js), n, h)))
    case Some{Rl.Cell{+j, +w, +p, +o}}:
      write.count(j, w, p, b, names, cl, t, count, T.Merge(js, Rl.Callers.get(cl, Sp.Key(b))), n, h)

def new.good.if(m: Maybe<&2, Nat>, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +n: Nat,
  h: Good(Ct.If(~Dn(), Maybe.is_none(&2, Nat, m), u => Fu.Placed(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js), u => Rl.Relocation.duplicate{}), n)) -> K.P2({m == None{} : Maybe<&2, Nat>}, {Nat.is_le(count, n) == True{} : Bool}):
  match m:
    case None{}:
      ({==}, place.good(Fu.Room(t, R.Size(b), Fu.Ps(b)), b, names, cl, t, count, js, n, h))
    case Some{+i}:
      gone(K.P2({Some{i} == None{} : Maybe<&2, Nat>}, {Nat.is_le(count, n) == True{} : Bool}), h)

def new.good(d: Dn(), +b: Cd.Body, +n: Nat, +h: Good(New(b, d), n)) -> K.P2(Fu.NoName(d, Sp.Key(b)), Good(d, n)):
  match d:
    case Rl.Relocation.duplicate{}:
      (h, h)
    case Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      new.good.if(Nm.Trie.get(Nat, Sp.Key(b), names), b, names, cl, t, count, js, n, h)

def count.clear(c: Maybe<&2, Rl.Cell>, removed: Bool, d: Dn(), +n: Nat, h: Good(Rl.Relocation.free(c, removed, d), n)) -> Good(d, n):
  match c d:
    case None{} _:
      h
    case Some{Rl.Cell{_, _, _, None{}}} _:
      h
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation.duplicate{}:
      h
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation{Rl.Store{_, _, _, _}, _}:
      h

def put.good.if(b0: Bool, +j: Nat, +w: Nat, +p: Nat, +b: Cd.Body, +names: R.Names(), +cl: Rl.Callers(), +cl1: Rl.Callers(), +t: Rl.Table(), +count: Nat, +js: Cl.Tr(), +o: Rl.Cell, +n: Nat,
  h: Good(Ct.If(~Dn(), b0, u => Rl.Relocation.write(j, w, p, b, Fu.Ps(b), names, cl1, t, count, js), u => New(b, Rl.Relocation.free(Some{o}, False{}, Fi.Store.at(names, cl, t, count, js)))), n)) -> {Nat.is_le(count, n) == True{} : Bool}:
  match b0:
    case True{}:
      write.count(j, w, p, b, names, cl1, t, count, js, n, h)
    case False{}:
      +d = Fi.Store.at(names, cl, t, count, js)
      +f = Rl.Relocation.free(Some{o}, False{}, d)
      count.clear(Some{o}, False{}, d, n, K.p2.snd(Fu.NoName(f, Sp.Key(b)), Good(f, n), new.good(f, b, n, h)))

def put.good(c: Maybe<&2, Rl.Cell>, +b: Cd.Body, d: Dn(), +n: Nat, h: Good(Rl.Relocation.put.at(c, b, Fu.Ps(b), d), n)) -> Good(d, n):
  match c d:
    case None{} +e:
      K.p2.snd(Fu.NoName(e, Sp.Key(b)), Good(e, n), new.good(e, b, n, h))
    case Some{Rl.Cell{_, _, _, None{}}} +e:
      K.p2.snd(Fu.NoName(e, Sp.Key(b)), Good(e, n), new.good(e, b, n, h))
    case Some{Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}} Rl.Relocation.duplicate{}:
      h
    case Some{Rl.Cell{+j, +w, +p, Some{Cd.Body{+f, +k, +m, +ws}}}} Rl.Relocation{Rl.Store{+names, +cl, +t, +count}, +js}:
      put.good.if(Nat.is_le(R.Size(b), w) && Nat.is_le(Fu.Ps(b), p), j, w, p, b, names, cl, Rl.Callers.drop(ws, j, cl), t, count, js, Rl.Cell{j, w, p, Some{Cd.Body{f, k, m, ws}}}, n, h)

# Lists
# -----

def drop.dup(xs: Fs()) -> {Rl.Relocation.drop(xs, Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Dn()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop.next(+x: Cd.Body, +xs: Fs(), d: Dn()) -> {Rl.Relocation.drop(Con{x, xs}, d) == Rl.Relocation.drop(xs, Gone(x, d)) : Dn()}:
  match d:
    case Rl.Relocation.duplicate{}:
      Equal.sym(Dn(), Rl.Relocation.drop(xs, Rl.Relocation.duplicate{}), Rl.Relocation.duplicate{}, drop.dup(xs))
    case Rl.Relocation{_, _}:
      {==}

def drop.nil(d: Dn()) -> {Rl.Relocation.drop(Nil{}, d) == d : Dn()}:
  match d:
    case Rl.Relocation.duplicate{}:
      {==}
    case Rl.Relocation{_, _}:
      {==}

def drop.good(xs: Fs(), +d: Dn(), +n: Nat, h: Good(Rl.Relocation.drop(xs, d), n)) -> Good(d, n):
  match xs:
    case Nil{}:
      %drop.nil(d) : Good(_, n)
      h
    case Con{+x, +rest}:
      count.clear(Find(d, Sp.Key(x)), True{}, d, n, drop.good(rest, Gone(x, d), n, (%drop.next(x, rest, d) : Good(_, n); h)))

def news.good(bs: Fs(), +d: Dn(), +n: Nat, h: Good(Rl.Relocation.news(bs, d), n)) -> Good(d, n):
  match bs:
    case Nil{}:
      h
    case Con{+b, +rest}:
      K.p2.snd(Fu.NoName(d, Sp.Key(b)), Good(d, n), new.good(d, b, n, news.good(rest, New(b, d), n, h)))

def Fn.of(b: Cd.Body) -> Nt.Fn:
  match b:
    case Cd.Body{f, _, _, _}:
      f

def Same(x: Cd.Body, b: Cd.Body) -> Bool:
  match x b:
    case Cd.Body{_, a, m, ws} Cd.Body{_, k, n, vs}:
      Rl.Words.same(ws, vs, U32.is_eq(m, n) && Nat.is_eq(a, k))

# the function b in the place of x, that has the same name
def Turn(+x: Cd.Body, +b: Cd.Body, +d: Dn()) -> Dn():
  Ct.If(~Dn(), Same(x, b), u => d, u => Put(x, b, d))

def if.dup(b: Bool) -> {Ct.If(~Dn(), b, u => Rl.Relocation.duplicate{}, u => Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Dn()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def replace.dup(xs: Fs(), ys: Fs()) -> {Rl.Relocation.replace(xs, ys, Rl.Relocation.duplicate{}) == Rl.Relocation.duplicate{} : Dn()}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{Cd.Body{_, _, _, _}, _} Nil{}:
      {==}
    case Con{Cd.Body{_, _, _, _}, _} Con{Cd.Body{_, _, _, _}, _}:
      {==}

def Next(+x: Cd.Body, +xs: Fs(), +b: Cd.Body, +ys: Fs(), +d: Dn()) -> Dn():
  Ct.If(~Dn(), Nt.Fn.is_eq(Fn.of(x), Fn.of(b)), u => Rl.Relocation.replace(xs, ys, Turn(x, b, d)), u => Rl.Relocation.news(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d)))

def replace.next(x: Cd.Body, +xs: Fs(), b: Cd.Body, +ys: Fs(), d: Dn()) -> {Rl.Relocation.replace(Con{x, xs}, Con{b, ys}, d) == Next(x, xs, b, ys, d) : Dn()}:
  match x b d:
    case Cd.Body{+f, +a, +m, +ws} Cd.Body{+g, +k, +n, +vs} Rl.Relocation.duplicate{}:
      +dup : Dn() = Rl.Relocation.duplicate{}
      +one : Cd.Body = Cd.Body{f, a, m, ws}
      +two : Cd.Body = Cd.Body{g, k, n, vs}
      %Equal.sym(Dn(), Turn(one, two, dup), dup, if.dup(Same(one, two))) : {dup == Ct.If(~Dn(), Nt.Fn.is_eq(f, g), u => Rl.Relocation.replace(xs, ys, _), u => Rl.Relocation.news(Con{two, ys}, dup)) : Dn()}
      %Equal.sym(Dn(), Rl.Relocation.replace(xs, ys, dup), dup, replace.dup(xs, ys)) : {dup == Ct.If(~Dn(), Nt.Fn.is_eq(f, g), u => _, u => Rl.Relocation.news(Con{two, ys}, dup)) : Dn()}
      %Equal.sym(Dn(), Rl.Relocation.news(Con{two, ys}, dup), dup, M.news.twice(Con{two, ys})) : {dup == Ct.If(~Dn(), Nt.Fn.is_eq(f, g), u => dup, u => _) : Dn()}
      Equal.sym(Dn(), Ct.If(~Dn(), Nt.Fn.is_eq(f, g), u => dup, u => dup), dup, if.dup(Nt.Fn.is_eq(f, g)))
    case Cd.Body{_, _, _, _} Cd.Body{_, _, _, _} Rl.Relocation{_, _}:
      {==}

def turn.if(c: Bool, +x: Cd.Body, +b: Cd.Body, +d: Dn(), +n: Nat, h: Good(Ct.If(~Dn(), c, u => d, u => Put(x, b, d)), n)) -> Good(d, n):
  match c:
    case True{}:
      h
    case False{}:
      put.good(Find(d, Sp.Key(x)), b, d, n, h)

def turn.good(+x: Cd.Body, +b: Cd.Body, +d: Dn(), +n: Nat, h: Good(Turn(x, b, d), n)) -> Good(d, n):
  turn.if(Same(x, b), x, b, d, n, h)

def next.if(c: Bool, +x: Cd.Body, +xs: Fs(), +b: Cd.Body, +ys: Fs(), +d: Dn(), +n: Nat, ih: Good(Rl.Relocation.replace(xs, ys, Turn(x, b, d)), n) -> Good(Turn(x, b, d), n),
  h: Good(Ct.If(~Dn(), c, u => Rl.Relocation.replace(xs, ys, Turn(x, b, d)), u => Rl.Relocation.news(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d))), n)) -> Good(d, n):
  match c:
    case True{}:
      turn.good(x, b, d, n, ih(h))
    case False{}:
      drop.good(Con{x, xs}, d, n, news.good(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d), n, h))

def nil.nil(d: Dn()) -> {Rl.Relocation.replace(Nil{}, Nil{}, d) == d : Dn()}:
  match d:
    case Rl.Relocation.duplicate{}:
      {==}
    case Rl.Relocation{_, _}:
      {==}

def nil.con(+b: Cd.Body, +ys: Fs(), d: Dn()) -> {Rl.Relocation.replace(Nil{}, Con{b, ys}, d) == Rl.Relocation.news(Con{b, ys}, d) : Dn()}:
  match d:
    case Rl.Relocation.duplicate{}:
      Equal.sym(Dn(), Rl.Relocation.news(Con{b, ys}, Rl.Relocation.duplicate{}), Rl.Relocation.duplicate{}, M.news.twice(Con{b, ys}))
    case Rl.Relocation{_, _}:
      {==}

def con.nil(x: Cd.Body, +xs: Fs(), d: Dn()) -> {Rl.Relocation.replace(Con{x, xs}, Nil{}, d) == Rl.Relocation.drop(Con{x, xs}, d) : Dn()}:
  match x d:
    case Cd.Body{_, _, _, _} Rl.Relocation.duplicate{}:
      {==}
    case Cd.Body{_, _, _, _} Rl.Relocation{_, _}:
      {==}

def replace.good(xs: Fs(), ys: Fs(), +d: Dn(), +n: Nat, h: Good(Rl.Relocation.replace(xs, ys, d), n)) -> Good(d, n):
  match xs ys:
    case Nil{} Nil{}:
      %nil.nil(d) : Good(_, n)
      h
    case Nil{} Con{+b, +rest}:
      news.good(Con{b, rest}, d, n, (%nil.con(b, rest, d) : Good(_, n); h))
    case Con{+x, +rest} Nil{}:
      drop.good(Con{x, rest}, d, n, (%con.nil(x, rest, d) : Good(_, n); h))
    case Con{+x, +us} Con{+b, +vs}:
      next.if(Nt.Fn.is_eq(Fn.of(x), Fn.of(b)), x, us, b, vs, d, n, a => replace.good(us, vs, Turn(x, b, d), n, a), (%replace.next(x, us, b, vs, d) : Good(_, n); h))

# What each step needs
# --------------------

def NewsGo(bs: Fs(), +d: Dn(), +n: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2(Fu.NoName(d, Sp.Key(b)), K.P2(Fu.Low(New(b, d), n), NewsGo(rest, New(b, d), n)))

def NextGo(c: Bool, +x: Cd.Body, +xs: Fs(), +b: Cd.Body, +ys: Fs(), +d: Dn(), +n: Nat, more: Data) -> Data:
  match c:
    case True{}:
      K.P2(Fu.Low(Turn(x, b, d), n), more)
    case False{}:
      NewsGo(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d), n)

def ReplaceGo(xs: Fs(), ys: Fs(), +d: Dn(), +n: Nat) -> Data:
  match xs ys:
    case Nil{} ys0:
      NewsGo(ys0, d, n)
    case Con{_, _} Nil{}:
      Unit
    case Con{+x, +us} Con{+b, +vs}:
      NextGo(Nt.Fn.is_eq(Fn.of(x), Fn.of(b)), x, us, b, vs, d, n, ReplaceGo(us, vs, Turn(x, b, d), n))

def news.go(bs: Fs(), +d: Dn(), +n: Nat, +h: Good(Rl.Relocation.news(bs, d), n)) -> NewsGo(bs, d, n):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +rest}:
      +g = news.good(rest, New(b, d), n, h)
      (K.p2.fst(Fu.NoName(d, Sp.Key(b)), Good(d, n), new.good(d, b, n, g)), (good.low(New(b, d), n, g), news.go(rest, New(b, d), n, h)))

def next.go(c: Bool, +x: Cd.Body, +xs: Fs(), +b: Cd.Body, +ys: Fs(), +d: Dn(), +n: Nat, ih: Good(Rl.Relocation.replace(xs, ys, Turn(x, b, d)), n) -> ReplaceGo(xs, ys, Turn(x, b, d), n),
  +h: Good(Ct.If(~Dn(), c, u => Rl.Relocation.replace(xs, ys, Turn(x, b, d)), u => Rl.Relocation.news(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d))), n)) -> NextGo(c, x, xs, b, ys, d, n, ReplaceGo(xs, ys, Turn(x, b, d), n)):
  match c:
    case True{}:
      (good.low(Turn(x, b, d), n, replace.good(xs, ys, Turn(x, b, d), n, h)), ih(h))
    case False{}:
      news.go(Con{b, ys}, Rl.Relocation.drop(Con{x, xs}, d), n, h)

def replace.go(xs: Fs(), ys: Fs(), +d: Dn(), +n: Nat, h: Good(Rl.Relocation.replace(xs, ys, d), n)) -> ReplaceGo(xs, ys, d, n):
  match xs ys:
    case Nil{} Nil{}:
      Unit{}
    case Nil{} Con{+b, +rest}:
      news.go(Con{b, rest}, d, n, (%nil.con(b, rest, d) : Good(_, n); h))
    case Con{+x, +rest} Nil{}:
      Unit{}
    case Con{+x, +us} Con{+b, +vs}:
      next.go(Nt.Fn.is_eq(Fn.of(x), Fn.of(b)), x, us, b, vs, d, n, a => replace.go(us, vs, Turn(x, b, d), n, a), (%replace.next(x, us, b, vs, d) : Good(_, n); h))

# Edits
# -----

def Es() -> Data:
  List<&2, Be.Edit<Fs()>>

def Swap(+o: Maybe<&2, Fs()>, +p: Maybe<&2, Fs()>, +d: Dn()) -> Dn():
  Rl.Relocation.replace(Pk.Of(o), Pk.Of(p), d)

def EditsGo(es: Es(), +d: Dn(), +n: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Be.Edit{_, +o, +p}, rest}:
      K.P2(ReplaceGo(Pk.Of(o), Pk.Of(p), d, n), EditsGo(rest, Swap(o, p, d), n))

def edits.good(es: Es(), +d: Dn(), +n: Nat, h: Good(Rl.Relocation.edits(es, d), n)) -> Good(d, n):
  match es:
    case Nil{}:
      h
    case Con{Be.Edit{_, +o, +p}, +rest}:
      replace.good(Pk.Of(o), Pk.Of(p), d, n, edits.good(rest, Swap(o, p, d), n, h))

# FACT: a run of edits that ends with a store of n pieces at most had all that its steps need
def edits.go(es: Es(), +d: Dn(), +n: Nat, +h: Good(Rl.Relocation.edits(es, d), n)) -> EditsGo(es, d, n):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{_, +o, +p}, +rest}:
      (replace.go(Pk.Of(o), Pk.Of(p), d, n, edits.good(rest, Swap(o, p, d), n, h)), edits.go(rest, Swap(o, p, d), n, h))
