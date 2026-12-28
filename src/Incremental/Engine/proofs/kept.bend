# The engine: the answers of our solver that are kept
# ===================================================
#
# An answer that is kept is what the solver says of its small book. So a question that is asked with the kept answers gets
# the answer that it gets without them, and what is kept after it is right again.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Build/proofs/kit.bend as K
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Solver/Core/shelf.bend as Sh
import ../../../Solver/Core/small.bend as Sb
import ../impl.bend as Eg
import ../../../Book/Same/impl.bend as Se
import ./same.bend as Sm
import ../../../Book/Same/proof.bend as Ps
import ./found_gets.bend as Fg

def Names() -> Data:
  List<&2, List<&2, Word(8n)>>

def Asks() -> Data:
  List<&2, Eg.Ask>

# Right answers
# -------------

# k: the work that a question may take
def Right(k: U32, a: Eg.Ask) -> Data:
  match a:
    case Eg.Ask{js, ds, ok}:
      {Fx.Small.is_found(k, js, ds) == ok : Bool}

def Rights(+k: U32, xs: Asks()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(Right(k, a), Rights(k, rest))

def Rights.may(k: U32, m: Maybe<&2, Asks()>) -> Data:
  match m:
    case Some{xs}:
      Rights(k, xs)
    case None{}:
      Unit

def Every(+k: U32, t: Nm.Trie<Asks()>) -> Data:
  match t:
    case Nm.Trie.empty{}:
      Unit
    case Nm.Trie.node{_, _, v, lo, hi}:
      K.P2(Rights.may(k, v), K.P2(Every(k, lo), Every(k, hi)))

def find.if(has: Bool, zero: Bool, -k: U32, -v: Maybe<&2, Asks()>, -lo: Maybe<&2, Asks()>, -hi: Maybe<&2, Asks()>, ev: Rights.may(k, v), el: Rights.may(k, lo), eh: Rights.may(k, hi)) -> Rights.may(k, Nm.Find.if(Asks(), has, zero, v, u => lo, u => hi)):
  match has zero:
    case True{} _:
      ev
    case False{} True{}:
      el
    case False{} False{}:
      eh

def every.find(t: Nm.Trie<Asks()>, +k: U32, +b: U32, +h: U32, +j: List<&2, Word(8n)>, e: Every(k, t)) -> Rights.may(k, Nm.Trie.find(Asks(), t, b, h, j)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +l, +v, +lo, +hi}:
      (ev, r) = e
      (el, eh) = r
      find.if(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), k, v, Nm.Trie.find(Asks(), lo, U32.shr(b), h, j), Nm.Trie.find(Asks(), hi, U32.shr(b), h, j), ev, every.find(lo, k, U32.shr(b), h, j, el), every.find(hi, k, U32.shr(b), h, j, eh))

def every.get(+t: Nm.Trie<Asks()>, +k: U32, +j: List<&2, Word(8n)>, e: Every(k, t)) -> Rights.may(k, Nm.Trie.get(Asks(), j, t)):
  Np.to.get(Asks(), m => Rights.may(k, m), j, t, every.find(t, k, Nm.Name.hash(j), Nm.Name.hash(j), j, e))

def put.if(has: Bool, zero: Bool, -k: U32, -i: U32, -l: List<&2, Word(8n)>, -u: Maybe<&2, Asks()>, -v: Maybe<&2, Asks()>, -lo: Nm.Trie<Asks()>, -hi: Nm.Trie<Asks()>, -lo2: Nm.Trie<Asks()>, -hi2: Nm.Trie<Asks()>,
  eu: Rights.may(k, u), ev: Rights.may(k, v), el: Every(k, lo), eh: Every(k, hi), el2: Every(k, lo2), eh2: Every(k, hi2)) ->
  Every(k, Nm.Put.if(Asks(), has, zero, x => Nm.Trie.node{i, l, v, lo, hi}, x => Nm.Trie.node{i, l, u, lo2, hi}, x => Nm.Trie.node{i, l, u, lo, hi2})):
  match has zero:
    case True{} _:
      (ev, (el, eh))
    case False{} True{}:
      (eu, (el2, eh))
    case False{} False{}:
      (eu, (el, eh2))

def every.put(t: Nm.Trie<Asks()>, +k: U32, +b: U32, +h: U32, +j: List<&2, Word(8n)>, +v: Maybe<&2, Asks()>, +ev: Rights.may(k, v), e: Every(k, t)) -> Every(k, Nm.Trie.put(Asks(), t, b, h, j, v)):
  match t:
    case Nm.Trie.empty{}:
      (ev, (Unit{}, Unit{}))
    case Nm.Trie.node{+i, +l, +u, +lo, +hi}:
      (eu, +r) = e
      +el = K.p2.fst(Every(k, lo), Every(k, hi), r)
      +eh = K.p2.snd(Every(k, lo), Every(k, hi), r)
      put.if(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b), k, i, l, u, v, lo, hi, Nm.Trie.put(Asks(), lo, U32.shr(b), h, j, v), Nm.Trie.put(Asks(), hi, U32.shr(b), h, j, v), eu, ev, el, eh,
        every.put(lo, k, U32.shr(b), h, j, v, ev, el), every.put(hi, k, U32.shr(b), h, j, v, ev, eh))

def every.set(+t: Nm.Trie<Asks()>, +k: U32, +j: List<&2, Word(8n)>, +v: Maybe<&2, Asks()>, +ev: Rights.may(k, v), e: Every(k, t)) -> Every(k, Nm.Trie.set(Asks(), j, v, t)):
  every.put(t, k, Nm.Name.hash(j), Nm.Name.hash(j), j, v, ev, e)

# An answer that is found
# -----------------------

def then.l(a: Bool, -b: Unit -> Bool, h: {Fx.And.then(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def then.r(a: Bool, -b: Unit -> Bool, h: {Fx.And.then(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b(Unit{}) == True{} : Bool}, h)

def Some.or(d: Bk.Def, m: Maybe<&2, Bk.Def>) -> Bk.Def:
  match m:
    case Some{e}:
      e
    case None{}:
      d

def defs.eq(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>, +h: {Eg.Defs.same(ds, es) == True{} : Bool}) -> {ds == es : List<&2, Bk.Def>}:
  match ds es:
    case Nil{} Nil{}:
      {==}
    case Con{+d, +r} Con{+e, +s}:
      +a = Eg.Def.same(Some{d}, Some{e})
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, m => Some.or(d, m), Some{d}, Some{e}, Sm.defs.eq(Some{d}, Some{e}, then.l(a, u => Eg.Defs.same(r, s), h))) : {Con{d, r} == Con{_, s} : List<&2, Bk.Def>}
      %defs.eq(r, s, then.r(a, u => Eg.Defs.same(r, s), h)) : {Con{d, r} == Con{d, _} : List<&2, Bk.Def>}
      {==}
    case Nil{} Con{e, s}:
      K.ff({Nil{} == Con{e, s} : List<&2, Bk.Def>}, h)
    case Con{d, r} Nil{}:
      K.ff({Con{d, r} == Nil{} : List<&2, Bk.Def>}, h)

def Got(k: U32, js: Names(), ds: List<&2, Bk.Def>, m: Maybe<&2, Bool>) -> Data:
  match m:
    case Some{ok}:
      {Fx.Small.is_found(k, js, ds) == ok : Bool}
    case None{}:
      Unit

def got.if(b: Bool, +k: U32, +js: Names(), +ds: List<&2, Bk.Def>, +ks: Names(), +es: List<&2, Bk.Def>, +ok: Bool, -m: Maybe<&2, Bool>, +e: {Fx.And.then(Se.Names.same(ks, js), u => Eg.Defs.same(es, ds)) == b : Bool},
  h: {Fx.Small.is_found(k, ks, es) == ok : Bool}, next: Got(k, js, ds, m)) -> Got(k, js, ds, Eg.Asks.if(b, ok, u => m)):
  match b:
    case True{}:
      %Ps.names.eq(ks, js, then.l(Se.Names.same(ks, js), u => Eg.Defs.same(es, ds), e)) : {Fx.Small.is_found(k, _, ds) == ok : Bool}
      %defs.eq(es, ds, then.r(Se.Names.same(ks, js), u => Eg.Defs.same(es, ds), e)) : {Fx.Small.is_found(k, ks, _) == ok : Bool}
      h
    case False{}:
      next

def got.find(xs: Asks(), +k: U32, +js: Names(), +ds: List<&2, Bk.Def>, r: Rights(k, xs)) -> Got(k, js, ds, Eg.Asks.find(xs, js, ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Eg.Ask{+ks, +es, +ok}, +rest}:
      (h, s) = r
      got.if(Fx.And.then(Se.Names.same(ks, js), u => Eg.Defs.same(es, ds)), k, js, ds, ks, es, ok, Eg.Asks.find(rest, js, ds), {==}, h, got.find(rest, k, js, ds, s))

# the answer that the solver gives now
def Now(+k: U32, +js: Names(), +ds: List<&2, Bk.Def>) -> Eg.Ask:
  Eg.Ask{js, ds, Fx.Small.is_found(k, js, ds)}

def ask.done(m: Maybe<&2, Bool>, +k: U32, +js: Names(), +ds: List<&2, Bk.Def>, g: Got(k, js, ds, m)) -> {Eg.Ask.done(m, k, js, ds) == Now(k, js, ds) : Eg.Ask}:
  match m:
    case Some{+ok}:
      %g : {Eg.Ask{js, ds, _} == Now(k, js, ds) : Eg.Ask}
      {==}
    case None{}:
      {==}

# A group
# -------

def Need.book(need: Fx.Need, x: Sh.Shelf) -> List<&2, Bk.Def>:
  match need:
    case Fx.Need{ks, real, _}:
      Sb.Small.book(ks, real, x)

def need.ask(need: Fx.Need, +k: U32, +x: Sh.Shelf, +js: Names(), +xs: Asks(), r: Rights(k, xs)) -> {Eg.Need.ask(k, x, js, need, xs) == Eg.Ask{js, Need.book(need, x), Fx.Need.is_found(k, x, js, need)} : Eg.Ask}:
  match need:
    case Fx.Need{+ks, +real, _}:
      +ds = Sb.Small.book(ks, real, x)
      ask.done(Eg.Asks.find(xs, js, ds), k, js, ds, got.find(xs, k, js, ds, r))

def need.right(need: Fx.Need, +k: U32, +x: Sh.Shelf, +js: Names()) -> {Fx.Small.is_found(k, js, Need.book(need, x)) == Fx.Need.is_found(k, x, js, need) : Bool}:
  match need:
    case Fx.Need{_, _, _}:
      {==}

def Group.Ok(+xs: Asks(), k: U32, v: Bool) -> Data:
  K.P2({Eg.Asks.ok(xs) == v : Bool}, Rights(k, xs))

def ask.then(a: Bool, +k: U32, +js: Names(), +ds: List<&2, Bk.Def>, +done: Asks(), -next: Asks() -> Asks(), -v: Bool, h: {Fx.Small.is_found(k, js, ds) == a : Bool}, d: Rights(k, done),
  g: Rights(k, Con{Eg.Ask{js, ds, False{}}, done}) -> Group.Ok(next(Con{Eg.Ask{js, ds, False{}}, done}), k, v)) -> Group.Ok(Eg.Ask.then(Eg.Ask{js, ds, a}, done, next), k, Fx.Or.else(a, u => v)):
  match a:
    case True{}:
      ({==}, (h, d))
    case False{}:
      g((h, d))

def widths.ask(ws: List<&2, Fx.Width>, +k: U32, +x: Sh.Shelf, +js: Names(), +ls: Fx.Links, +xs: Asks(), +r: Rights(k, xs), +done: Asks(), o: {Eg.Asks.ok(done) == False{} : Bool}, d: Rights(k, done)) ->
  Group.Ok(Eg.Widths.ask(ws, k, x, js, ls, xs, done), k, Fx.Widths.are_found(ws, k, x, js, ls)):
  match ws:
    case Nil{}:
      (o, d)
    case Con{+w, +rest}:
      +n = Fx.Need.group(js, ls, w)
      +ds = Need.book(n, x)
      %Equal.sym(Eg.Ask, Eg.Need.ask(k, x, js, n, xs), Eg.Ask{js, ds, Fx.Need.is_found(k, x, js, n)}, need.ask(n, k, x, js, xs, r)) :
        Group.Ok(Eg.Ask.then(_, done, y => Eg.Widths.ask(rest, k, x, js, ls, xs, y)), k, Fx.Widths.are_found(Con{w, rest}, k, x, js, ls))
      ask.then(Fx.Need.is_found(k, x, js, n), k, js, ds, done, y => Eg.Widths.ask(rest, k, x, js, ls, xs, y), Fx.Widths.are_found(rest, k, x, js, ls), need.right(n, k, x, js), d,
        e => widths.ask(rest, k, x, js, ls, xs, r, Con{Eg.Ask{js, ds, False{}}, done}, {==}, e))

def group.ask(+k: U32, +x: Sh.Shelf, +js: Names(), +ls: Fx.Links, +xs: Asks(), +r: Rights(k, xs)) -> Group.Ok(Eg.Group.ask(k, x, js, ls, xs), k, Fx.Group.is_found(k, x, js, ls)):
  widths.ask(Fx.Widths.for(js), k, x, js, ls, xs, r, Nil{}, {==}, Unit{})

# All groups
# ----------

def Told.Ok(r: Eg.Told, k: U32, v: Bool) -> Data:
  match r:
    case Eg.Told{ok, t}:
      K.P2({ok == v : Bool}, Every(k, t))

def told.then(b: Bool, -v: Bool, e: {b == v : Bool}, -k: U32, -t: Nm.Trie<Asks()>, et: Every(k, t), -next: Nm.Trie<Asks()> -> Eg.Told, -w: Bool, h: Told.Ok(next(t), k, w)) -> Told.Ok(Eg.Told.then(b, t, next), k, Fx.And.then(v, u => w)):
  match b:
    case True{}:
      %e : Told.Ok(next(t), k, Fx.And.then(_, u => w))
      h
    case False{}:
      %e : Told.Ok(Eg.Told{False{}, t}, k, Fx.And.then(_, u => w))
      ({==}, et)

def list.right(m: Maybe<&2, Asks()>, -k: U32, r: Rights.may(k, m)) -> Rights(k, Eg.Asks.list(m)):
  match m:
    case Some{_}:
      r
    case None{}:
      Unit{}

def groups.put(+js: Names(), +k: U32, +x: Sh.Shelf, +ls: Fx.Links, +t: Nm.Trie<Asks()>, +e: Every(k, t), +rest: List<&2, Fx.Group>, +xs: Asks(), g: Group.Ok(xs, k, Fx.Group.is_found(k, x, js, ls)),
  h: Every(k, Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t)) -> Told.Ok(Eg.Groups.ask(rest, k, x, ls, Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t)), k, Fx.Groups.are_found(k, rest, x, ls))) ->
  Told.Ok(Eg.Told.then(Eg.Asks.ok(xs), Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t), u => Eg.Groups.ask(rest, k, x, ls, u)), k, Fx.And.then(Fx.Group.is_found(k, x, js, ls), u => Fx.Groups.are_found(k, rest, x, ls))):
  (o, r) = g
  +t2 = Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t)
  +e2 = every.set(t, k, Eg.Names.first(js), Some{xs}, r, e)
  told.then(Eg.Asks.ok(xs), Fx.Group.is_found(k, x, js, ls), o, k, t2, e2, u => Eg.Groups.ask(rest, k, x, ls, u), Fx.Groups.are_found(k, rest, x, ls), h(e2))

def groups.ask(gs: List<&2, Fx.Group>, +k: U32, +x: Sh.Shelf, +ls: Fx.Links, +t: Nm.Trie<Asks()>, +e: Every(k, t)) -> Told.Ok(Eg.Groups.ask(gs, k, x, ls, t), k, Fx.Groups.are_found(k, gs, x, ls)):
  match gs:
    case Nil{}:
      ({==}, e)
    case Con{Fx.Group{_, +js}, +rest}:
      +j = Eg.Names.first(js)
      +m = Nm.Trie.get(Asks(), j, t)
      +xs = Eg.Group.ask(k, x, js, ls, Eg.Asks.list(m))
      groups.put(js, k, x, ls, t, e, rest, xs, group.ask(k, x, js, ls, Eg.Asks.list(m), list.right(m, k, every.get(t, k, j, e))), e2 => groups.ask(rest, k, x, ls, Nm.Trie.set(Asks(), j, Some{xs}, t), e2))

def question.ask(q: Maybe<&2, Fx.Question>, +k: U32, +t: Nm.Trie<Asks()>, +e: Every(k, t)) -> Told.Ok(Eg.Question.ask(q, k, t), k, Fx.Question.is_found(k, q)):
  match q:
    case Some{Fx.Question{+ds, +ls}}:
      +n = Fx.Defs.are_new(ds, Nm.Trie.empty{})
      told.then(n, n, {==}, k, t, e, u => Eg.Groups.ask(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), ls, u), Fx.Groups.are_found(k, Fx.Groups.of(ds), Fx.Defs.shelf(ds), ls), groups.ask(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), ls, t, e))
    case None{}:
      ({==}, e)

# What is kept
# ------------

# ls: the links of the defs t, when a question was asked
def Links.Ok(on: Bool, +ls: Fg.Links(), t: Fg.Defs()) -> Data:
  match on:
    case True{}:
      Fg.Alike(Fx.Link, ls, Fx.Trie.links(t))
    case False{}:
      Unit

def Kept.Ok(ke: Eg.Kept, t: Fg.Defs()) -> Data:
  match ke:
    case Eg.Kept{on, k, ls, asks}:
      K.P2(Links.Ok(on, ls, t), Every(k, asks))

# the answer a for the defs t, and what is kept for them
def Answer.Ok(+a: Eg.Answer, +t: Fg.Defs(), v: Bool) -> Data:
  K.P2({Eg.Answer.fd(a) == v : Bool}, Kept.Ok(Eg.Answer.kept(a), t))

def asks.if(b: Bool, +j: U32, +k: U32, -t: Nm.Trie<Asks()>, e: {U32.is_eq(j, k) == b : Bool}, h: Every(j, t)) -> Every(k, Eg.Kept.asks.if(b, t)):
  match b:
    case True{}:
      %Q.eq.of(j, k, e) : Every(_, t)
      h
    case False{}:
      Unit{}

def kept.asks(ke: Eg.Kept, +k: U32, -t: Fg.Defs(), h: Kept.Ok(ke, t)) -> Every(k, Eg.Kept.asks(ke, k)):
  match ke:
    case Eg.Kept{_, +j, _, +t}:
      (_, e) = h
      asks.if(U32.is_eq(j, k), j, k, t, {==}, e)

def told.answer(r: Eg.Told, +w1: Bool, -w2: Bool, ew: {w1 == w2 : Bool}, -k: U32, -ls: Fg.Links(), +t: Fg.Defs(), -v1: Bool, -v2: Bool, ev: {v1 == v2 : Bool}, a: Fg.Alike(Fx.Link, ls, Fx.Trie.links(t)), h: Told.Ok(r, k, v1)) -> Answer.Ok(Eg.Told.answer(r, w1, k, ls), t, Bool.and(v2, w2)):
  match r:
    case Eg.Told{+ok, _}:
      (o, evs) = h
      +eo = Equal.trans(Bool, ok, v1, v2, o, ev)
      ((%eo : {Bool.and(ok, w1) == Bool.and(_, w2) : Bool}; %ew : {Bool.and(ok, w1) == Bool.and(ok, _) : Bool}; {==}), (a, evs))

# FACT: a question with the kept answers gets the answer that it gets without them, and what is kept after it is right
def kept.move(n: Nat, +js: Names(), +t: Fg.Defs(), +ke: Eg.Kept, -u: Fg.Defs(), +a: Fg.Alike(Fx.Link, Eg.Kept.links(ke, js, t), Fx.Trie.links(t)), h: Kept.Ok(ke, u)) -> Answer.Ok(Eg.Kept.move(n, js, t, ke), t, Bool.and(Fx.Found.if(n, x => t), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))))):
  match n:
    case 0n:
      ({==}, (Unit{}, Unit{}))
    case 1n++p:
      +k = U32.from_nat(1n+p)
      +ls = Eg.Kept.links(ke, js, t)
      +as = Eg.Kept.asks(ke, k)
      +q = Fx.Links.question(ls)
      told.answer(Eg.Question.ask(q, k, as), Fx.Question.whole(q), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))), Fg.links.whole(ls, Fx.Trie.links(t), a), k, ls, t, Fx.Question.is_found(k, q), Fx.Question.is_found(k, Fx.Links.question(Fx.Trie.links(t))), Fg.links.found(k, ls, Fx.Trie.links(t), a), a,
        question.ask(q, k, as, kept.asks(ke, k, u, h)))
