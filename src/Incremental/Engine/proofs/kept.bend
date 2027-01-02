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
import ../../../Shared/proofs/numop.bend as Q
import ../../../Solver/Core/shelf.bend as Sh
import ../../../Solver/Core/small.bend as Sb
import ../impl.bend as Eg
import ../../../Book/Same/impl.bend as Se
import ./same.bend as Sm
import ../../../Book/Same/proof.bend as Ps
import ./found_gets.bend as Fg
import ../../../Shared/proofs/split.bend as By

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

def every.find(t: Nm.Trie<Asks()>, +k: U32, +b: U32, +h: U32, +j: List<&2, Word(8n)>, e: Every(k, t)) -> Rights.may(k, Nm.Trie.find(Asks(), t, b, h, j)):
  match t:
    case Nm.Trie.empty{}:
      Unit{}
    case Nm.Trie.node{+i, +l, +v, +lo, +hi}:
      (ev, r) = e
      (el, eh) = r
      {\{True: _ => ev; \{False: \{True: every.find(lo, k, U32.shr(b), h, j, el); \{False: every.find(hi, k, U32.shr(b), h, j, eh); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> Rights.may(k, Nm.Find.if(Asks(), has2, zero2, v, u => Nm.Trie.find(Asks(), lo, U32.shr(b), h, j), u => Nm.Trie.find(Asks(), hi, U32.shr(b), h, j)))}(Nm.Node.has(i, l, h, j), Nm.Bit.is_zero(b))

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

def defs.eq(ds: List<&2, Bk.Def>, es: List<&2, Bk.Def>, +h: {Eg.Defs.same(ds, es) == True{} : Bool}) -> {ds == es : List<&2, Bk.Def>}:
  match ds es:
    case Nil{} Nil{}:
      {==}
    case Con{+d, +r} Con{+e, +s}:
      +a = Eg.Def.same(Some{d}, Some{e})
      %Equal.cong(Maybe<&2, Bk.Def>, Bk.Def, m => By.maybe(Bk.Def, m, m2 => Bk.Def, d, e2 => e2), Some{d}, Some{e}, Sm.defs.eq(Some{d}, Some{e}, then.l(a, u => Eg.Defs.same(r, s), h))) : {ds == Con{_, s} : List<&2, Bk.Def>}
      %defs.eq(r, s, then.r(a, u => Eg.Defs.same(r, s), h)) : {ds == Con{d, _} : List<&2, Bk.Def>}
      {==}
    case Nil{} Con{_, _}:
      K.ff({ds == es : List<&2, Bk.Def>}, h)
    case Con{_, _} Nil{}:
      K.ff({ds == es : List<&2, Bk.Def>}, h)

def Got(k: U32, js: Names(), ds: List<&2, Bk.Def>, m: Maybe<&2, Bool>) -> Data:
  match m:
    case Some{ok}:
      {Fx.Small.is_found(k, js, ds) == ok : Bool}
    case None{}:
      Unit

def got.find(xs: Asks(), +k: U32, +js: Names(), +ds: List<&2, Bk.Def>, r: Rights(k, xs)) -> Got(k, js, ds, Eg.Asks.find(xs, js, ds)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Eg.Ask{+ks, +es, +ok}, +rest}:
      (h, s) = r
      By.bool.of(Fx.And.then(Se.Names.same(ks, js), u => Eg.Defs.same(es, ds)), b => Got(k, js, ds, Eg.Asks.if(b, ok, u2 => Eg.Asks.find(rest, js, ds))), +e => (%Ps.names.eq(ks, js, then.l(Se.Names.same(ks, js), u2 => Eg.Defs.same(es, ds), e)) : {Fx.Small.is_found(k, _, ds) == ok : Bool}; %defs.eq(es, ds, then.r(Se.Names.same(ks, js), u2 => Eg.Defs.same(es, ds), e)) : {Fx.Small.is_found(k, ks, _) == ok : Bool}; h), +e => got.find(rest, k, js, ds, s))

# the answer that the solver gives now
def Now(+k: U32, +js: Names(), +ds: List<&2, Bk.Def>) -> Eg.Ask:
  Eg.Ask{js, ds, Fx.Small.is_found(k, js, ds)}

# A group
# -------

def Need.book(need: Fx.Need, x: Sh.Shelf) -> List<&2, Bk.Def>:
  match need:
    case Fx.Need{ks, real, _}:
      Sb.Small.book(ks, real, x)

def Group.Ok(+xs: Asks(), k: U32, v: Bool) -> Data:
  K.P2({Eg.Asks.ok(xs) == v : Bool}, Rights(k, xs))

def widths.ask(ws: List<&2, Fx.Width>, +k: U32, +x: Sh.Shelf, +js: Names(), +ls: Fx.Links, +xs: Asks(), +r: Rights(k, xs), +done: Asks(), o: {Eg.Asks.ok(done) == False{} : Bool}, +d: Rights(k, done)) ->
  Group.Ok(Eg.Widths.ask(ws, k, x, js, ls, xs, done), k, Fx.Widths.are_found(ws, k, x, js, ls)):
  match ws:
    case Nil{}:
      (o, d)
    case Con{+w, +rest}:
      +n = Fx.Need.group(js, ls, w)
      +ds = Need.book(n, x)
      %Equal.sym(Eg.Ask, Eg.Need.ask(k, x, js, n, xs), Eg.Ask{js, ds, Fx.Need.is_found(k, x, js, n)}, {\{Fx.Need: +ks => +real => _ => (+ds2 = Sb.Small.book(ks, real, x); By.maybe(Bool, Eg.Asks.find(xs, js, ds2), m => @g: Got(k, js, ds2, m) -> {Eg.Ask.done(m, k, js, ds2) == Now(k, js, ds2) : Eg.Ask}, g => {==}, _ => g => (%g : {Eg.Ask{js, ds2, _} == Now(k, js, ds2) : Eg.Ask}; {==}))(got.find(xs, k, js, ds2, r))); \{}} : @need2: Fx.Need -> {Eg.Need.ask(k, x, js, need2, xs) == Eg.Ask{js, Need.book(need2, x), Fx.Need.is_found(k, x, js, need2)} : Eg.Ask}}(n)) :
        Group.Ok(Eg.Ask.then(_, done, y => Eg.Widths.ask(rest, k, x, js, ls, xs, y)), k, Fx.Widths.are_found(ws, k, x, js, ls))
      By.bool(Fx.Need.is_found(k, x, js, n), a => @h: {Fx.Small.is_found(k, js, ds) == a : Bool} -> Group.Ok(Eg.Ask.then(Eg.Ask{js, ds, a}, done, y => Eg.Widths.ask(rest, k, x, js, ls, xs, y)), k, Fx.Or.else(a, u => Fx.Widths.are_found(rest, k, x, js, ls))), h => ({==}, (h, d)), h => widths.ask(rest, k, x, js, ls, xs, r, Con{Eg.Ask{js, ds, False{}}, done}, {==}, (h, d)))({\{Fx.Need: _ => _ => _ => {==}; \{}} : @need3: Fx.Need -> {Fx.Small.is_found(k, js, Need.book(need3, x)) == Fx.Need.is_found(k, x, js, need3) : Bool}}(n))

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
      %e : Told.Ok(Eg.Told{b, t}, k, Fx.And.then(_, u => w))
      ({==}, et)

def groups.ask(gs: List<&2, Fx.Group>, +k: U32, +x: Sh.Shelf, +ls: Fx.Links, +t: Nm.Trie<Asks()>, +e: Every(k, t)) -> Told.Ok(Eg.Groups.ask(gs, k, x, ls, t), k, Fx.Groups.are_found(k, gs, x, ls)):
  match gs:
    case Nil{}:
      ({==}, e)
    case Con{Fx.Group{_, +js}, +rest}:
      +j = Eg.Names.first(js)
      +m = Nm.Trie.get(Asks(), j, t)
      +xs = Eg.Group.ask(k, x, js, ls, Eg.Asks.list(m))
      {\{Tuple: o => r2 => (+t2 = Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t); +e22 = every.put(t, k, Nm.Name.hash(Eg.Names.first(js)), Nm.Name.hash(Eg.Names.first(js)), Eg.Names.first(js), Some{xs}, r2, e); told.then(Eg.Asks.ok(xs), Fx.Group.is_found(k, x, js, ls), o, k, t2, e22, u => Eg.Groups.ask(rest, k, x, ls, u), Fx.Groups.are_found(k, rest, x, ls), groups.ask(rest, k, x, ls, Nm.Trie.set(Asks(), j, Some{xs}, t), e22))); \{}} : @g2: Group.Ok(xs, k, Fx.Group.is_found(k, x, js, ls)) -> Told.Ok(Eg.Told.then(Eg.Asks.ok(xs), Nm.Trie.set(Asks(), Eg.Names.first(js), Some{xs}, t), u2 => Eg.Groups.ask(rest, k, x, ls, u2)), k, Fx.And.then(Fx.Group.is_found(k, x, js, ls), u2 => Fx.Groups.are_found(k, rest, x, ls)))}(widths.ask(Fx.Widths.for(js), k, x, js, ls, Eg.Asks.list(m), By.maybe(Asks(), m, m2 => @r: Rights.may(k, m2) -> Rights(k, Eg.Asks.list(m2)), r => Unit{}, _ => r => r)(Np.to.get(Asks(), m3 => Rights.may(k, m3), j, t, every.find(t, k, Nm.Name.hash(j), Nm.Name.hash(j), j, e))), Nil{}, {==}, Unit{}))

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

def kept.asks(ke: Eg.Kept, +k: U32, -t: Fg.Defs(), h: Kept.Ok(ke, t)) -> Every(k, Eg.Kept.asks(ke, k)):
  match ke:
    case Eg.Kept{_, +j, _, +t}:
      (_, e) = h
      By.bool.of(U32.is_eq(j, k), b => Every(k, Eg.Kept.asks.if(b, t)), e2 => (%Q.eq.of(j, k, e2) : Every(_, t); e), e2 => Unit{})

# FACT: a question with the kept answers gets the answer that it gets without them, and what is kept after it is right
def kept.move(n: Nat, +js: Names(), +t: Fg.Defs(), +ke: Eg.Kept, -u: Fg.Defs(), +a: Fg.Alike(Fx.Link, Eg.Kept.links(ke, js, t), Fx.Trie.links(t)), +h: Kept.Ok(ke, u)) -> Answer.Ok(Eg.Kept.move(n, js, t, ke), t, Bool.and(Fx.Found.if(n, x => t), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))))):
  match n:
    case 0n:
      ({==}, (Unit{}, Unit{}))
    case 1n++p:
      +k = U32.from_nat(1n+p)
      +ls = Eg.Kept.links(ke, js, t)
      +as = Eg.Kept.asks(ke, k)
      +q = Fx.Links.question(ls)
      {\{Eg.Told: +ok => _ => \{Tuple: o => evs => (+eo = Equal.trans(Bool, ok, Fx.Question.is_found(k, q), Fx.Question.is_found(k, Fx.Links.question(Fx.Trie.links(t))), o, Fg.links.found(k, ls, Fx.Trie.links(t), a)); ((%eo : {Bool.and(ok, Fx.Question.whole(q)) == Bool.and(_, Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t)))) : Bool}; %Fg.links.whole(ls, Fx.Trie.links(t), a) : {Bool.and(ok, Fx.Question.whole(q)) == Bool.and(ok, _) : Bool}; {==}), (a, evs))); \{}}; \{}} : @r2: Eg.Told -> @h2: Told.Ok(r2, k, Fx.Question.is_found(k, q)) -> Answer.Ok(Eg.Told.answer(r2, Fx.Question.whole(q), k, ls), t, Bool.and(Fx.Question.is_found(k, Fx.Links.question(Fx.Trie.links(t))), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t)))))}(Eg.Question.ask(q, k, as), {\{Some: \{Fx.Question: +ds => +ls2 => (+n2 = Fx.Defs.are_new(ds, Nm.Trie.empty{}); told.then(n2, n2, {==}, k, as, kept.asks(ke, k, u, h), u2 => Eg.Groups.ask(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), ls2, u2), Fx.Groups.are_found(k, Fx.Groups.of(ds), Fx.Defs.shelf(ds), ls2), groups.ask(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), ls2, as, kept.asks(ke, k, u, h)))); \{}}; \{None: ({==}, kept.asks(ke, k, u, h)); \{}}} : @q2: Maybe<&2, Fx.Question> -> Told.Ok(Eg.Question.ask(q2, k, as), k, Fx.Question.is_found(k, q2))}(q))
