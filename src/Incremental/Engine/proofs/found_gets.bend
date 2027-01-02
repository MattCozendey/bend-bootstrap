# The engine: what our solver says of a map of defs
# =================================================
#
# Facts reads the links of the defs by name only. So two maps that give the same link for each name have the same answer.
# Alike says this of the names that one of them has, which is Data.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Facts/impl.bend as Fx
import ../../../Compiler/Facts/proofs/links.bend as Li
import ../../../Solver/Core/shelf.bend as Sh
import ../../../Solver/Core/small.bend as Sb
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ./sets.bend as St
import ./tables.bend as Tb
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

def Defs() -> Data:
  Nm.Trie<Bk.Def>

def Links() -> Data:
  Nm.Trie<Fx.Link>

# the names of both maps
def Names(-V: Data, t: Nm.Trie<V>, u: Nm.Trie<V>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Trie.names(V, t, Eg.Trie.names(V, u, Nil{}))

def Alike(-V: Data, +t: Nm.Trie<V>, +u: Nm.Trie<V>) -> Data:
  K.Same(V, Names(V, t, u), t, u)

def same.con(-V: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<V>, +u: Nm.Trie<V>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))),
  x: {Nm.Trie.get(V, j, t) == Nm.Trie.get(V, j, u) : Maybe<&2, V>}, next: St.In(rest, k) -> {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}) ->
  {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Nm.Trie.get(V, _, t) == Nm.Trie.get(V, _, u) : Maybe<&2, V>}
      x
    case False{}:
      next(i)

def same.in(-V: Data, ks: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<V>, +u: Nm.Trie<V>, +k: List<&2, Word(8n)>, i: St.In(ks, k), a: K.Same(V, ks, t, u)) -> {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}:
  match ks:
    case Nil{}:
      K1.ff({Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}, i)
    case Con{+j, +rest}:
      (x, y) = a
      same.con(V, Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, x, h => same.in(V, rest, t, u, k, h, y))

# FACT: maps that are alike give the same def for each name
def alike.at(-V: Data, +t: Nm.Trie<V>, +u: Nm.Trie<V>, a: Alike(V, t, u), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}:
  By.bool.of(Sd.Names.has(Names(V, t, u), k), b => {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}, +e => same.in(V, Names(V, t, u), t, u, k, e, a), +e => (%Equal.sym(Maybe<&2, V>, Nm.Trie.get(V, k, u), None{}, Tb.trie.none(V, u, Nil{}, k, Tb.trie.after(V, t, Eg.Trie.names(V, u, Nil{}), k, e))) : {Nm.Trie.get(V, k, t) == _ : Maybe<&2, V>}; Tb.trie.none(V, t, Eg.Trie.names(V, u, Nil{}), k, e)))

# The walk
# --------

def At(l: Links(), k: List<&2, Word(8n)>) -> Maybe<&2, Fx.Link>:
  Nm.Trie.get(Fx.Link, k, l)

def go.same(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +w: Fx.Walk, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.go(n, ks, l, w) == Fx.Links.go(n, ks, m, w) : Fx.Walk}:
  match n ks:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++p Con{+k, +rest}:
      +s = Fx.Stop.if(Fx.Walk.seen(w, k), k, l)
      +v = Fx.Stop.leave(s, Fx.Links.go(p, Fx.Stop.runs(s), l, Fx.Stop.enter(s, k, w)))
      %By.bool(Fx.Walk.seen(w, k), b => {Fx.Stop.if(b, k, l) == Fx.Stop.if(b, k, m) : Fx.Stop}, {==}, (%alike.at(Fx.Link, l, m, a, k) : {Fx.Stop.of(At(l, k)) == Fx.Stop.of(_) : Fx.Stop}; {==})) :
        {Fx.Links.go(1n+p, rest, l, v) == Fx.Links.go(1n+p, rest, m, Fx.Stop.leave(_, Fx.Links.go(p, Fx.Stop.runs(_), m, Fx.Stop.enter(_, k, w)))) : Fx.Walk}
      %go.same(p, Fx.Stop.runs(s), l, m, Fx.Stop.enter(s, k, w), a) :
        {Fx.Links.go(1n+p, rest, l, v) == Fx.Links.go(1n+p, rest, m, Fx.Stop.leave(s, _)) : Fx.Walk}
      go.same(1n+p, rest, l, m, v, a)

def rounds.same(c: Nat, +n: Nat, +l: Links(), +m: Links(), w: Fx.Walk, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.rounds(c, n, l, w) == Fx.Links.rounds(c, n, m, w) : Fx.Walk}:
  match c w:
    case _ Fx.Walk{_, _, Nil{}, _}:
      {==}
    case 0n Fx.Walk{_, _, Con{_, _}, _}:
      {==}
    case 1n++d Fx.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      +t1 = Fx.Links.go(n, Con{k, ks}, l, Fx.Walk{seen, out, Nil{}, ok})
      %go.same(n, Con{k, ks}, l, m, Fx.Walk{seen, out, Nil{}, ok}, a) :
        {Fx.Links.rounds(d, n, l, t1) == Fx.Links.rounds(d, n, m, _) : Fx.Walk}
      rounds.same(d, n, l, m, t1, a)

# The links that are put in
# -------------------------

def set.at(b: Bool, +j: List<&2, Word(8n)>, +x: Maybe<&2, Fx.Link>, +l: Links(), +m: Links(), +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {At(l, k) == At(m, k) : Maybe<&2, Fx.Link>}) ->
  {At(Nm.Trie.set(Fx.Link, j, x, l), k) == At(Nm.Trie.set(Fx.Link, j, x, m), k) : Maybe<&2, Fx.Link>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {At(Nm.Trie.set(Fx.Link, j, x, l), _) == At(Nm.Trie.set(Fx.Link, j, x, m), _) : Maybe<&2, Fx.Link>}
      %Equal.sym(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, m), j), x, Np.get.same(Fx.Link, j, x, m)) : {At(Nm.Trie.set(Fx.Link, j, x, l), j) == _ : Maybe<&2, Fx.Link>}
      Np.get.same(Fx.Link, j, x, l)
    case False{}:
      +n = Np.name.sym(j, k, e)
      %Equal.sym(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, m), k), At(m, k), Np.get.other(Fx.Link, k, j, x, m, n)) : {At(Nm.Trie.set(Fx.Link, j, x, l), k) == _ : Maybe<&2, Fx.Link>}
      %h : {At(Nm.Trie.set(Fx.Link, j, x, l), k) == _ : Maybe<&2, Fx.Link>}
      Np.get.other(Fx.Link, k, j, x, l, n)

def put.at(ds: List<&2, Bk.Def>, +l: Links(), +m: Links(), +k: List<&2, Word(8n)>, h: {At(l, k) == At(m, k) : Maybe<&2, Fx.Link>}) -> {At(Fx.Links.put(ds, l), k) == At(Fx.Links.put(ds, m), k) : Maybe<&2, Fx.Link>}:
  match ds:
    case Nil{}:
      h
    case Con{+d, +rest}:
      set.at(Sd.Name.is_eq(Fx.Def.name(d), k), Fx.Def.name(d), Some{Fx.Link.of(d)}, Fx.Links.put(rest, l), Fx.Links.put(rest, m), k, {==}, put.at(rest, l, m, k, h))

def put.all(ks: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m)) -> K.Same(Fx.Link, ks, Fx.Links.put(ds, l), Fx.Links.put(ds, m)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{put.at(ds, l, m, k, alike.at(Fx.Link, l, m, a, k)), put.all(rest, ds, l, m, a)}

# What a group needs
# ------------------

def types.same(js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +s: Nm.Trie<Bool>, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.types(js, Fx.Links{l, n}, s) == Fx.Links.types(js, Fx.Links{m, n}, s) : Nm.Trie<Bool>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +z = Sb.Names.all(Fx.Link.types(At(l, k)), Fx.Links.types(rest, Fx.Links{l, n}, s))
      %alike.at(Fx.Link, l, m, a, k) : {z == Sb.Names.all(Fx.Link.types(_), Fx.Links.types(rest, Fx.Links{m, n}, s)) : Nm.Trie<Bool>}
      %types.same(rest, l, m, n, s, a) : {z == Sb.Names.all(Fx.Link.types(At(l, k)), _) : Nm.Trie<Bool>}
      {==}

def near.same(js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +s: Nm.Trie<Bool>, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.near(js, Fx.Links{l, n}, s) == Fx.Links.near(js, Fx.Links{m, n}, s) : Nm.Trie<Bool>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +ks = Fx.Link.refs(At(l, k))
      +y = Fx.Links.near(rest, Fx.Links{l, n}, s)
      +z = Fx.Links.types(ks, Fx.Links{l, n}, y)
      %alike.at(Fx.Link, l, m, a, k) : {z == Fx.Links.types(Fx.Link.refs(_), Fx.Links{m, n}, Fx.Links.near(rest, Fx.Links{m, n}, s)) : Nm.Trie<Bool>}
      %near.same(rest, l, m, n, s, a) : {z == Fx.Links.types(ks, Fx.Links{m, n}, _) : Nm.Trie<Bool>}
      types.same(ks, l, m, n, y, a)

def told.same(js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +s: Nm.Trie<Bool>, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.told(js, Fx.Links{l, n}, s) == Fx.Links.told(js, Fx.Links{m, n}, s) : Nm.Trie<Bool>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +z = Sb.Names.all(Fx.Link.told(At(l, k)), Fx.Links.told(rest, Fx.Links{l, n}, s))
      %alike.at(Fx.Link, l, m, a, k) : {z == Sb.Names.all(Fx.Link.told(_), Fx.Links.told(rest, Fx.Links{m, n}, s)) : Nm.Trie<Bool>}
      %told.same(rest, l, m, n, s, a) : {z == Sb.Names.all(Fx.Link.told(At(l, k)), _) : Nm.Trie<Bool>}
      {==}

def labels.same(js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Links.labels(js, Fx.Links{l, n}) == Fx.Links.labels(js, Fx.Links{m, n}) : Nm.Trie<Bool>}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +g = At(l, k)
      +y = Fx.Links.labels(rest, Fx.Links{l, n})
      +z = Sb.Names.all(Fx.Link.own(g), Fx.Links.told(Con{k, Fx.Link.refs(g)}, Fx.Links{l, n}, y))
      %alike.at(Fx.Link, l, m, a, k) : {z == Sb.Names.all(Fx.Link.own(_), Fx.Links.told(Con{k, Fx.Link.refs(_)}, Fx.Links{m, n}, Fx.Links.labels(rest, Fx.Links{m, n}))) : Nm.Trie<Bool>}
      %labels.same(rest, l, m, n, a) : {z == Sb.Names.all(Fx.Link.own(g), Fx.Links.told(Con{k, Fx.Link.refs(g)}, Fx.Links{m, n}, _)) : Nm.Trie<Bool>}
      %told.same(Con{k, Fx.Link.refs(g)}, l, m, n, y, a) : {z == Sb.Names.all(Fx.Link.own(g), _) : Nm.Trie<Bool>}
      {==}

def need.go(c: Nat, x: Fx.Next, +r: Fx.Rule, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Need.go(c, x, r, Fx.Links{l, n}) == Fx.Need.go(c, x, r, Fx.Links{m, n}) : Fx.Need}:
  match c x:
    case _ Fx.Next{_, Nil{}}:
      {==}
    case 0n Fx.Next{_, Con{_, _}}:
      {==}
    case 1n++d Fx.Next{+x, Con{+k, +ks}}:
      +t1 = Fx.Need.look(Fx.Need.has(x, k), At(l, k), k, r, ks, x)
      %alike.at(Fx.Link, l, m, a, k) :
        {Fx.Need.go(d, t1, r, Fx.Links{l, n}) == Fx.Need.go(d, Fx.Need.look(Fx.Need.has(x, k), _, k, r, ks, x), r, Fx.Links{m, n}) : Fx.Need}
      need.go(d, t1, r, l, m, n, a)

def marks.same(ks: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +real: Nm.Trie<Bool>, +a: Alike(Fx.Link, l, m)) -> {Fx.Marks.sealed(ks, Fx.Links{l, n}, real) == Fx.Marks.sealed(ks, Fx.Links{m, n}, real) : Nm.Trie<Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +r = Bool.pick(Unit -> Nm.Trie<Bool>, Fx.Link.is_sealed(At(l, k)), u => Nm.Trie.set(Bool, k, None{}, real), u => real)(Unit{})
      %alike.at(Fx.Link, l, m, a, k) : {Fx.Marks.sealed(rest, Fx.Links{l, n}, r) == Fx.Marks.sealed(rest, Fx.Links{m, n}, Bool.pick(Unit -> Nm.Trie<Bool>, Fx.Link.is_sealed(_), u => Nm.Trie.set(Bool, k, None{}, real), u => real)(Unit{})) : Nm.Trie<Bool>}
      marks.same(rest, l, m, n, r, a)

def widths.same(ws: List<&2, Fx.Width>, +js: List<&2, List<&2, Word(8n)>>, +k: U32, +x: Sh.Shelf, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Widths.are_found(ws, k, x, js, Fx.Links{l, n}) == Fx.Widths.are_found(ws, k, x, js, Fx.Links{m, n}) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      -t2: Fx.Links = Fx.Links{m, n}
      +t1: Fx.Links = Fx.Links{l, n}
      +t3 = Fx.Need.of(js, t1, w)
      +z = Fx.Widths.are_found(ws, k, x, js, t1)
      %{(+b = Fx.Names.are_sealed(js, t1); +x4 = t3; +z2 = Fx.Need.sealed(b, x4, t1); %{\{Nil: {==}; \{Con: +k2 => _ => (%alike.at(Fx.Link, l, m, a, k2) : {Fx.Link.is_sealed(At(l, k2)) == Fx.Link.is_sealed(_) : Bool}; {==}); \{}}} : @js2: List<&2, List<&2, Word(8n)>> -> {Fx.Names.are_sealed(js2, t1) == Fx.Names.are_sealed(js2, t2) : Bool}}(js) : {z2 == Fx.Need.sealed(_, Fx.Need.of(js, t2, w), t2) : Fx.Need}; %{(+x2 = {Fx.Next{Fx.Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js} : Fx.Next}; +q = Fx.Width.near(w, js, t1); +o = Fx.Links.types(js, t1, q); +b2 = Fx.Links.labels(js, t1); %{\{Fx.Width.wide: near.same(js, l, m, n, Nm.Trie.empty{}, a); \{Fx.Width.few: {==}; \{Fx.Width.all: {==}; \{}}}} : @w2: Fx.Width -> {Fx.Width.near(w2, js, t1) == Fx.Width.near(w2, js, t2) : Nm.Trie<Bool>}}(w) : {t3 == Fx.Need.go(U32.to_nat(n), x2, Fx.Rule{Sb.Names.all(js, Fx.Links.types(js, t2, _)), Fx.Links.labels(js, t2), w}, t2) : Fx.Need}; %types.same(js, l, m, n, q, a) : {t3 == Fx.Need.go(U32.to_nat(n), x2, Fx.Rule{Sb.Names.all(js, _), Fx.Links.labels(js, t2), w}, t2) : Fx.Need}; %labels.same(js, l, m, n, a) : {t3 == Fx.Need.go(U32.to_nat(n), x2, Fx.Rule{Sb.Names.all(js, o), _, w}, t2) : Fx.Need}; need.go(U32.to_nat(n), x2, Fx.Rule{Sb.Names.all(js, o), b2, w}, l, m, n, a)) : {t3 == Fx.Need.of(js, t2, w) : Fx.Need}} : {z2 == Fx.Need.sealed(b, _, t2) : Fx.Need}; {\{True: _ => {==}; \{False: \{Fx.Need: +ks => +real => seen => (%marks.same(ks, l, m, n, real, a) : {Fx.Need{ks, Fx.Marks.sealed(ks, t1, real), seen} == Fx.Need{ks, _, seen} : Fx.Need}; {==}); \{}}; \{}}} : @sealed2: Bool -> @x3: Fx.Need -> {Fx.Need.sealed(sealed2, x3, t1) == Fx.Need.sealed(sealed2, x3, t2) : Fx.Need}}(b, x4)) : {Fx.Need.group(js, t1, w) == Fx.Need.group(js, t2, w) : Fx.Need}} : {z == Sd.Bool.or_else(Fx.Need.is_found(k, x, js, _), u => Fx.Widths.are_found(rest, k, x, js, t2)) : Bool}
      %widths.same(rest, js, k, x, l, m, n, a) : {z == Sd.Bool.or_else(Fx.Need.is_found(k, x, js, Fx.Need.group(js, t1, w)), u => _) : Bool}
      {==}

def groups.same(gs: List<&2, Fx.Group>, +k: U32, +x: Sh.Shelf, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Groups.are_found(k, gs, x, Fx.Links{l, n}) == Fx.Groups.are_found(k, gs, x, Fx.Links{m, n}) : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Fx.Group{_, +js}, +rest}:
      +z = Fx.Groups.are_found(k, Con{Fx.Group{0, js}, rest}, x, Fx.Links{l, n})
      %widths.same(Fx.Widths.for(js), js, k, x, l, m, n, a) : {z == Sd.Bool.then(_, u => Fx.Groups.are_found(k, rest, x, Fx.Links{m, n})) : Bool}
      %groups.same(rest, k, x, l, m, n, a) : {z == Sd.Bool.then(Fx.Group.is_found(k, x, js, Fx.Links{l, n}), u => _) : Bool}
      {==}

# The answer
# ----------

# questions for the same book, with links that are alike
def Asks(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>) -> Data:
  match q r:
    case None{} None{}:
      Unit
    case Some{Fx.Question{ds, Fx.Links{l, n}}} Some{Fx.Question{es, Fx.Links{m, o}}}:
      K1.P2({ds == es : List<&2, Bk.Def>}, K1.P2({n == o : U32}, Alike(Fx.Link, l, m)))
    case None{} Some{_}:
      Empty
    case Some{_} None{}:
      Empty

def asks.same(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>, +k: U32, +x: Asks(q, r)) -> {Fx.Question.is_found(k, q) == Fx.Question.is_found(k, r) : Bool}:
  match q r:
    case None{} None{}:
      {==}
    case Some{Fx.Question{+ds, Fx.Links{+l, +n}}} Some{Fx.Question{+es, Fx.Links{+m, +o}}}:
      -t2 = Alike(Fx.Link, l, m)
      -t1 = Fx.Defs.are_found(k, ds, Fx.Links{l, n})
      +y = K1.p2.snd({ds == es : List<&2, Bk.Def>}, K1.P2({n == o : U32}, t2), x)
      +f = K1.p2.fst({n == o : U32}, t2, y)
      +a = K1.p2.snd({n == o : U32}, t2, y)
      %K1.p2.fst({ds == es : List<&2, Bk.Def>}, K1.P2({n == o : U32}, t2), x) : {t1 == Fx.Defs.are_found(k, _, Fx.Links{m, o}) : Bool}
      %f : {t1 == Fx.Defs.are_found(k, ds, Fx.Links{m, _}) : Bool}
      %groups.same(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), l, m, n, a) : {t1 == Sd.Bool.then(Fx.Defs.are_new(ds, Nm.Trie.empty{}), u => _) : Bool}
      {==}
    case None{} Some{r}:
      Empty.absurd({False{} == Fx.Question.is_found(k, Some{r}) : Bool}, x)
    case Some{q} None{}:
      Empty.absurd(K1.No(Fx.Question.is_found(k, Some{q})), x)

def asks.whole(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>, +x: Asks(q, r)) -> {Fx.Question.whole(q) == Fx.Question.whole(r) : Bool}:
  match q r:
    case None{} None{}:
      {==}
    case Some{Fx.Question{+ds, Fx.Links{+l, +n}}} Some{Fx.Question{+es, Fx.Links{+m, +o}}}:
      %K1.p2.fst({ds == es : List<&2, Bk.Def>}, K1.P2({n == o : U32}, Alike(Fx.Link, l, m)), x) : {Fx.Book.whole(ds) == Fx.Book.whole(_) : Bool}
      {==}
    case None{} Some{r}:
      Empty.absurd({False{} == Fx.Question.whole(Some{r}) : Bool}, x)
    case Some{q} None{}:
      Empty.absurd(K1.No(Fx.Question.whole(Some{q})), x)

def Links.Same(x: Fx.Links, y: Fx.Links) -> Data:
  match x y:
    case Fx.Links{l, n} Fx.Links{m, o}:
      K1.P2({n == o : U32}, Alike(Fx.Link, l, m))

def on.same(+ds: List<&2, Bk.Def>, +l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m)) -> Links.Same(Fx.Links.on(ds, l), Fx.Links.on(ds, m)):
  ({==}, put.all(Names(Fx.Link, Fx.Links.put(ds, l), Fx.Links.put(ds, m)), ds, l, m, a))

def walk.asks(w: Fx.Walk, +T: Bk.Term, x: Fx.Links, y: Fx.Links, a: Links.Same(x, y)) -> Asks(Fx.Walk.question(T, w, x), Fx.Walk.question(T, w, y)):
  match w x y:
    case Fx.Walk{_, _, _, True{}} Fx.Links{_, _} Fx.Links{_, _}:
      ({==}, a)
    case Fx.Walk{_, _, _, False{}} Fx.Links{_, _} Fx.Links{_, _}:
      Unit{}

# for any room n, so that Bend does not count that of the compiler
def main.asks(d: Maybe<&2, Fx.Link>, +n: Nat, +l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m), +e: {Fx.Walk.room() == n : Nat}, +x: Fx.Links, +y: Fx.Links, s: Links.Same(x, y)) -> Asks(Fx.Main.question(d, l, x), Fx.Main.question(d, m, y)):
  match d:
    case None{}:
      Unit{}
    case Some{Fx.Link{Bk.Def{_, +T, _, _}, _, _, _, _, _, _, _}}:
      %Equal.sym(Nat, Fx.Walk.room(), n, e) : Asks(Fx.Walk.question(T, Fx.Links.walk(_, l), x), Fx.Walk.question(T, Fx.Links.walk(_, m), y))
      %rounds.same(n, n, l, m, Fx.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}}, a) : Asks(Fx.Walk.question(T, Fx.Links.walk(n, l), x), Fx.Walk.question(T, _, y))
      walk.asks(Fx.Links.walk(n, l), T, x, y, s)

# FACT: our solver says the same of links that are alike
def links.found(+k: U32, +l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m)) -> {Fx.Question.is_found(k, Fx.Links.question(l)) == Fx.Question.is_found(k, Fx.Links.question(m)) : Bool}:
  +d = At(l, Pg.Program.name.main())
  +t1 = Fx.Link.starts(d)
  asks.same(Fx.Links.question(l), Fx.Links.question(m), k,
    (%alike.at(Fx.Link, l, m, a, Pg.Program.name.main()) : Asks(Fx.Main.question(d, l, Fx.Links.on(t1, l)), Fx.Main.question(_, m, Fx.Links.on(Fx.Link.starts(_), m)));
      main.asks(d, Fx.Walk.room(), l, m, a, {==}, Fx.Links.on(t1, l), Fx.Links.on(t1, m), on.same(t1, l, m, a))))

def links.whole(+l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m)) -> {Fx.Question.whole(Fx.Links.question(l)) == Fx.Question.whole(Fx.Links.question(m)) : Bool}:
  +d = At(l, Pg.Program.name.main())
  +t1 = Fx.Link.starts(d)
  asks.whole(Fx.Links.question(l), Fx.Links.question(m),
    (%alike.at(Fx.Link, l, m, a, Pg.Program.name.main()) : Asks(Fx.Main.question(d, l, Fx.Links.on(t1, l)), Fx.Main.question(_, m, Fx.Links.on(Fx.Link.starts(_), m)));
      main.asks(d, Fx.Walk.room(), l, m, a, {==}, Fx.Links.on(t1, l), Fx.Links.on(t1, m), on.same(t1, l, m, a))))

# The defs
# --------

# the links of defs that are alike
def links.at(+t: Defs(), +u: Defs(), a: Alike(Bk.Def, t, u), +k: List<&2, Word(8n)>) -> {At(Fx.Trie.links(t), k) == At(Fx.Trie.links(u), k) : Maybe<&2, Fx.Link>}:
  %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(t), k), Te.may.get(k, t), Li.get.links(t, k)) : {_ == At(Fx.Trie.links(u), k) : Maybe<&2, Fx.Link>}
  %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(u), k), Te.may.get(k, u), Li.get.links(u, k)) : {Te.may.get(k, t) == _ : Maybe<&2, Fx.Link>}
  %alike.at(Bk.Def, t, u, a, k) : {Te.may.get(k, t) == Fx.Link.may(_) : Maybe<&2, Fx.Link>}
  {==}

def links.all(ks: List<&2, List<&2, Word(8n)>>, +t: Defs(), +u: Defs(), +a: Alike(Bk.Def, t, u)) -> K.Same(Fx.Link, ks, Fx.Trie.links(t), Fx.Trie.links(u)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{links.at(t, u, a, k), links.all(rest, t, u, a)}

def Found(+t: Defs()) -> Bool:
  Bool.and(Fx.Found.if(Bd.Known.work(t), x => t), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))))

# FACT: our solver says the same of maps that are alike
def found.same(+t: Defs(), +u: Defs(), +a: Alike(Bk.Def, t, u)) -> {Found(t) == Found(u) : Bool}:
  +t3 = Fx.Trie.links(t)
  +t2 = links.all(Names(Fx.Link, t3, Fx.Trie.links(u)), t, u, a)
  +wt = Fx.Question.whole(Fx.Links.question(t3))
  -t1 = Bool.and(Fx.Found.if(Bd.Known.work(t), x => t), wt)
  %links.whole(t3, Fx.Trie.links(u), t2) : {t1 == Bool.and(Fx.Found.if(Bd.Known.work(u), x => u), _) : Bool}
  %alike.at(Bk.Def, t, u, a, Fx.Name.steps()) : {t1 == Bool.and(Fx.Found.if(Bd.Work.or(Fx.Steps.of(_)), x => u), wt) : Bool}
  %By.nat(Bd.Known.work(t), k => {Fx.Found.if(k, x2 => t) == Fx.Found.if(k, x2 => u) : Bool}, {==}, p => links.found(U32.from_nat(1n+p), t3, Fx.Trie.links(u), t2)) : {t1 == Bool.and(_, wt) : Bool}
  {==}
