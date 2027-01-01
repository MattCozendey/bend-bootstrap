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
import ../core.bend as Eg
import ./sets.bend as St
import ./tables.bend as Tb

def Defs() -> Data:
  Nm.Trie<Bk.Def>

def Links() -> Data:
  Nm.Trie<Fx.Link>

# the names of both maps
def Names(-V: Data, t: Nm.Trie<V>, u: Nm.Trie<V>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Trie.names(V, t, Eg.Trie.names(V, u, Nil{}))

def Alike(-V: Data, +t: Nm.Trie<V>, +u: Nm.Trie<V>) -> Data:
  K.Same(V, Names(V, t, u), t, u)

def same.con(-V: Data, b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +t: Nm.Trie<V>, +u: Nm.Trie<V>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, i: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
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
      K.ff({Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}, i)
    case Con{+j, +rest}:
      (x, y) = a
      same.con(V, Sd.Name.is_eq(j, k), j, rest, t, u, k, {==}, i, x, h => same.in(V, rest, t, u, k, h, y))

def alike.if(-V: Data, b: Bool, +t: Nm.Trie<V>, +u: Nm.Trie<V>, +k: List<&2, Word(8n)>, +e: {Eg.Names.has(Names(V, t, u), k) == b : Bool}, a: Alike(V, t, u)) -> {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}:
  match b:
    case True{}:
      same.in(V, Names(V, t, u), t, u, k, e, a)
    case False{}:
      Equal.trans(Maybe<&2, V>, Nm.Trie.get(V, k, t), None{}, Nm.Trie.get(V, k, u), Tb.trie.none(V, t, Eg.Trie.names(V, u, Nil{}), k, e),
        Equal.sym(Maybe<&2, V>, Nm.Trie.get(V, k, u), None{}, Tb.trie.none(V, u, Nil{}, k, Tb.trie.after(V, t, Eg.Trie.names(V, u, Nil{}), k, e))))

# FACT: maps that are alike give the same def for each name
def alike.at(-V: Data, +t: Nm.Trie<V>, +u: Nm.Trie<V>, a: Alike(V, t, u), +k: List<&2, Word(8n)>) -> {Nm.Trie.get(V, k, t) == Nm.Trie.get(V, k, u) : Maybe<&2, V>}:
  alike.if(V, Eg.Names.has(Names(V, t, u), k), t, u, k, {==}, a)

# The walk
# --------

def At(l: Links(), k: List<&2, Word(8n)>) -> Maybe<&2, Fx.Link>:
  Nm.Trie.get(Fx.Link, k, l)

# the stop at a name of links that are those of the defs t
def stop.if(b: Bool, +k: List<&2, Word(8n)>, +l: Links(), +t: Defs(), a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Stop.if(b, k, l) == Li.Stop.at(Fx.Look.if(b, k, t)) : Fx.Stop}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Np.get.find(Fx.Link, k, l) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      %Equal.sym(Maybe<&2, Fx.Link>, At(l, k), At(Fx.Trie.links(t), k), alike.at(Fx.Link, l, Fx.Trie.links(t), a, k)) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(t), k), Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)), Li.get.links(t, k)) : {Fx.Stop.of(_) == Li.Stop.at(Fx.Look.of(Nm.Trie.get(Bk.Def, k, t))) : Fx.Stop}
      Li.stop.may(Nm.Trie.get(Bk.Def, k, t))

def go.same(n: Nat, ks: List<&2, List<&2, Word(8n)>>, +g: Links(), +t: Defs(), +w: Fx.Walk, +a: Alike(Fx.Link, g, Fx.Trie.links(t))) -> {Fx.Links.go(n, Fx.Runs.of(ks), g, Li.Visit.of(w)) == Li.Visit.of(Fx.Walk.go(n, ks, t, w)) : Fx.Visit}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{_, _}:
      Li.visit.fail(w)
    case 1n++p Con{+k, +rest}:
      +l = Fx.Walk.look(w, k, t)
      +y = Fx.Walk.enter(l, k, w)
      +x = Fx.Walk.go(p, Fx.Look.names(l), t, y)
      +z = Fx.Walk.leave(l, x)
      %Equal.sym(Bool, Fx.Visit.has(Li.Visit.of(w), k, Nm.Name.hash(k)), Fx.Walk.seen(w, k), Li.visit.has(w, k)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, Fx.Stop.leave(Fx.Stop.if(_, k, g), Fx.Links.go(p, Fx.Stop.runs(Fx.Stop.if(_, k, g)), g, Fx.Stop.enter(Fx.Stop.if(_, k, g), k, Li.Visit.of(w))))) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      %Equal.sym(Fx.Stop, Fx.Stop.if(Fx.Walk.seen(w, k), k, g), Li.Stop.at(l), stop.if(Fx.Walk.seen(w, k), k, g, t, a)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, Fx.Stop.leave(_, Fx.Links.go(p, Fx.Stop.runs(_), g, Fx.Stop.enter(_, k, Li.Visit.of(w))))) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      %Equal.sym(Fx.Runs, Fx.Stop.runs(Li.Stop.at(l)), Fx.Runs.of(Fx.Look.names(l)), Li.stop.runs(l)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, Fx.Stop.leave(Li.Stop.at(l), Fx.Links.go(p, _, g, Fx.Stop.enter(Li.Stop.at(l), k, Li.Visit.of(w))))) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      %Equal.sym(Fx.Visit, Fx.Stop.enter(Li.Stop.at(l), k, Li.Visit.of(w)), Li.Visit.of(y), Li.stop.enter(l, k, w)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, Fx.Stop.leave(Li.Stop.at(l), Fx.Links.go(p, Fx.Runs.of(Fx.Look.names(l)), g, _))) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      %Equal.sym(Fx.Visit, Fx.Links.go(p, Fx.Runs.of(Fx.Look.names(l)), g, Li.Visit.of(y)), Li.Visit.of(x), go.same(p, Fx.Look.names(l), g, t, y, a)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, Fx.Stop.leave(Li.Stop.at(l), _)) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      %Equal.sym(Fx.Visit, Fx.Stop.leave(Li.Stop.at(l), Li.Visit.of(x)), Li.Visit.of(z), Li.stop.leave(l, x)) :
        {Fx.Links.go(1n+p, Fx.Runs.of(rest), g, _) == Li.Visit.of(Fx.Walk.go(1n+p, rest, t, z)) : Fx.Visit}
      go.same(1n+p, rest, g, t, z, a)

def rounds.same(m: Nat, +n: Nat, +g: Links(), +t: Defs(), w: Fx.Walk, +a: Alike(Fx.Link, g, Fx.Trie.links(t))) -> {Fx.Links.rounds(m, n, g, Li.Visit.of(w)) == Fx.Walk.rounds(m, n, t, w) : Fx.Walk}:
  match m w:
    case 0n Fx.Walk{_, _, Nil{}, _}:
      {==}
    case 1n+_ Fx.Walk{_, _, Nil{}, _}:
      {==}
    case 0n Fx.Walk{seen, out, Con{k, +ks}, _}:
      Equal.cong(List<&2, List<&2, Word(8n)>>, Fx.Walk, u => Fx.Walk{seen, out, Con{k, u}, False{}}, Fx.Runs.names(Fx.Runs.of(ks)), ks, Li.runs.names(ks))
    case 1n++l Fx.Walk{+seen, +out, Con{+k, +ks}, +ok}:
      %Equal.sym(Fx.Visit, Fx.Links.go(n, Fx.Runs.of(Con{k, ks}), g, Li.Visit.of(Fx.Walk{seen, out, Nil{}, ok})), Li.Visit.of(Fx.Walk.go(n, Con{k, ks}, t, Fx.Walk{seen, out, Nil{}, ok})), go.same(n, Con{k, ks}, g, t, Fx.Walk{seen, out, Nil{}, ok}, a)) :
        {Fx.Links.rounds(l, n, g, _) == Fx.Walk.rounds(l, n, t, Fx.Walk.go(n, Con{k, ks}, t, Fx.Walk{seen, out, Nil{}, ok})) : Fx.Walk}
      rounds.same(l, n, g, t, Fx.Walk.go(n, Con{k, ks}, t, Fx.Walk{seen, out, Nil{}, ok}), a)

# FACT: so the walk from main, and the book that the solver gets, are the same
def walk.same(+n: Nat, +l: Links(), +t: Defs(), a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Links.walk(n, l) == Fx.Links.walk(n, Fx.Trie.links(t)) : Fx.Walk}:
  Equal.trans(Fx.Walk, Fx.Links.walk(n, l), Fx.Used.walk(n, t), Fx.Links.walk(n, Fx.Trie.links(t)), rounds.same(n, n, l, t, Fx.Walk{Nm.Trie.empty{}, Nil{}, [Pg.Program.name.main()], True{}}, a),
    Equal.sym(Fx.Walk, Fx.Links.walk(n, Fx.Trie.links(t)), Fx.Used.walk(n, t), Li.walk(n, t)))

# The links that are put in
# -------------------------

def set.at(b: Bool, +j: List<&2, Word(8n)>, +x: Maybe<&2, Fx.Link>, +l: Links(), +m: Links(), +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {At(l, k) == At(m, k) : Maybe<&2, Fx.Link>}) ->
  {At(Nm.Trie.set(Fx.Link, j, x, l), k) == At(Nm.Trie.set(Fx.Link, j, x, m), k) : Maybe<&2, Fx.Link>}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {At(Nm.Trie.set(Fx.Link, j, x, l), _) == At(Nm.Trie.set(Fx.Link, j, x, m), _) : Maybe<&2, Fx.Link>}
      Equal.trans(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, l), j), x, At(Nm.Trie.set(Fx.Link, j, x, m), j), Np.get.same(Fx.Link, j, x, l),
        Equal.sym(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, m), j), x, Np.get.same(Fx.Link, j, x, m)))
    case False{}:
      +n = Np.name.sym(j, k, e)
      Equal.trans(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, l), k), At(l, k), At(Nm.Trie.set(Fx.Link, j, x, m), k), Np.get.other(Fx.Link, k, j, x, l, n),
        Equal.trans(Maybe<&2, Fx.Link>, At(l, k), At(m, k), At(Nm.Trie.set(Fx.Link, j, x, m), k), h,
          Equal.sym(Maybe<&2, Fx.Link>, At(Nm.Trie.set(Fx.Link, j, x, m), k), At(m, k), Np.get.other(Fx.Link, k, j, x, m, n))))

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

def near.if(w: Fx.Width, +js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Width.near(w, js, Fx.Links{l, n}) == Fx.Width.near(w, js, Fx.Links{m, n}) : Nm.Trie<Bool>}:
  match w:
    case Fx.Width.wide{}:
      near.same(js, l, m, n, Nm.Trie.empty{}, a)
    case Fx.Width.few{}:
      {==}
    case Fx.Width.all{}:
      {==}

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
    case 0n Fx.Next{_, Nil{}}:
      {==}
    case 1n+_ Fx.Next{_, Nil{}}:
      {==}
    case 0n Fx.Next{_, Con{_, _}}:
      {==}
    case 1n++d Fx.Next{+x, Con{+k, +ks}}:
      %alike.at(Fx.Link, l, m, a, k) :
        {Fx.Need.go(d, Fx.Need.look(Fx.Need.has(x, k), At(l, k), k, r, ks, x), r, Fx.Links{l, n}) == Fx.Need.go(d, Fx.Need.look(Fx.Need.has(x, k), _, k, r, ks, x), r, Fx.Links{m, n}) : Fx.Need}
      need.go(d, Fx.Need.look(Fx.Need.has(x, k), At(l, k), k, r, ks, x), r, l, m, n, a)

def Start(js: List<&2, List<&2, Word(8n)>>) -> Fx.Next:
  Fx.Next{Fx.Need{Nil{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, js}

def need.of(+js: List<&2, List<&2, Word(8n)>>, +w: Fx.Width, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Need.of(js, Fx.Links{l, n}, w) == Fx.Need.of(js, Fx.Links{m, n}, w) : Fx.Need}:
  +x = Start(js)
  +q = Fx.Width.near(w, js, Fx.Links{l, n})
  +o = Fx.Links.types(js, Fx.Links{l, n}, q)
  +b = Fx.Links.labels(js, Fx.Links{l, n})
  %near.if(w, js, l, m, n, a) :
    {Fx.Need.of(js, Fx.Links{l, n}, w) == Fx.Need.go(U32.to_nat(n), x, Fx.Rule{Sb.Names.all(js, Fx.Links.types(js, Fx.Links{m, n}, _)), Fx.Links.labels(js, Fx.Links{m, n}), w}, Fx.Links{m, n}) : Fx.Need}
  %types.same(js, l, m, n, q, a) : {Fx.Need.of(js, Fx.Links{l, n}, w) == Fx.Need.go(U32.to_nat(n), x, Fx.Rule{Sb.Names.all(js, _), Fx.Links.labels(js, Fx.Links{m, n}), w}, Fx.Links{m, n}) : Fx.Need}
  %labels.same(js, l, m, n, a) : {Fx.Need.of(js, Fx.Links{l, n}, w) == Fx.Need.go(U32.to_nat(n), x, Fx.Rule{Sb.Names.all(js, o), _, w}, Fx.Links{m, n}) : Fx.Need}
  need.go(U32.to_nat(n), x, Fx.Rule{Sb.Names.all(js, o), b, w}, l, m, n, a)

def seal.same(js: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, a: Alike(Fx.Link, l, m)) -> {Fx.Names.are_sealed(js, Fx.Links{l, n}) == Fx.Names.are_sealed(js, Fx.Links{m, n}) : Bool}:
  match js:
    case Nil{}:
      {==}
    case Con{+k, _}:
      Equal.cong(Maybe<&2, Fx.Link>, Bool, y => Fx.Link.is_sealed(y), At(l, k), At(m, k), alike.at(Fx.Link, l, m, a, k))

def marks.same(ks: List<&2, List<&2, Word(8n)>>, +l: Links(), +m: Links(), +n: U32, +real: Nm.Trie<Bool>, +a: Alike(Fx.Link, l, m)) -> {Fx.Marks.sealed(ks, Fx.Links{l, n}, real) == Fx.Marks.sealed(ks, Fx.Links{m, n}, real) : Nm.Trie<Bool>}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      +r = Bool.pick(Unit -> Nm.Trie<Bool>, Fx.Link.is_sealed(At(l, k)), u => Nm.Trie.set(Bool, k, None{}, real), u => real)(Unit{})
      %alike.at(Fx.Link, l, m, a, k) : {Fx.Marks.sealed(rest, Fx.Links{l, n}, r) == Fx.Marks.sealed(rest, Fx.Links{m, n}, Bool.pick(Unit -> Nm.Trie<Bool>, Fx.Link.is_sealed(_), u => Nm.Trie.set(Bool, k, None{}, real), u => real)(Unit{})) : Nm.Trie<Bool>}
      marks.same(rest, l, m, n, r, a)

def need.sealed(sealed: Bool, x: Fx.Need, +l: Links(), +m: Links(), +n: U32, a: Alike(Fx.Link, l, m)) -> {Fx.Need.sealed(sealed, x, Fx.Links{l, n}) == Fx.Need.sealed(sealed, x, Fx.Links{m, n}) : Fx.Need}:
  match sealed x:
    case True{} _:
      {==}
    case False{} Fx.Need{+ks, +real, +seen}:
      Equal.cong(Nm.Trie<Bool>, Fx.Need, y => Fx.Need{ks, y, seen}, Fx.Marks.sealed(ks, Fx.Links{l, n}, real), Fx.Marks.sealed(ks, Fx.Links{m, n}, real), marks.same(ks, l, m, n, real, a))

def need.group(+js: List<&2, List<&2, Word(8n)>>, +w: Fx.Width, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Need.group(js, Fx.Links{l, n}, w) == Fx.Need.group(js, Fx.Links{m, n}, w) : Fx.Need}:
  +b = Fx.Names.are_sealed(js, Fx.Links{l, n})
  +x = Fx.Need.of(js, Fx.Links{l, n}, w)
  +z = Fx.Need.sealed(b, x, Fx.Links{l, n})
  %seal.same(js, l, m, n, a) : {z == Fx.Need.sealed(_, Fx.Need.of(js, Fx.Links{m, n}, w), Fx.Links{m, n}) : Fx.Need}
  %need.of(js, w, l, m, n, a) : {z == Fx.Need.sealed(b, _, Fx.Links{m, n}) : Fx.Need}
  need.sealed(b, x, l, m, n, a)

def widths.same(ws: List<&2, Fx.Width>, +js: List<&2, List<&2, Word(8n)>>, +k: U32, +x: Sh.Shelf, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Widths.are_found(ws, k, x, js, Fx.Links{l, n}) == Fx.Widths.are_found(ws, k, x, js, Fx.Links{m, n}) : Bool}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +rest}:
      +z = Fx.Widths.are_found(Con{w, rest}, k, x, js, Fx.Links{l, n})
      %need.group(js, w, l, m, n, a) : {z == Fx.Or.else(Fx.Need.is_found(k, x, js, _), u => Fx.Widths.are_found(rest, k, x, js, Fx.Links{m, n})) : Bool}
      %widths.same(rest, js, k, x, l, m, n, a) : {z == Fx.Or.else(Fx.Need.is_found(k, x, js, Fx.Need.group(js, Fx.Links{l, n}, w)), u => _) : Bool}
      {==}

def group.same(+js: List<&2, List<&2, Word(8n)>>, +k: U32, +x: Sh.Shelf, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Group.is_found(k, x, js, Fx.Links{l, n}) == Fx.Group.is_found(k, x, js, Fx.Links{m, n}) : Bool}:
  widths.same(Fx.Widths.for(js), js, k, x, l, m, n, a)

def groups.same(gs: List<&2, Fx.Group>, +k: U32, +x: Sh.Shelf, +l: Links(), +m: Links(), +n: U32, +a: Alike(Fx.Link, l, m)) -> {Fx.Groups.are_found(k, gs, x, Fx.Links{l, n}) == Fx.Groups.are_found(k, gs, x, Fx.Links{m, n}) : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Fx.Group{_, +js}, +rest}:
      +z = Fx.Groups.are_found(k, Con{Fx.Group{0, js}, rest}, x, Fx.Links{l, n})
      %group.same(js, k, x, l, m, n, a) : {z == Fx.And.then(_, u => Fx.Groups.are_found(k, rest, x, Fx.Links{m, n})) : Bool}
      %groups.same(rest, k, x, l, m, n, a) : {z == Fx.And.then(Fx.Group.is_found(k, x, js, Fx.Links{l, n}), u => _) : Bool}
      {==}

# The answer
# ----------

# questions for the same book, with links that are alike
def Asks(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>) -> Data:
  match q r:
    case None{} None{}:
      Unit
    case Some{Fx.Question{ds, Fx.Links{l, n}}} Some{Fx.Question{es, Fx.Links{m, o}}}:
      K.P2({ds == es : List<&2, Bk.Def>}, K.P2({n == o : U32}, Alike(Fx.Link, l, m)))
    case None{} Some{_}:
      Empty
    case Some{_} None{}:
      Empty

def asks.same(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>, +k: U32, +x: Asks(q, r)) -> {Fx.Question.is_found(k, q) == Fx.Question.is_found(k, r) : Bool}:
  match q r:
    case None{} None{}:
      {==}
    case Some{Fx.Question{+ds, Fx.Links{+l, +n}}} Some{Fx.Question{+es, Fx.Links{+m, +o}}}:
      +y = K.p2.snd({ds == es : List<&2, Bk.Def>}, K.P2({n == o : U32}, Alike(Fx.Link, l, m)), x)
      +f = K.p2.fst({n == o : U32}, Alike(Fx.Link, l, m), y)
      +a = K.p2.snd({n == o : U32}, Alike(Fx.Link, l, m), y)
      %K.p2.fst({ds == es : List<&2, Bk.Def>}, K.P2({n == o : U32}, Alike(Fx.Link, l, m)), x) : {Fx.Defs.are_found(k, ds, Fx.Links{l, n}) == Fx.Defs.are_found(k, _, Fx.Links{m, o}) : Bool}
      %f : {Fx.Defs.are_found(k, ds, Fx.Links{l, n}) == Fx.Defs.are_found(k, ds, Fx.Links{m, _}) : Bool}
      %groups.same(Fx.Groups.of(ds), k, Fx.Defs.shelf(ds), l, m, n, a) : {Fx.Defs.are_found(k, ds, Fx.Links{l, n}) == Fx.And.then(Fx.Defs.are_new(ds, Nm.Trie.empty{}), u => _) : Bool}
      {==}
    case None{} Some{r}:
      Empty.absurd({False{} == Fx.Question.is_found(k, Some{r}) : Bool}, x)
    case Some{q} None{}:
      Empty.absurd({Fx.Question.is_found(k, Some{q}) == False{} : Bool}, x)

def asks.whole(q: Maybe<&2, Fx.Question>, r: Maybe<&2, Fx.Question>, +x: Asks(q, r)) -> {Fx.Question.whole(q) == Fx.Question.whole(r) : Bool}:
  match q r:
    case None{} None{}:
      {==}
    case Some{Fx.Question{+ds, Fx.Links{+l, +n}}} Some{Fx.Question{+es, Fx.Links{+m, +o}}}:
      %K.p2.fst({ds == es : List<&2, Bk.Def>}, K.P2({n == o : U32}, Alike(Fx.Link, l, m)), x) : {Fx.Book.whole(ds) == Fx.Book.whole(_) : Bool}
      {==}
    case None{} Some{r}:
      Empty.absurd({False{} == Fx.Question.whole(Some{r}) : Bool}, x)
    case Some{q} None{}:
      Empty.absurd({Fx.Question.whole(Some{q}) == False{} : Bool}, x)

def Links.Same(x: Fx.Links, y: Fx.Links) -> Data:
  match x y:
    case Fx.Links{l, n} Fx.Links{m, o}:
      K.P2({n == o : U32}, Alike(Fx.Link, l, m))

def on.same(+ds: List<&2, Bk.Def>, +l: Links(), +m: Links(), +a: Alike(Fx.Link, l, m)) -> Links.Same(Fx.Links.on(ds, l), Fx.Links.on(ds, m)):
  ({==}, put.all(Names(Fx.Link, Fx.Links.put(ds, l), Fx.Links.put(ds, m)), ds, l, m, a))

def walk.asks(w: Fx.Walk, +T: Bk.Term, x: Fx.Links, y: Fx.Links, a: Links.Same(x, y)) -> Asks(Fx.Walk.question(T, w, x), Fx.Walk.question(T, w, y)):
  match w x y:
    case Fx.Walk{_, _, _, True{}} Fx.Links{_, _} Fx.Links{_, _}:
      ({==}, a)
    case Fx.Walk{_, _, _, False{}} Fx.Links{_, _} Fx.Links{_, _}:
      Unit{}

# for any room n, so that Bend does not count that of the compiler
def main.asks(d: Maybe<&2, Fx.Link>, +n: Nat, +l: Links(), +t: Defs(), +a: Alike(Fx.Link, l, Fx.Trie.links(t)), +e: {Fx.Walk.room() == n : Nat}, +x: Fx.Links, +y: Fx.Links, s: Links.Same(x, y)) -> Asks(Fx.Main.question(d, l, x), Fx.Main.question(d, Fx.Trie.links(t), y)):
  match d:
    case None{}:
      Unit{}
    case Some{Fx.Link{Bk.Def{_, +T, _, _}, _, _, _, _, _, _, _}}:
      %Equal.sym(Nat, Fx.Walk.room(), n, e) : Asks(Fx.Walk.question(T, Fx.Links.walk(_, l), x), Fx.Walk.question(T, Fx.Links.walk(_, Fx.Trie.links(t)), y))
      %walk.same(n, l, t, a) : Asks(Fx.Walk.question(T, Fx.Links.walk(n, l), x), Fx.Walk.question(T, _, y))
      walk.asks(Fx.Links.walk(n, l), T, x, y, s)

# FACT: our solver says the same of links that are alike
def links.found(+k: U32, +l: Links(), +t: Defs(), +a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Question.is_found(k, Fx.Links.question(l)) == Fx.Question.is_found(k, Fx.Links.question(Fx.Trie.links(t))) : Bool}:
  +d = At(l, Pg.Program.name.main())
  asks.same(Fx.Links.question(l), Fx.Links.question(Fx.Trie.links(t)), k,
    (%alike.at(Fx.Link, l, Fx.Trie.links(t), a, Pg.Program.name.main()) : Asks(Fx.Main.question(d, l, Fx.Links.on(Fx.Link.starts(d), l)), Fx.Main.question(_, Fx.Trie.links(t), Fx.Links.on(Fx.Link.starts(_), Fx.Trie.links(t))));
      main.asks(d, Fx.Walk.room(), l, t, a, {==}, Fx.Links.on(Fx.Link.starts(d), l), Fx.Links.on(Fx.Link.starts(d), Fx.Trie.links(t)), on.same(Fx.Link.starts(d), l, Fx.Trie.links(t), a))))

def links.whole(+l: Links(), +t: Defs(), +a: Alike(Fx.Link, l, Fx.Trie.links(t))) -> {Fx.Question.whole(Fx.Links.question(l)) == Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))) : Bool}:
  +d = At(l, Pg.Program.name.main())
  asks.whole(Fx.Links.question(l), Fx.Links.question(Fx.Trie.links(t)),
    (%alike.at(Fx.Link, l, Fx.Trie.links(t), a, Pg.Program.name.main()) : Asks(Fx.Main.question(d, l, Fx.Links.on(Fx.Link.starts(d), l)), Fx.Main.question(_, Fx.Trie.links(t), Fx.Links.on(Fx.Link.starts(_), Fx.Trie.links(t))));
      main.asks(d, Fx.Walk.room(), l, t, a, {==}, Fx.Links.on(Fx.Link.starts(d), l), Fx.Links.on(Fx.Link.starts(d), Fx.Trie.links(t)), on.same(Fx.Link.starts(d), l, Fx.Trie.links(t), a))))

# The defs
# --------

# the links of defs that are alike
def links.at(+t: Defs(), +u: Defs(), a: Alike(Bk.Def, t, u), +k: List<&2, Word(8n)>) -> {At(Fx.Trie.links(t), k) == At(Fx.Trie.links(u), k) : Maybe<&2, Fx.Link>}:
  %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(t), k), Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)), Li.get.links(t, k)) : {_ == At(Fx.Trie.links(u), k) : Maybe<&2, Fx.Link>}
  %Equal.sym(Maybe<&2, Fx.Link>, At(Fx.Trie.links(u), k), Fx.Link.may(Nm.Trie.get(Bk.Def, k, u)), Li.get.links(u, k)) : {Fx.Link.may(Nm.Trie.get(Bk.Def, k, t)) == _ : Maybe<&2, Fx.Link>}
  Equal.cong(Maybe<&2, Bk.Def>, Maybe<&2, Fx.Link>, d => Fx.Link.may(d), Nm.Trie.get(Bk.Def, k, t), Nm.Trie.get(Bk.Def, k, u), alike.at(Bk.Def, t, u, a, k))

def links.all(ks: List<&2, List<&2, Word(8n)>>, +t: Defs(), +u: Defs(), +a: Alike(Bk.Def, t, u)) -> K.Same(Fx.Link, ks, Fx.Trie.links(t), Fx.Trie.links(u)):
  match ks:
    case Nil{}:
      Unit{}
    case Con{+k, +rest}:
      Tuple{links.at(t, u, a, k), links.all(rest, t, u, a)}

def if.same(k: Nat, +t: Defs(), +u: Defs(), a: Alike(Bk.Def, t, u)) -> {Fx.Found.if(k, x => t) == Fx.Found.if(k, x => u) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      links.found(U32.from_nat(1n+p), Fx.Trie.links(t), u, links.all(Names(Fx.Link, Fx.Trie.links(t), Fx.Trie.links(u)), t, u, a))

def Found(+t: Defs()) -> Bool:
  Bool.and(Fx.Found.if(Bd.Known.work(t), x => t), Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))))

def whole.same(+t: Defs(), +u: Defs(), a: Alike(Bk.Def, t, u)) -> {Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t))) == Fx.Question.whole(Fx.Links.question(Fx.Trie.links(u))) : Bool}:
  links.whole(Fx.Trie.links(t), u, links.all(Names(Fx.Link, Fx.Trie.links(t), Fx.Trie.links(u)), t, u, a))

# FACT: our solver says the same of maps that are alike
def found.same(+t: Defs(), +u: Defs(), +a: Alike(Bk.Def, t, u)) -> {Found(t) == Found(u) : Bool}:
  +wt = Fx.Question.whole(Fx.Links.question(Fx.Trie.links(t)))
  %whole.same(t, u, a) : {Bool.and(Fx.Found.if(Bd.Known.work(t), x => t), wt) == Bool.and(Fx.Found.if(Bd.Known.work(u), x => u), _) : Bool}
  %alike.at(Bk.Def, t, u, a, Fx.Name.steps()) : {Bool.and(Fx.Found.if(Bd.Known.work(t), x => t), wt) == Bool.and(Fx.Found.if(Bd.Work.or(Fx.Steps.of(_)), x => u), wt) : Bool}
  Equal.cong(Bool, Bool, z => Bool.and(z, wt), Fx.Found.if(Bd.Known.work(t), x => t), Fx.Found.if(Bd.Known.work(t), x => u), if.same(Bd.Known.work(t), t, u, a))
