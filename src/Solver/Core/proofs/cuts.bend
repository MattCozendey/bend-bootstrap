import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/shared.bend as Sd
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/Prims/proofs/kit.bend as Nr
import ../../spec.bend as D
import ../../impl.bend as S
import ../laws.bend as L
import ../solver_laws.bend as Sl

# Cuts
# ====
#
# The core gives the same letters for the same book. So a refusal in one world holds in each world that has the
# same bodies in the kept part of the book, and rules all of them out. Nothing here looks into the core.

def Name() -> Data:
  List<&2, Word(8n)>

# What a cut has to say
# ---------------------

def Choice.name(c: Sl.Choice) -> Name():
  match c:
    case Sl.Choice{k, _}:
      k

def Choices.names(cs: List<&2, Sl.Choice>) -> List<&2, Name()>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Choice.name(c), Choices.names(rest)}

# the name k is of no kept hole, or it is in js, and no def of the names later has it
def Name.covered(+k: Name(), js: List<&2, Name()>, later: List<&2, Name()>, ks: List<&2, Name()>, open: List<&2, Name()>) -> Bool:
  Bool.or(Bool.not(Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k))), Bool.and(Th.Names.has(js, k), Bool.not(Th.Names.has(later, k))))

# js has each hole of the names ks that the book has, and the book has none of them twice
def Names.cover(names: List<&2, Name()>, +js: List<&2, Name()>, +ks: List<&2, Name()>, +open: List<&2, Name()>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{k, +rest}:
      Bool.and(Name.covered(k, js, rest, ks, open), Names.cover(rest, js, ks, open))

# Bodies
# ------

def body_of(d: Maybe<Bk.Def>) -> Maybe<Bk.Term>:
  match d:
    case Some{Bk.Def{_, _, v, _}}:
      Some{v}
    case None{}:
      None{}

def get(ds: List<&2, Bk.Def>, +k: Name()) -> Maybe<Bk.Term>:
  body_of(Ev.Book.get(ds, k))

# what is known of the name k for the defs ds, which come later in the book, in two worlds
type Fact<-k: Name(), -ks: List<&2, Name()>, -names: List<&2, Name()>, -f1: List<&2, Bk.Def>, -f2: List<&2, Bk.Def>> is Data:
  Fact.out{e: {Th.Names.has(ks, k) == False{} : Bool}}
  Fact.past{e: {Th.Names.has(names, k) == False{} : Bool}}
  Fact.same{e: {get(f1, k) == get(f2, k) : Maybe<Bk.Term>}}

def Facts(cs: List<&2, Sl.Choice>, -ks: List<&2, Name()>, -open: List<&2, Name()>, -names: List<&2, Name()>, -f1: List<&2, Bk.Def>, -f2: List<&2, Bk.Def>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+c, rest}:
      Sigma<&2, &2, {Th.Names.has(open, Choice.name(c)) == True{} : Bool}, _ => Sigma<&2, &2, Fact<Choice.name(c), ks, names, f1, f2>, _ => Facts(rest, ks, open, names, f1, f2)>>

# from the choices
def body_is(-r: Maybe<Bk.Def>, d: Bk.Def, -v: Bk.Term, e: {r == Some{d} : Maybe<Bk.Def>}, h: {Sl.Def.body(d) == v : Bk.Term}) -> {body_of(r) == Some{v} : Maybe<Bk.Term>}:
  match d:
    case Bk.Def{n, T, b, o}:
      %Equal.sym(Maybe<Bk.Def>, r, Some{Bk.Def{n, T, b, o}}, e) : {body_of(_) == Some{v} : Maybe<Bk.Term>}
      Equal.cong(Bk.Term, Maybe<Bk.Term>, x => Some{x}, b, v, h)

def facts(cs: List<&2, Sl.Choice>, -ks: List<&2, Name()>, -i: S.Instance, -w1: List<&2, Bk.Term>, -w2: List<&2, Bk.Term>, -names: List<&2, Name()>, a: Sl.Choices.In(i, w1, cs), b: Sl.Choices.In(i, w2, cs)) -> Facts(cs, ks, Sl.Instance.open(i), names, D.Instance.fill(i, w1), D.Instance.fill(i, w2)):
  match cs a b:
    case Nil{} _ _:
      Unit{}
    case Con{Sl.Choice{+k, v}, rest} Tuple{Tuple{h, Tuple{d1, Tuple{e1, v1}}}, a} Tuple{Tuple{_, Tuple{d2, Tuple{e2, v2}}}, b}:
      (h, (Fact.same{Equal.trans(Maybe<Bk.Term>, get(D.Instance.fill(i, w1), k), Some{v}, get(D.Instance.fill(i, w2), k),
        body_is(Ev.Book.get(D.Instance.fill(i, w1), k), d1, v, e1, v1),
        Equal.sym(Maybe<Bk.Term>, get(D.Instance.fill(i, w2), k), Some{v}, body_is(Ev.Book.get(D.Instance.fill(i, w2), k), d2, v, e2, v2)))},
        facts(rest, ks, i, w1, w2, names, a, b)))

# One def on
# ----------

def or_r(p: Bool, -q: Bool, h: {Bool.or(p, q) == False{} : Bool}) -> {q == False{} : Bool}:
  match p:
    case True{}:
      K.ff({q == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      h

def not_f(q: Bool, h: {Bool.not(q) == True{} : Bool}) -> {q == False{} : Bool}:
  K.not.t(q, h)

# a covered hole is in js, and does not come again
def covered_in(-k: Name(), -js: List<&2, Name()>, -later: List<&2, Name()>, -ks: List<&2, Name()>, -open: List<&2, Name()>, h: {Name.covered(k, js, later, ks, open) == True{} : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool}, ho: {Th.Names.has(open, k) == True{} : Bool}) -> {Bool.and(Th.Names.has(js, k), Bool.not(Th.Names.has(later, k))) == True{} : Bool}:
  %ho : {Bool.or(Bool.not(Bool.and(True{}, _)), Bool.and(Th.Names.has(js, k), Bool.not(Th.Names.has(later, k)))) == True{} : Bool}
  %hk : {Bool.or(Bool.not(Bool.and(_, Th.Names.has(open, k))), Bool.and(Th.Names.has(js, k), Bool.not(Th.Names.has(later, k)))) == True{} : Bool}
  h

# the first def has the name n
def get_head(-n: Name(), -T: Bk.Term, -b: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, -k: Name(), e: {Sd.Name.is_eq(n, k) == True{} : Bool}) -> {get(Con{Bk.Def{n, T, b, o}, r}, k) == Some{b} : Maybe<Bk.Term>}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), True{}, e) : {body_of(Ev.Book.get.if(_, Bk.Def{n, T, b, o}, Ev.Book.get(r, k))) == Some{b} : Maybe<Bk.Term>}
  {==}

def get_rest(-n: Name(), -T: Bk.Term, -b: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, -k: Name(), e: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> {get(Con{Bk.Def{n, T, b, o}, r}, k) == get(r, k) : Maybe<Bk.Term>}:
  %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, e) : {body_of(Ev.Book.get.if(_, Bk.Def{n, T, b, o}, Ev.Book.get(r, k))) == get(r, k) : Maybe<Bk.Term>}
  {==}

def not_later(hk: Bool, +k: Name(), -ks: List<&2, Name()>, +js: List<&2, Name()>, +later: List<&2, Name()>, -open: List<&2, Name()>, -f1: List<&2, Bk.Def>, -f2: List<&2, Bk.Def>, +ek: {Th.Names.has(ks, k) == hk : Bool}, ho: {Th.Names.has(open, k) == True{} : Bool}, h: {Name.covered(k, js, later, ks, open) == True{} : Bool}) -> Fact<k, ks, later, f1, f2>:
  match hk:
    case False{}:
      Fact.out{ek}
    case True{}:
      Fact.past{not_f(Th.Names.has(later, k), K.and.r(Th.Names.has(js, k), Bool.not(Th.Names.has(later, k)), covered_in(k, js, later, ks, open, h, ek, ho)))}

def fact_on(
  b: Bool, +k: Name(), +n: Name(), +ks: List<&2, Name()>, +js: List<&2, Name()>, +later: List<&2, Name()>, -open: List<&2, Name()>, -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>,
  +e: {Sd.Name.is_eq(n, k) == b : Bool}, h: {Name.covered(n, js, later, ks, open) == True{} : Bool}, ho: {Th.Names.has(open, k) == True{} : Bool}, f: Fact<k, ks, Con{n, later}, Con{Bk.Def{n, T, b1, o}, r1}, Con{Bk.Def{n, T, b2, o}, r2}>
) -> Fact<k, ks, later, r1, r2>:
  match b f:
    case _ Fact.out{x}:
      Fact.out{x}
    case _ Fact.past{x}:
      Fact.past{or_r(Sd.Name.is_eq(n, k), Th.Names.has(later, k), x)}
    case False{} Fact.same{x}:
      Fact.same{Equal.trans(Maybe<Bk.Term>, get(r1, k), get(Con{Bk.Def{n, T, b1, o}, r1}, k), get(r2, k),
        Equal.sym(Maybe<Bk.Term>, get(Con{Bk.Def{n, T, b1, o}, r1}, k), get(r1, k), get_rest(n, T, b1, o, r1, k, e)),
        Equal.trans(Maybe<Bk.Term>, get(Con{Bk.Def{n, T, b1, o}, r1}, k), get(Con{Bk.Def{n, T, b2, o}, r2}, k), get(r2, k), x, get_rest(n, T, b2, o, r2, k, e)))}
    case True{} Fact.same{_}:
      not_later(Th.Names.has(ks, k), k, ks, js, later, open, r1, r2, {==}, ho, (%Nr.name.eq(n, k, e) : {Name.covered(_, js, later, ks, open) == True{} : Bool}; h))

def facts_on(
  cs: List<&2, Sl.Choice>, +n: Name(), +ks: List<&2, Name()>, +js: List<&2, Name()>, +later: List<&2, Name()>, -open: List<&2, Name()>, -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>,
  +h: {Name.covered(n, js, later, ks, open) == True{} : Bool}, f: Facts(cs, ks, open, Con{n, later}, Con{Bk.Def{n, T, b1, o}, r1}, Con{Bk.Def{n, T, b2, o}, r2})
) -> Facts(cs, ks, open, later, r1, r2):
  match cs f:
    case Nil{} _:
      Unit{}
    case Con{Sl.Choice{+k, _}, rest} Tuple{+ho, Tuple{f, fs}}:
      (ho, (fact_on(Sd.Name.is_eq(n, k), k, n, ks, js, later, open, T, o, b1, b2, r1, r2, {==}, h, ho, f),
        facts_on(rest, n, ks, js, later, open, T, o, b1, b2, r1, r2, h, fs)))

# The first def
# -------------

def some_of(m: Maybe<Bk.Term>, d: Bk.Term) -> Bk.Term:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def fact_head(
  -k: Name(), +n: Name(), -ks: List<&2, Name()>, +later: List<&2, Name()>, -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>,
  +e: {Sd.Name.is_eq(n, k) == True{} : Bool}, hk: {Th.Names.has(ks, k) == True{} : Bool}, f: Fact<k, ks, Con{n, later}, Con{Bk.Def{n, T, b1, o}, r1}, Con{Bk.Def{n, T, b2, o}, r2}>
) -> {b1 == b2 : Bk.Term}:
  match f:
    case Fact.out{x}:
      K.ff({b1 == b2 : Bk.Term}, Equal.trans(Bool, False{}, Th.Names.has(ks, k), True{}, Equal.sym(Bool, Th.Names.has(ks, k), False{}, x), hk))
    case Fact.past{x}:
      K.ff({b1 == b2 : Bk.Term}, Equal.sym(Bool, True{}, False{}, (%e : {Bool.or(_, Th.Names.has(later, k)) == False{} : Bool}; x)))
    case Fact.same{x}:
      Equal.cong(Maybe<Bk.Term>, Bk.Term, m => some_of(m, b1), Some{b1}, Some{b2},
        Equal.trans(Maybe<Bk.Term>, Some{b1}, get(Con{Bk.Def{n, T, b1, o}, r1}, k), Some{b2}, Equal.sym(Maybe<Bk.Term>, get(Con{Bk.Def{n, T, b1, o}, r1}, k), Some{b1}, get_head(n, T, b1, o, r1, k, e)),
          Equal.trans(Maybe<Bk.Term>, get(Con{Bk.Def{n, T, b1, o}, r1}, k), get(Con{Bk.Def{n, T, b2, o}, r2}, k), Some{b2}, x, get_head(n, T, b2, o, r2, k, e))))

# swap an equality of names
def eq_back(+k: Name(), +n: Name(), e: {Sd.Name.is_eq(k, n) == True{} : Bool}) -> {Sd.Name.is_eq(n, k) == True{} : Bool}:
  %Equal.sym(Name(), k, n, Nr.name.eq(k, n, e)) : {Sd.Name.is_eq(n, _) == True{} : Bool}
  Nr.name.refl(n)

def facts_head.at(
  b: Bool, +k: Name(), +n: Name(), -ks: List<&2, Name()>, +later: List<&2, Name()>, -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>, -more: List<&2, Name()>,
  +e: {Sd.Name.is_eq(k, n) == b : Bool}, hk: {Th.Names.has(ks, n) == True{} : Bool}, hj: {Bool.or(Sd.Name.is_eq(k, n), Th.Names.has(more, n)) == True{} : Bool},
  f: Fact<k, ks, Con{n, later}, Con{Bk.Def{n, T, b1, o}, r1}, Con{Bk.Def{n, T, b2, o}, r2}>,
  g: {Th.Names.has(more, n) == True{} : Bool} -> {b1 == b2 : Bk.Term}
) -> {b1 == b2 : Bk.Term}:
  match b:
    case True{}:
      fact_head(k, n, ks, later, T, o, b1, b2, r1, r2, eq_back(k, n, e), (%Equal.sym(Name(), k, n, Nr.name.eq(k, n, e)) : {Th.Names.has(ks, _) == True{} : Bool}; hk), f)
    case False{}:
      g((%e : {Bool.or(_, Th.Names.has(more, n)) == True{} : Bool}; hj))

# the body of a hole that is in the choices is the same in both
def facts_head(
  cs: List<&2, Sl.Choice>, +n: Name(), -ks: List<&2, Name()>, -open: List<&2, Name()>, +later: List<&2, Name()>, -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>,
  +hk: {Th.Names.has(ks, n) == True{} : Bool}, hj: {Th.Names.has(Choices.names(cs), n) == True{} : Bool}, f: Facts(cs, ks, open, Con{n, later}, Con{Bk.Def{n, T, b1, o}, r1}, Con{Bk.Def{n, T, b2, o}, r2})
) -> {b1 == b2 : Bk.Term}:
  match cs f:
    case Nil{} _:
      K.ff({b1 == b2 : Bk.Term}, hj)
    case Con{Sl.Choice{+k, _}, +rest} Tuple{_, Tuple{f, fs}}:
      facts_head.at(Sd.Name.is_eq(k, n), k, n, ks, later, T, o, b1, b2, r1, r2, Choices.names(rest), {==}, hk, hj, f,
        h => facts_head(rest, n, ks, open, later, T, o, b1, b2, r1, r2, hk, h, fs))

# The kept part of the book
# -------------------------

def shut_at(b: Bool, -x: Bk.Term, -r: Bk.Term, -v: Bk.Term, -c: Bool, h: {Bool.or(b, c) == False{} : Bool}, g: {c == False{} : Bool} -> {r == v : Bk.Term}) -> {D.World.body.if(b, x, r) == v : Bk.Term}:
  match b:
    case True{}:
      K.ff({x == v : Bk.Term}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      g(h)

# a def that is no hole keeps its body
def shut_body(open: List<&2, Name()>, world: List<&2, Bk.Term>, +k: Name(), -v: Bk.Term, h: {Th.Names.has(open, k) == False{} : Bool}) -> {D.World.body(open, world, k, v) == v : Bk.Term}:
  match open world:
    case Nil{} _:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+n, names} Con{x, xs}:
      shut_at(Sd.Name.is_eq(n, k), x, D.World.body(names, xs, k, v), v, Th.Names.has(names, k), h, g => shut_body(names, xs, k, v, g))

def def_same(-k: Name(), -T: Bk.Term, -o: Bool, -b1: Bk.Term, -b2: Bk.Term, e: {b1 == b2 : Bk.Term}) -> {Bk.Def{k, T, b1, o} == Bk.Def{k, T, b2, o} : Bk.Def}:
  Equal.cong(Bk.Term, Bk.Def, x => Bk.Def{k, T, x, o}, b1, b2, e)

def bodies(
  a: Bool, +cs: List<&2, Sl.Choice>, +open: List<&2, Name()>, +w1: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>, +n: Name(), -ks: List<&2, Name()>, +later: List<&2, Name()>, -T: Bk.Term, -o: Bool, -v: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>,
  +ea: {Th.Names.has(open, n) == a : Bool}, +hk: {Th.Names.has(ks, n) == True{} : Bool}, h: {Name.covered(n, Choices.names(cs), later, ks, open) == True{} : Bool},
  f: Facts(cs, ks, open, Con{n, later}, Con{Bk.Def{n, T, D.World.body(open, w1, n, v), o}, r1}, Con{Bk.Def{n, T, D.World.body(open, w2, n, v), o}, r2})
) -> {D.World.body(open, w1, n, v) == D.World.body(open, w2, n, v) : Bk.Term}:
  match a:
    case False{}:
      Equal.trans(Bk.Term, D.World.body(open, w1, n, v), v, D.World.body(open, w2, n, v), shut_body(open, w1, n, v, ea),
        Equal.sym(Bk.Term, D.World.body(open, w2, n, v), v, shut_body(open, w2, n, v, ea)))
    case True{}:
      facts_head(cs, n, ks, open, later, T, o, D.World.body(open, w1, n, v), D.World.body(open, w2, n, v), r1, r2, hk,
        K.and.l(Th.Names.has(Choices.names(cs), n), Bool.not(Th.Names.has(later, n)), covered_in(n, Choices.names(cs), later, ks, open, h, hk, ea)), f)

def kept(
  a: Bool, +cs: List<&2, Sl.Choice>, +open: List<&2, Name()>, +w1: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>, +n: Name(), -ks: List<&2, Name()>, +later: List<&2, Name()>, -T: Bk.Term, -o: Bool, -v: Bk.Term, -r1: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>, -s1: List<&2, Bk.Def>, -s2: List<&2, Bk.Def>,
  +ea: {Th.Names.has(ks, n) == a : Bool}, h: {Name.covered(n, Choices.names(cs), later, ks, open) == True{} : Bool},
  f: Facts(cs, ks, open, Con{n, later}, Con{Bk.Def{n, T, D.World.body(open, w1, n, v), o}, r1}, Con{Bk.Def{n, T, D.World.body(open, w2, n, v), o}, r2}), e: {s1 == s2 : List<&2, Bk.Def>}
) -> {D.Defs.keep.if(a, Bk.Def{n, T, D.World.body(open, w1, n, v), o}, s1) == D.Defs.keep.if(a, Bk.Def{n, T, D.World.body(open, w2, n, v), o}, s2) : List<&2, Bk.Def>}:
  match a:
    case False{}:
      e
    case True{}:
      %e : {Con{Bk.Def{n, T, D.World.body(open, w1, n, v), o}, s1} == Con{Bk.Def{n, T, D.World.body(open, w2, n, v), o}, _} : List<&2, Bk.Def>}
      Equal.cong(Bk.Def, List<&2, Bk.Def>, d => Con{d, s1}, Bk.Def{n, T, D.World.body(open, w1, n, v), o}, Bk.Def{n, T, D.World.body(open, w2, n, v), o},
        def_same(n, T, o, D.World.body(open, w1, n, v), D.World.body(open, w2, n, v), bodies(Th.Names.has(open, n), cs, open, w1, w2, n, ks, later, T, o, v, r1, r2, {==}, ea, h, f)))

# the kept defs are the same in both worlds
def same(
  ds: List<&2, Bk.Def>, +cs: List<&2, Sl.Choice>, +open: List<&2, Name()>, +ks: List<&2, Name()>, +w1: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>,
  +h: {Names.cover(Sl.Defs.names(ds), Choices.names(cs), ks, open) == True{} : Bool}, +f: Facts(cs, ks, open, Sl.Defs.names(ds), D.Defs.fill(ds, open, w1), D.Defs.fill(ds, open, w2))
) -> {D.Defs.keep(D.Defs.fill(ds, open, w1), ks) == D.Defs.keep(D.Defs.fill(ds, open, w2), ks) : List<&2, Bk.Def>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +later = Sl.Defs.names(rest)
      +js = Choices.names(cs)
      +h1 = K.and.l(Name.covered(n, js, later, ks, open), Names.cover(later, js, ks, open), h)
      kept(Th.Names.has(ks, n), cs, open, w1, w2, n, ks, later, T, o, v, D.Defs.fill(rest, open, w1), D.Defs.fill(rest, open, w2),
        D.Defs.keep(D.Defs.fill(rest, open, w1), ks), D.Defs.keep(D.Defs.fill(rest, open, w2), ks), {==}, h1, f,
        same(rest, cs, open, ks, w1, w2, K.and.r(Name.covered(n, js, later, ks, open), Names.cover(later, js, ks, open), h),
          facts_on(cs, n, ks, js, later, open, T, o, D.World.body(open, w1, n, v), D.World.body(open, w2, n, v), D.Defs.fill(rest, open, w1), D.Defs.fill(rest, open, w2), h1, f)))

# The cut
# -------

# js covers the holes of the part ks of the book of the instance
def Cut.covers(i: S.Instance, js: List<&2, Name()>, ks: List<&2, Name()>) -> Bool:
  match i:
    case S.Instance{ds, open}:
      Names.cover(Sl.Defs.names(ds), js, ks, open)

def part_same(
  i: S.Instance, +cs: List<&2, Sl.Choice>, +ks: List<&2, Name()>, +w1: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>, h: {Cut.covers(i, Choices.names(cs), ks) == True{} : Bool}, a: Sl.Choices.In(i, w1, cs), b: Sl.Choices.In(i, w2, cs)
) -> {D.Defs.keep(D.Instance.fill(i, w1), ks) == D.Defs.keep(D.Instance.fill(i, w2), ks) : List<&2, Bk.Def>}:
  match i:
    case S.Instance{+ds, +open}:
      same(ds, cs, open, ks, w1, w2, h, facts(cs, ks, S.Instance{ds, open}, w1, w2, Sl.Defs.names(ds), a, b))

# The choices of a world
# ----------------------

def Def.choice(a: Bool, k: Name(), v: Bk.Term, rest: List<&2, Sl.Choice>) -> List<&2, Sl.Choice>:
  match a:
    case True{}:
      Con{Sl.Choice{k, v}, rest}
    case False{}:
      rest

# the bodies that the filled defs have for the holes of the names ks
def Defs.choices(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +open: List<&2, Name()>) -> List<&2, Sl.Choice>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, v, _}, rest}:
      Def.choice(Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), k, v, Defs.choices(rest, ks, open))

# no name of the list is there twice
def Names.once(names: List<&2, Name()>) -> Bool:
  match names:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      Bool.and(Bool.not(Th.Names.has(rest, k)), Names.once(rest))

def has_more(a: Bool, +k: Name(), -v: Bk.Term, -cs: List<&2, Sl.Choice>, +n: Name(), h: {Th.Names.has(Choices.names(cs), n) == True{} : Bool}) -> {Th.Names.has(Choices.names(Def.choice(a, k, v, cs)), n) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      %Equal.sym(Bool, Th.Names.has(Choices.names(cs), n), True{}, h) : {Bool.or(Sd.Name.is_eq(k, n), _) == True{} : Bool}
      K.or.t(Sd.Name.is_eq(k, n))

# more choices cover no less
def covered_more(b: Bool, d: Bool, a: Bool, +k: Name(), -v: Bk.Term, -cs: List<&2, Sl.Choice>, +n: Name(), -later: List<&2, Name()>, -ks: List<&2, Name()>, -open: List<&2, Name()>,
  +eb: {Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n)) == b : Bool}, +ed: {Th.Names.has(Choices.names(cs), n) == d : Bool}, h: {Name.covered(n, Choices.names(cs), later, ks, open) == True{} : Bool}) -> {Name.covered(n, Choices.names(Def.choice(a, k, v, cs)), later, ks, open) == True{} : Bool}:
  match b d:
    case False{} _:
      %Equal.sym(Bool, Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n)), False{}, eb) : {Bool.or(Bool.not(_), Bool.and(Th.Names.has(Choices.names(Def.choice(a, k, v, cs)), n), Bool.not(Th.Names.has(later, n)))) == True{} : Bool}
      {==}
    case True{} True{}:
      %Equal.sym(Bool, Th.Names.has(Choices.names(Def.choice(a, k, v, cs)), n), True{}, has_more(a, k, v, cs, n, ed)) : {Bool.or(Bool.not(Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n))), Bool.and(_, Bool.not(Th.Names.has(later, n)))) == True{} : Bool}
      %ed : {Bool.or(Bool.not(Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n))), Bool.and(_, Bool.not(Th.Names.has(later, n)))) == True{} : Bool}
      h
    case True{} False{}:
      K.ff({Name.covered(n, Choices.names(Def.choice(a, k, v, cs)), later, ks, open) == True{} : Bool},
        (%ed : {Bool.and(_, Bool.not(Th.Names.has(later, n))) == True{} : Bool};
         %eb : {Bool.or(Bool.not(_), Bool.and(Th.Names.has(Choices.names(cs), n), Bool.not(Th.Names.has(later, n)))) == True{} : Bool};
         h))

def cover_more(names: List<&2, Name()>, +a: Bool, +k: Name(), -v: Bk.Term, +cs: List<&2, Sl.Choice>, +ks: List<&2, Name()>, +open: List<&2, Name()>, +h: {Names.cover(names, Choices.names(cs), ks, open) == True{} : Bool}) -> {Names.cover(names, Choices.names(Def.choice(a, k, v, cs)), ks, open) == True{} : Bool}:
  match names:
    case Nil{}:
      {==}
    case Con{+n, +later}:
      +h1 = K.and.l(Name.covered(n, Choices.names(cs), later, ks, open), Names.cover(later, Choices.names(cs), ks, open), h)
      +h2 = K.and.r(Name.covered(n, Choices.names(cs), later, ks, open), Names.cover(later, Choices.names(cs), ks, open), h)
      Equal.trans(Bool, Bool.and(Name.covered(n, Choices.names(Def.choice(a, k, v, cs)), later, ks, open), Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), Bool.and(True{}, Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), True{},
        Equal.cong(Bool, Bool, x => Bool.and(x, Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), Name.covered(n, Choices.names(Def.choice(a, k, v, cs)), later, ks, open), True{},
          covered_more(Bool.and(Th.Names.has(ks, n), Th.Names.has(open, n)), Th.Names.has(Choices.names(cs), n), a, k, v, cs, n, later, ks, open, {==}, {==}, h1)),
        cover_more(later, a, k, v, cs, ks, open, h2))

# the choice of the def itself
def covered_here(a: Bool, +k: Name(), -v: Bk.Term, -cs: List<&2, Sl.Choice>, -later: List<&2, Name()>, -ks: List<&2, Name()>, -open: List<&2, Name()>,
  ea: {Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)) == a : Bool}, h: {Bool.not(Th.Names.has(later, k)) == True{} : Bool}) -> {Name.covered(k, Choices.names(Def.choice(a, k, v, cs)), later, ks, open) == True{} : Bool}:
  match a:
    case False{}:
      %Equal.sym(Bool, Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), False{}, ea) : {Bool.or(Bool.not(_), Bool.and(Th.Names.has(Choices.names(cs), k), Bool.not(Th.Names.has(later, k)))) == True{} : Bool}
      {==}
    case True{}:
      %Equal.sym(Bool, Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), True{}, ea) : {Bool.or(Bool.not(_), Bool.and(Bool.or(Sd.Name.is_eq(k, k), Th.Names.has(Choices.names(cs), k)), Bool.not(Th.Names.has(later, k)))) == True{} : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nr.name.refl(k)) : {Bool.and(Bool.or(_, Th.Names.has(Choices.names(cs), k)), Bool.not(Th.Names.has(later, k))) == True{} : Bool}
      h

def choices_cover(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +open: List<&2, Name()>, +h: {Names.once(Sl.Defs.names(ds)) == True{} : Bool}) -> {Names.cover(Sl.Defs.names(ds), Choices.names(Defs.choices(ds, ks, open)), ks, open) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, +v, o}, +rest}:
      +a = Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k))
      +cs = Defs.choices(rest, ks, open)
      +later = Sl.Defs.names(rest)
      Equal.trans(Bool, Bool.and(Name.covered(k, Choices.names(Def.choice(a, k, v, cs)), later, ks, open), Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), Bool.and(True{}, Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), True{},
        Equal.cong(Bool, Bool, x => Bool.and(x, Names.cover(later, Choices.names(Def.choice(a, k, v, cs)), ks, open)), Name.covered(k, Choices.names(Def.choice(a, k, v, cs)), later, ks, open), True{},
          covered_here(a, k, v, cs, later, ks, open, {==}, K.and.l(Bool.not(Th.Names.has(later, k)), Names.once(later), h))),
        cover_more(later, a, k, v, cs, ks, open, choices_cover(rest, ks, open, K.and.r(Bool.not(Th.Names.has(later, k)), Names.once(later), h))))

# each choice of a world is one that the world has
def Finds(-F: List<&2, Bk.Def>, ds: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Sigma<&2, &2, {Ev.Book.get(F, L.Def.name(d)) == Some{d} : Maybe<Bk.Def>}, _ => Finds(F, rest)>

def not_has(p: Bool, -q: Bool, h: {Bool.not(Bool.or(p, q)) == True{} : Bool}) -> {p == False{} : Bool}:
  match p:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def not_has_r(p: Bool, -q: Bool, h: {Bool.not(Bool.or(p, q)) == True{} : Bool}) -> {Bool.not(q) == True{} : Bool}:
  match p:
    case True{}:
      K.ff({Bool.not(q) == True{} : Bool}, h)
    case False{}:
      h

def eq_swap(b: Bool, +a: Name(), +c: Name(), +e: {Sd.Name.is_eq(a, c) == b : Bool}, h: {Sd.Name.is_eq(c, a) == False{} : Bool}) -> {Sd.Name.is_eq(a, c) == False{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      K.ff({Sd.Name.is_eq(a, c) == False{} : Bool}, Equal.trans(Bool, False{}, Sd.Name.is_eq(c, a), True{}, Equal.sym(Bool, Sd.Name.is_eq(c, a), False{}, h), eq_back(a, c, e)))

# one more def before them, of another name
def finds_more(ds: List<&2, Bk.Def>, +n: Name(), -T: Bk.Term, -v: Bk.Term, -o: Bool, -F: List<&2, Bk.Def>, +h: {Bool.not(Th.Names.has(Sl.Defs.names(ds), n)) == True{} : Bool}, f: Finds(F, ds)) -> Finds(Con{Bk.Def{n, T, v, o}, F}, ds):
  match ds f:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, T2, v2, o2}, +rest} Tuple{e, f}:
      ((%Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, eq_swap(Sd.Name.is_eq(n, k), n, k, {==}, not_has(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), h))) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(F, k)) == Some{Bk.Def{k, T2, v2, o2}} : Maybe<Bk.Def>}; e),
        finds_more(rest, n, T, v, o, F, not_has_r(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), h), f))

def finds(ds: List<&2, Bk.Def>, +h: {Names.once(Sl.Defs.names(ds)) == True{} : Bool}) -> Finds(ds, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, +T, +v, +o}, +rest}:
      +later = Sl.Defs.names(rest)
      ((%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Nr.name.refl(n)) : {Ev.Book.get.if(_, Bk.Def{n, T, v, o}, Ev.Book.get(rest, n)) == Some{Bk.Def{n, T, v, o}} : Maybe<Bk.Def>}; {==}),
        finds_more(rest, n, T, v, o, rest, K.and.l(Bool.not(Th.Names.has(later, n)), Names.once(later), h), finds(rest, K.and.r(Bool.not(Th.Names.has(later, n)), Names.once(later), h))))

def choice_in(a: Bool, +i: S.Instance, -w: List<&2, Bk.Term>, -k: Name(), +k2: Name(), +T: Bk.Term, +v: Bk.Term, +o: Bool, -cs: List<&2, Sl.Choice>, +ks: List<&2, Name()>, e: {Bool.and(Th.Names.has(ks, k2), Th.Names.has(Sl.Instance.open(i), k2)) == a : Bool},
  f: {Ev.Book.get(D.Instance.fill(i, w), k2) == Some{Bk.Def{k2, T, v, o}} : Maybe<Bk.Def>}, r: Sl.Choices.In(i, w, cs)) -> Sl.Choices.In(i, w, Def.choice(a, k2, v, cs)):
  match a:
    case False{}:
      r
    case True{}:
      ((K.and.r(Th.Names.has(ks, k2), Th.Names.has(Sl.Instance.open(i), k2), e), (Bk.Def{k2, T, v, o}, (f, {==}))), r)

def choices_in(ds: List<&2, Bk.Def>, +i: S.Instance, -w: List<&2, Bk.Term>, +ks: List<&2, Name()>, +open: List<&2, Name()>, +eo: {open == Sl.Instance.open(i) : List<&2, Name()>}, f: Finds(D.Instance.fill(i, w), ds)) -> Sl.Choices.In(i, w, Defs.choices(ds, ks, open)):
  match ds f:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest} Tuple{e, f}:
      choice_in(Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), i, w, k, k, T, v, o, Defs.choices(rest, ks, open), ks,
        (%eo : {Bool.and(Th.Names.has(ks, k), Th.Names.has(_, k)) == Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)) : Bool}; {==}), e, choices_in(rest, i, w, ks, open, eo, f))

def names_fill(ds: List<&2, Bk.Def>, +open: List<&2, Name()>, +w: List<&2, Bk.Term>) -> {Sl.Defs.names(ds) == Sl.Defs.names(D.Defs.fill(ds, open, w)) : List<&2, Name()>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Equal.cong(List<&2, Name()>, List<&2, Name()>, x => Con{k, x}, Sl.Defs.names(rest), Sl.Defs.names(D.Defs.fill(rest, open, w)), names_fill(rest, open, w))

# each choice is of an open def of the book, and no hole is named twice
def Opens(open: List<&2, Name()>, left: List<&2, Name()>, ds: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Sigma<&2, &2, {Th.Names.has(open, L.Def.name(d)) == Th.Names.has(left, L.Def.name(d)) : Bool}, _ => Opens(open, left, rest)>

def Named(names: List<&2, Name()>, ds: List<&2, Bk.Def>) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{+d, rest}:
      Sigma<&2, &2, {Th.Names.has(names, L.Def.name(d)) == True{} : Bool}, _ => Named(names, rest)>

def opens(ds: List<&2, Bk.Def>, +open: List<&2, Name()>) -> Opens(open, open, ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{_, rest}:
      ({==}, opens(rest, open))

def named_more(ds: List<&2, Bk.Def>, +n: Name(), +names: List<&2, Name()>, f: Named(names, ds)) -> Named(Con{n, names}, ds):
  match ds f:
    case Nil{} _:
      Unit{}
    case Con{+d, rest} Tuple{e, f}:
      ((%Equal.sym(Bool, Th.Names.has(names, L.Def.name(d)), True{}, e) : {Bool.or(Sd.Name.is_eq(n, L.Def.name(d)), _) == True{} : Bool}; K.or.t(Sd.Name.is_eq(n, L.Def.name(d)))), named_more(rest, n, names, f))

def named(ds: List<&2, Bk.Def>) -> Named(Sl.Defs.names(ds), ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+n, T, v, o}, +rest}:
      ((%Equal.sym(Bool, Sd.Name.is_eq(n, n), True{}, Nr.name.refl(n)) : {Bool.or(_, Th.Names.has(Sl.Defs.names(rest), n)) == True{} : Bool}; {==}), named_more(rest, n, Sl.Defs.names(rest), named(rest)))

# a name that is dropped is not another one
def drop_if(b: Bool, +j: Name(), +n: Name(), +k: Name(), +rest: List<&2, Name()>, -left: List<&2, Name()>, +eb: {Sd.Name.is_eq(j, n) == b : Bool}, ne: {Sd.Name.is_eq(n, k) == False{} : Bool}, ih: {Th.Names.has(left, k) == Th.Names.has(rest, k) : Bool}) ->
  {Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(left, k)) == Th.Names.has(Sl.Names.drop.if(b, j, rest), k) : Bool}:
  match b:
    case False{}:
      %ih : {Bool.or(Sd.Name.is_eq(j, k), Th.Names.has(left, k)) == Bool.or(Sd.Name.is_eq(j, k), _) : Bool}
      {==}
    case True{}:
      %Equal.sym(Name(), j, n, Nr.name.eq(j, n, eb)) : {Bool.or(Sd.Name.is_eq(_, k), Th.Names.has(left, k)) == Th.Names.has(rest, k) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(n, k), False{}, ne) : {Bool.or(_, Th.Names.has(left, k)) == Th.Names.has(rest, k) : Bool}
      ih

def drop_has(left: List<&2, Name()>, +n: Name(), +k: Name(), +ne: {Sd.Name.is_eq(n, k) == False{} : Bool}) -> {Th.Names.has(left, k) == Th.Names.has(Sl.Names.drop(left, n), k) : Bool}:
  match left:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      drop_if(Sd.Name.is_eq(j, n), j, n, k, Sl.Names.drop(rest, n), rest, {==}, ne, drop_has(rest, n, k, ne))

def opens_drop(ds: List<&2, Bk.Def>, +n: Name(), +open: List<&2, Name()>, +left: List<&2, Name()>, +h: {Bool.not(Th.Names.has(Sl.Defs.names(ds), n)) == True{} : Bool}, f: Opens(open, left, ds)) -> Opens(open, Sl.Names.drop(left, n), ds):
  match ds f:
    case Nil{} _:
      Unit{}
    case Con{Bk.Def{+k, T, v, o}, +rest} Tuple{e, f}:
      (Equal.trans(Bool, Th.Names.has(open, k), Th.Names.has(left, k), Th.Names.has(Sl.Names.drop(left, n), k), e,
          drop_has(left, n, k, eq_swap(Sd.Name.is_eq(n, k), n, k, {==}, not_has(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), h)))),
        opens_drop(rest, n, open, left, not_has_r(Sd.Name.is_eq(k, n), Th.Names.has(Sl.Defs.names(rest), n), h), f))

def choice_fit(a: Bool, +k: Name(), +v: Bk.Term, -cs: List<&2, Sl.Choice>, +ks: List<&2, Name()>, +open: List<&2, Name()>, +left: List<&2, Name()>, +names: List<&2, Name()>, ea: {Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)) == a : Bool},
  eo: {Th.Names.has(open, k) == Th.Names.has(left, k) : Bool}, en: {Th.Names.has(names, k) == True{} : Bool}, r1: {Sl.Choices.fit(cs, left, names) == True{} : Bool}, r2: {Sl.Choices.fit(cs, Sl.Names.drop(left, k), names) == True{} : Bool}) ->
  {Sl.Choices.fit(Def.choice(a, k, v, cs), left, names) == True{} : Bool}:
  match a:
    case False{}:
      r1
    case True{}:
      %Equal.sym(Bool, Th.Names.has(left, k), True{}, (%eo : {_ == True{} : Bool}; K.and.r(Th.Names.has(ks, k), Th.Names.has(open, k), ea))) : {Bool.and(Bool.and(_, Th.Names.has(names, k)), Sl.Choices.fit(cs, Sl.Names.drop(left, k), names)) == True{} : Bool}
      %Equal.sym(Bool, Th.Names.has(names, k), True{}, en) : {Bool.and(_, Sl.Choices.fit(cs, Sl.Names.drop(left, k), names)) == True{} : Bool}
      r2

def choices_fit(ds: List<&2, Bk.Def>, +ks: List<&2, Name()>, +open: List<&2, Name()>, +left: List<&2, Name()>, +names: List<&2, Name()>, +h: {Names.once(Sl.Defs.names(ds)) == True{} : Bool}, +f: Opens(open, left, ds), +g: Named(names, ds)) ->
  {Sl.Choices.fit(Defs.choices(ds, ks, open), left, names) == True{} : Bool}:
  match ds f g:
    case Nil{} _ _:
      {==}
    case Con{Bk.Def{+k, T, +v, o}, +rest} Tuple{e, +f} Tuple{en, +g}:
      +later = Sl.Defs.names(rest)
      +h1 = K.and.l(Bool.not(Th.Names.has(later, k)), Names.once(later), h)
      +h2 = K.and.r(Bool.not(Th.Names.has(later, k)), Names.once(later), h)
      choice_fit(Bool.and(Th.Names.has(ks, k), Th.Names.has(open, k)), k, v, Defs.choices(rest, ks, open), ks, open, left, names, {==}, e, en,
        choices_fit(rest, ks, open, left, names, h2, f, g), choices_fit(rest, ks, open, Sl.Names.drop(left, k), names, h2, opens_drop(rest, k, open, left, h1, f), g))

# The cut of a refusal
# --------------------

# the letter that the core gave in one try, in the closed part ks of the book, is that of each world with the
# same bodies for the holes of that part
def Rest(ds: List<&2, Bk.Def>, ks: List<&2, Name()>, k: Name(), b: Word(8n)) -> Type:
  Sigma<{Sl.Defs.within(ds, ks) == True{} : Bool}, _ => Sigma<Nat, j => Sigma<Sl.Def.at(ds, j, k), _ => Sl.Told<ds, j, b>>>>

def refused(
  +i: S.Instance, +w1: List<&2, Bk.Term>, +cs: List<&2, Sl.Choice>, +ks: List<&2, Name()>, -k: Name(), -b: Word(8n),
  h: {Cut.covers(i, Choices.names(cs), ks) == True{} : Bool}, fit: Sl.Choices.Fit(i, cs), a: Sl.Choices.In(i, w1, cs),
  told: Rest(D.Defs.keep(D.Instance.fill(i, w1), ks), ks, k, b)
) -> Sl.Answered.All(i, cs, k, b):
  (fit, +w2 => c => (ks, (%part_same(i, cs, ks, w1, w2, h, a, c) : Rest(_, ks, k, b); told)))

# the choices of the world w for the holes of ks
def Cut.choices(i: S.Instance, w: List<&2, Bk.Term>, ks: List<&2, Name()>) -> List<&2, Sl.Choice>:
  match i:
    case S.Instance{ds, +open}:
      Defs.choices(D.Defs.fill(ds, open, w), ks, open)

def Cut.once(i: S.Instance) -> Bool:
  match i:
    case S.Instance{ds, _}:
      Names.once(Sl.Defs.names(ds))

# the same with these choices: all that a try has to give. No name may be twice in the book
def tried(
  i: S.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, Name()>, -k: Name(), -b: Word(8n), +h: {Cut.once(i) == True{} : Bool},
  told: Rest(D.Defs.keep(D.Instance.fill(i, w), ks), ks, k, b)
) -> Sl.Answered.All(i, Cut.choices(i, w, ks), k, b):
  match i:
    case S.Instance{+ds, +open}:
      +F = D.Defs.fill(ds, open, w)
      +en = names_fill(ds, open, w)
      +once = {(%en : {Names.once(_) == True{} : Bool}; h) : {Names.once(Sl.Defs.names(F)) == True{} : Bool}}
      refused(S.Instance{ds, open}, w, Defs.choices(F, ks, open), ks, k, b,
        (%Equal.sym(List<&2, Name()>, Sl.Defs.names(ds), Sl.Defs.names(F), en) : {Names.cover(_, Choices.names(Defs.choices(F, ks, open)), ks, open) == True{} : Bool}; choices_cover(F, ks, open, once)),
        (%Equal.sym(List<&2, Name()>, Sl.Defs.names(ds), Sl.Defs.names(F), en) : {Sl.Choices.fit(Defs.choices(F, ks, open), open, _) == True{} : Bool}; choices_fit(F, ks, open, open, Sl.Defs.names(F), once, opens(F, open), named(F))),
        choices_in(F, S.Instance{ds, open}, w, ks, open, {==}, finds(F, once)), told)

# each world with the choices of w has the same defs of the names ks
def kept_same(i: S.Instance, +w: List<&2, Bk.Term>, +w2: List<&2, Bk.Term>, +ks: List<&2, Name()>, +h: {Cut.once(i) == True{} : Bool}, c: Sl.Choices.In(i, w2, Cut.choices(i, w, ks))) ->
  {D.Defs.keep(D.Instance.fill(i, w), ks) == D.Defs.keep(D.Instance.fill(i, w2), ks) : List<&2, Bk.Def>}:
  match i:
    case S.Instance{+ds, +open}:
      +F = D.Defs.fill(ds, open, w)
      +en = names_fill(ds, open, w)
      +once = {(%en : {Names.once(_) == True{} : Bool}; h) : {Names.once(Sl.Defs.names(F)) == True{} : Bool}}
      part_same(S.Instance{ds, open}, Defs.choices(F, ks, open), ks, w, w2,
        (%Equal.sym(List<&2, Name()>, Sl.Defs.names(ds), Sl.Defs.names(F), en) : {Names.cover(_, Choices.names(Defs.choices(F, ks, open)), ks, open) == True{} : Bool}; choices_cover(F, ks, open, once)),
        choices_in(F, S.Instance{ds, open}, w, ks, open, {==}, finds(F, once)), c)

# the choices of w are open defs of the book
def choices_ok(i: S.Instance, +w: List<&2, Bk.Term>, +ks: List<&2, Name()>, +h: {Cut.once(i) == True{} : Bool}) -> Sl.Choices.Fit(i, Cut.choices(i, w, ks)):
  match i:
    case S.Instance{+ds, +open}:
      +F = D.Defs.fill(ds, open, w)
      +en = names_fill(ds, open, w)
      +once = {(%en : {Names.once(_) == True{} : Bool}; h) : {Names.once(Sl.Defs.names(F)) == True{} : Bool}}
      %Equal.sym(List<&2, Name()>, Sl.Defs.names(ds), Sl.Defs.names(F), en) : {Sl.Choices.fit(Defs.choices(F, ks, open), open, _) == True{} : Bool}
      choices_fit(F, ks, open, open, Sl.Defs.names(F), once, opens(F, open), named(F))
