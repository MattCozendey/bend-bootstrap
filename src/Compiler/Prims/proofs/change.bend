# Prims: what an answer comes from
# ================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./same.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F
import ./sound.bend as So
import ./depth.bend as D

# The names that a def calls
# --------------------------

# what Same says of one name
def One(-m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  Either<&2, &2, {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>},
    Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, _ => Sp.Same(m, t, u, Sp.Def.names(Nm.Trie.get(Bk.Def, k, t)))>>

def tl(ns: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def add.same.if(same: Bool, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -x: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -more: Unit -> List<&2, List<&2, Word(8n)>>,
  hx: One(m, t, u, x), hr: Sp.Same(1n+m, t, u, rest), hm: Sp.Same(1n+m, t, u, more(Unit{}))) -> Sp.Same(1n+m, t, u, Pm.Names.add.if(same, x, rest, more)):
  match same:
    case True{}:
      (hx, hr)
    case False{}:
      (hx, hm)

def add.same(-m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, xs: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, h: Sp.Same(1n+m, t, u, xs), g: One(m, t, u, n)) -> Sp.Same(1n+m, t, u, Pm.Names.add(xs, n)):
  match xs:
    case Nil{}:
      (g, Unit{})
    case Con{+x, +rest}:
      (hx, +hr) = h
      add.same.if(Sd.Name.is_eq(x, n), m, t, u, x, rest, u => Pm.Names.add(rest, n), hx, hr, add.same(m, t, u, rest, n, hr, g))

def add.tl.if(same: Bool, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -x: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -more: Unit -> List<&2, List<&2, Word(8n)>>,
  hr: Sp.Same(1n+m, t, u, rest), hm: Sp.Same(1n+m, t, u, more(Unit{}))) -> Sp.Same(1n+m, t, u, tl(Pm.Names.add.if(same, x, rest, more))):
  match same:
    case True{}:
      hr
    case False{}:
      hm

def add.tl(-m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, xs: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, hk: {F.hd(xs) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
  +h: Sp.Same(1n+m, t, u, tl(xs)), g: One(m, t, u, n)) -> Sp.Same(1n+m, t, u, tl(Pm.Names.add(xs, n))):
  match xs:
    case Nil{}:
      K.ns2(List<&2, Word(8n)>, k, Sp.Same(1n+m, t, u, Nil{}), hk)
    case Con{+x, +rest}:
      add.tl.if(Sd.Name.is_eq(x, n), m, t, u, x, rest, u => Pm.Names.add(rest, n), h, add.same(m, t, u, rest, n, h, g))

def join.same(-m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +hk: {F.hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sp.Same(1n+m, t, u, ns), g: Sp.Same(1n+m, t, u, tl(ms))) -> Sp.Same(1n+m, t, u, tl(Pm.Names.join(ns, ms))):
  match ns:
    case Nil{}:
      g
    case Con{+n, +rest}:
      (h1, h2) = h
      join.same(m, t, u, rest, Pm.Names.add(ms, n), k, F.add.hd(ms, n, k, hk), h2, add.tl(m, t, u, ms, n, k, hk, g, h1))

def calls.if(ok: Bool, -p: Pm.Prim, -us: List<&2, Pm.Prim>, ns: List<&2, List<&2, Word(8n)>>, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, h: Sp.Same(1n+m, t, u, tl(ns))) -> Sp.Same(1n+m, t, u, So.calls(Pm.Fit.if(ok, p, us, ns))):
  match ok ns:
    case False{} Nil{}:
      Unit{}
    case False{} Con{_, _}:
      Unit{}
    case True{} Nil{}:
      Unit{}
    case True{} Con{_, _}:
      h

def calls.row(r: Pm.Row, -p: Pm.Prim, +ns: List<&2, List<&2, Word(8n)>>, b: Bk.Term, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, h: Sp.Same(1n+m, t, u, tl(ns))) -> Sp.Same(1n+m, t, u, So.calls(Pm.Row.fit(r, p, ns, b))):
  match r:
    case Pm.Row{+us, +v}:
      calls.if(Pm.Term.is_eq(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())), p, us, ns, m, t, u, h)

def calls.guess(g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, h: Sp.Same(1n+m, t, u, Pm.Term.names(b, Nil{}))) -> Sp.Same(1n+m, t, u, So.calls(Pm.Guess.fit(g, k, b))):
  match g:
    case None{}:
      Unit{}
    case Some{+p}:
      calls.row(Pm.Prim.row(p), p, Pm.Names.join(Pm.Term.names(b, Nil{}), [k]), b, m, t, u, join.same(m, t, u, Pm.Term.names(b, Nil{}), [k], k, {==}, h, Unit{}))

# the defs that a def calls are among the names in it
def calls.same(m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, d: Maybe<&2, Bk.Def>, +c: List<&2, Word(8n)>, h: Sp.Same(m, t, u, Sp.Def.names(d))) -> Sp.Same(m, t, u, So.calls(Pm.Def.fit(d, c))):
  match m d:
    case 0n _:
      Unit{}
    case 1n++m2 None{}:
      Unit{}
    case 1n++m2 Some{Bk.Def{_, _, +b, _}}:
      calls.guess(Pm.Prim.guess(Pm.Prim.named(c), b), c, b, m2, t, u, h)

# The answer and the checks
# -------------------------

def says(m: Maybe<&2, Pm.Prim>, p: Pm.Prim) -> Bool:
  match m:
    case Some{q}:
      Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p))
    case None{}:
      False{}

def all.t(e: Bool) -> {e == Pm.Bool.all(e, u => True{}) : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def all.f(e: Bool) -> {False{} == Pm.Bool.all(e, u => False{}) : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      {==}

def says.if(b: Bool, q: Pm.Prim, p: Pm.Prim) -> {says(Pm.Prim.if(b, q), p) == Pm.Bool.all(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), u => b) : Bool}:
  match b:
    case True{}:
      all.t(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)))
    case False{}:
      all.f(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)))

def says.is(f: Maybe<&2, Pm.Fit>, p: Pm.Prim, go: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool) -> {says(Pm.Fit.prim(f, go), p) == Pm.Fit.is(f, p, go) : Bool}:
  match f:
    case None{}:
      {==}
    case Some{Pm.Fit{q, us, cs}}:
      says.if(go(us, cs), q, p)

# the check at the depth m is the answer, when m is enough for p
def deep(+m: Nat, +t: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>, +p: Pm.Prim, +hm: {D.le(I.depth(p), m) == True{} : Bool}) ->
  {Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es)) == says(Pm.Prims.at(t, c), p) : Bool}:
  %Equal.sym(Bool, says(Pm.Prims.at(t, c), p), Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(Pm.Prims.depth(), t, vs, es)), says.is(So.fit(t, c), p, vs => es => Pm.Prims.are(Pm.Prims.depth(), t, vs, es))) :
    {Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es)) == _ : Bool}
  D.is.same(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es), vs => es => Pm.Prims.are(Pm.Prims.depth(), t, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Unit, F.fit.ok(Nm.Trie.get(Bk.Def, c, t), c), Unit{},
    vs => es => r => e => D.fuel(m, Pm.Prims.depth(), t, vs, es, D.ranks.of(vs, p, m, D.us.ranks(p, m, hm), e), D.ranks.of(vs, p, Pm.Prims.depth(), D.us.ranks(p, Pm.Prims.depth(), D.depth.top(p)), e)))

# Two books
# ---------

def one.same(+m: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>, +p: Pm.Prim, +hm: {D.le(I.depth(p), m) == True{} : Bool}, h: One(m, t, u, c),
  ih: @+vs: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> {D.ranks(vs, m) == True{} : Bool} -> Sp.Same(m, t, u, es) -> {Pm.Prims.are(m, t, vs, es) == Pm.Prims.are(m, u, vs, es) : Bool}) ->
  {Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es)) == Pm.Fit.is(So.fit(u, c), p, vs => es => Pm.Prims.are(m, u, vs, es)) : Bool}:
  match h:
    case Inl{e}:
      +a = Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es))
      %Equal.sym(Bool, Pm.Fit.is(So.fit(u, c), p, vs => es => Pm.Prims.are(m, u, vs, es)), says(Pm.Prims.at(u, c), p), deep(m, u, c, p, hm)) : {a == _ : Bool}
      %e : {a == says(_, p) : Bool}
      deep(m, t, c, p, hm)
    case Inr{g}:
      (e, hs) = g
      %e : {Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es)) == Pm.Fit.is(Pm.Def.fit(_, c), p, vs => es => Pm.Prims.are(m, u, vs, es)) : Bool}
      D.is.same(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es), vs => es => Pm.Prims.are(m, u, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Sp.Same(m, t, u, es),
        F.fit.ok(Nm.Trie.get(Bk.Def, c, t), c), calls.same(m, t, u, Nm.Trie.get(Bk.Def, c, t), c, hs), vs => es => r => e2 => ih(vs, es, D.ranks.of(vs, p, m, D.us.ranks(p, m, hm), e2), r))

def are.same(n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +hn: {D.ranks(ps, n) == True{} : Bool}, h: Sp.Same(n, t, u, cs)) ->
  {Pm.Prims.are(n, t, ps, cs) == Pm.Prims.are(n, u, ps, cs) : Bool}:
  match n ps cs:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Nil{} Con{+c, +cs2}:
      {==}
    case 0n Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(0n, t, Con{p, ps2}, cs0) == Pm.Prims.are(0n, u, Con{p, ps2}, cs0) : Bool}, hn)
    case 1n++m Nil{} Nil{}:
      {==}
    case 1n++m Nil{} Con{+c, +cs2}:
      {==}
    case 1n++m Con{+p, +ps2} Nil{}:
      {==}
    case 1n++m Con{+p, +ps2} Con{+c, +cs2}:
      (h1, h2) = h
      +d = D.le(I.depth(p), m)
      D.all.same(Pm.Fit.is(So.fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es)), Pm.Fit.is(So.fit(u, c), p, vs => es => Pm.Prims.are(m, u, vs, es)), Pm.Prims.are(1n+m, t, ps2, cs2), Pm.Prims.are(1n+m, u, ps2, cs2),
        one.same(m, t, u, c, p, S.all.l(d, x => D.ranks(ps2, 1n+m), hn), h1, vs => es => r => s => are.same(m, t, u, vs, es, r, s)),
        are.same(1n+m, t, u, ps2, cs2, S.all.r(d, x => D.ranks(ps2, 1n+m), hn), h2))

def prim.same(f: Maybe<&2, Pm.Fit>, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Ok(o, c, f), hr: R(So.calls(f)), ih: @+us: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> @+q: Pm.Prim -> R(es) -> {us == G.us(q) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Fit.prim(f, ga) == Pm.Fit.prim(f, gb) : Maybe<&2, Pm.Prim>}:
  match f:
    case None{}:
      {==}
    case Some{Pm.Fit{+q, +us, +es}}:
      (hu, _) = hf
      %ih(us, es, q, hr, hu) : {Pm.Prim.if(ga(us, es), q) == Pm.Prim.if(_, q) : Maybe<&2, Pm.Prim>}
      {==}

def at.same(+t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, h: One(Pm.Prims.depth(), t, u, k)) -> {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}:
  match h:
    case Inl{e}:
      e
    case Inr{g}:
      (e, hs) = g
      %e : {Pm.Prims.at(t, k) == Pm.Fit.prim(Pm.Def.fit(_, k), vs => es => Pm.Prims.are(Pm.Prims.depth(), u, vs, es)) : Maybe<&2, Pm.Prim>}
      prim.same(So.fit(t, k), vs => es => Pm.Prims.are(Pm.Prims.depth(), t, vs, es), vs => es => Pm.Prims.are(Pm.Prims.depth(), u, vs, es), k, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, k, t))), es => Sp.Same(Pm.Prims.depth(), t, u, es),
        F.fit.ok(Nm.Trie.get(Bk.Def, k, t), k), calls.same(Pm.Prims.depth(), t, u, Nm.Trie.get(Bk.Def, k, t), k, hs),
        vs => es => q => r => e2 => are.same(Pm.Prims.depth(), t, u, vs, es, D.ranks.of(vs, q, Pm.Prims.depth(), D.us.ranks(q, Pm.Prims.depth(), D.depth.top(q)), e2), r))

def Sp.at_same(t, u, k, h):
  (h1, _) = h
  at.same(t, u, k, h1)
