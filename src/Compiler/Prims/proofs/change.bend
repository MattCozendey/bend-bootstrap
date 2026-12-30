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
import ../../../Book/Same/proof.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F
import ./sound.bend as So
import ./depth.bend as D
import ./rn_name.bend as N
import ./rn_term.bend as T

# The names that a def calls
# --------------------------

# what Same says of one name
def One(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  Either<&2, &2, {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>},
    Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, _ => Sp.Same(m, px, t, u, Sp.Def.names(Nm.Trie.get(Bk.Def, k, t)))>>

def tl(ns: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def add.same.if(same: Bool, -m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -x: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -more: Unit -> List<&2, List<&2, Word(8n)>>,
  hx: One(m, px, t, u, x), hr: Sp.Same(1n+m, px, t, u, rest), hm: Sp.Same(1n+m, px, t, u, more(Unit{}))) -> Sp.Same(1n+m, px, t, u, Pm.Names.add.if(same, x, rest, more)):
  match same:
    case True{}:
      (hx, hr)
    case False{}:
      (hx, hm)

def add.same(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, xs: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, h: Sp.Same(1n+m, px, t, u, xs), g: One(m, px, t, u, n)) -> Sp.Same(1n+m, px, t, u, Pm.Names.add(xs, n)):
  match xs:
    case Nil{}:
      (g, Unit{})
    case Con{+x, +rest}:
      (hx, +hr) = h
      add.same.if(Sd.Name.is_eq(x, n), m, px, t, u, x, rest, u => Pm.Names.add(rest, n), hx, hr, add.same(m, px, t, u, rest, n, hr, g))

def add.tl.if(same: Bool, -m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -x: List<&2, Word(8n)>, -rest: List<&2, List<&2, Word(8n)>>, -more: Unit -> List<&2, List<&2, Word(8n)>>,
  hr: Sp.Same(1n+m, px, t, u, rest), hm: Sp.Same(1n+m, px, t, u, more(Unit{}))) -> Sp.Same(1n+m, px, t, u, tl(Pm.Names.add.if(same, x, rest, more))):
  match same:
    case True{}:
      hr
    case False{}:
      hm

def add.tl(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, xs: List<&2, List<&2, Word(8n)>>, +n: List<&2, Word(8n)>, -k: List<&2, Word(8n)>, hk: {F.hd(xs) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
  +h: Sp.Same(1n+m, px, t, u, tl(xs)), g: One(m, px, t, u, n)) -> Sp.Same(1n+m, px, t, u, tl(Pm.Names.add(xs, n))):
  match xs:
    case Nil{}:
      K.ns2(List<&2, Word(8n)>, k, Sp.Same(1n+m, px, t, u, Nil{}), hk)
    case Con{+x, +rest}:
      add.tl.if(Sd.Name.is_eq(x, n), m, px, t, u, x, rest, u => Pm.Names.add(rest, n), h, add.same(m, px, t, u, rest, n, h, g))

def join.same(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +hk: {F.hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sp.Same(1n+m, px, t, u, ns), g: Sp.Same(1n+m, px, t, u, tl(ms))) -> Sp.Same(1n+m, px, t, u, tl(Pm.Names.join(ns, ms))):
  match ns:
    case Nil{}:
      g
    case Con{+n, +rest}:
      (h1, h2) = h
      join.same(m, px, t, u, rest, Pm.Names.add(ms, n), k, F.add.hd(ms, n, k, hk), h2, add.tl(m, px, t, u, ms, n, k, hk, g, h1))

def calls.when(b: Bool, -p: Pm.Prim, -us: List<&2, Pm.Prim>, -cs: List<&2, List<&2, Word(8n)>>, -m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>,
  h: Sp.Same(1n+m, px, t, u, cs)) -> Sp.Same(1n+m, px, t, u, So.calls(Pm.Fit.when(b, Pm.Fit{p, us, cs}))):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def calls.if(ok: Bool, -p: Pm.Prim, -us: List<&2, Pm.Prim>, ns: List<&2, List<&2, Word(8n)>>, -m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, +r: Pm.Ren,
  h: Sp.Same(1n+m, px, t, u, Pm.Ren.names(r, tl(ns)))) -> Sp.Same(1n+m, px, t, u, So.calls(Pm.Fit.back(Pm.Ren.swap(r), Pm.Fit.if(ok, p, us, ns)))):
  match ok ns:
    case False{} Nil{}:
      Unit{}
    case False{} Con{_, _}:
      Unit{}
    case True{} Nil{}:
      Unit{}
    case True{} Con{_, +cs}:
      calls.when(Pm.Ren.ok(r), p, us, Pm.Ren.names(r, cs), m, px, t, u, h)

def calls.row(r0: Pm.Row, -p: Pm.Prim, +ns: List<&2, List<&2, Word(8n)>>, b: Bk.Term, -m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, +r: Pm.Ren,
  h: Sp.Same(1n+m, px, t, u, Pm.Ren.names(r, tl(ns)))) -> Sp.Same(1n+m, px, t, u, So.calls(Pm.Fit.back(Pm.Ren.swap(r), Pm.Row.fit(r0, p, ns, b)))):
  match r0:
    case Pm.Row{+us, +v}:
      calls.if(Pm.Term.is_eq(b, Pm.Pat.term(v, ns, Pg.Program.name.unit())), p, us, ns, m, px, t, u, r, h)

def tl.ren(+r: Pm.Ren, ns: List<&2, List<&2, Word(8n)>>) -> {tl(Pm.Ren.names(r, ns)) == Pm.Ren.names(r, tl(ns)) : List<&2, List<&2, Word(8n)>>}:
  match ns:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# the names that the def k with the body b calls, through the Ren of px, are among
# those in b
def calls.guess(+px: List<&2, Word(8n)>, g: Maybe<&2, Pm.Prim>, +k: List<&2, Word(8n)>, +b: Bk.Term, -m: Nat, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, +ok: N.Ok(Pm.Px.ren(px)),
  h: Sp.Same(1n+m, px, t, u, Pm.Term.names(b, Nil{}))) -> Sp.Same(1n+m, px, t, u, So.calls(Pm.Guess.fit(u => Pm.Ren.swap(Pm.Px.ren(px)), g, k, b))):
  match g:
    case None{}:
      Unit{}
    case Some{+p}:
      +r = Pm.Px.ren(px)
      +v = Pm.Term.ren(r, b)
      +nb = Pm.Term.names(b, Nil{})
      +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, k)])
      calls.row(Pm.Prim.row(p), p, ns, v, m, px, t, u, r,
        (%Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(v, Nil{}), Pm.Ren.names(r, nb), T.names(r, b, Nil{})) : {Sp.Same(1n+m, px, t, u, Pm.Ren.names(r, tl(Pm.Names.join(_, [Pm.Ren.name(r, k)])))) : Data};
          %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.join(Pm.Ren.names(r, nb), [Pm.Ren.name(r, k)]), Pm.Ren.names(r, Pm.Names.join(nb, [k])), T.join.ren(r, ok, nb, [k])) : {Sp.Same(1n+m, px, t, u, Pm.Ren.names(r, tl(_))) : Data};
          %Equal.sym(List<&2, List<&2, Word(8n)>>, tl(Pm.Ren.names(r, Pm.Names.join(nb, [k]))), Pm.Ren.names(r, tl(Pm.Names.join(nb, [k]))), tl.ren(r, Pm.Names.join(nb, [k]))) : {Sp.Same(1n+m, px, t, u, Pm.Ren.names(r, _)) : Data};
          %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, tl(Pm.Names.join(nb, [k])))), tl(Pm.Names.join(nb, [k])), N.names.inv(r, ok, tl(Pm.Names.join(nb, [k])))) : {Sp.Same(1n+m, px, t, u, _) : Data};
          join.same(m, px, t, u, nb, [k], k, {==}, h, Unit{})))

# the defs that a def calls are among the names in it
def calls.same(m: Nat, +px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, d: Maybe<&2, Bk.Def>, +c: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)),
  h: Sp.Same(m, px, t, u, Sp.Def.names(d))) -> Sp.Same(m, px, t, u, So.calls(Pm.Def.fit(px, d, c))):
  match m d:
    case 0n _:
      Unit{}
    case 1n++m2 None{}:
      Unit{}
    case 1n++m2 Some{Bk.Def{_, _, +b, _}}:
      calls.guess(px, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, c)), b), c, b, m2, t, u, ok, h)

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

def check.ok.if(b: Bool, +q: Pm.Prim, e: {b == True{} : Bool}) -> {Pm.Prim.if(b, q) == Some{q} : Maybe<&2, Pm.Prim>}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({Pm.Prim.if(False{}, q) == Some{q} : Maybe<&2, Pm.Prim>}, e)

# through a swap, Px.check lets each answer by
def check.ok(+px: List<&2, Word(8n)>, m: Maybe<&2, Pm.Prim>, +ok: N.Ok(Pm.Px.ren(px))) -> {Pm.Px.check(px, m) == m : Maybe<&2, Pm.Prim>}:
  match m:
    case None{}:
      {==}
    case Some{+q}:
      check.ok.if(Pm.Ren.ok(Pm.Px.ren(px)), q, ok)

def check.no.if(b: Bool, -q: Pm.Prim, e: {b == False{} : Bool}) -> {Pm.Prim.if(b, q) == None{} : Maybe<&2, Pm.Prim>}:
  match b:
    case True{}:
      K.ft({Pm.Prim.if(True{}, q) == None{} : Maybe<&2, Pm.Prim>}, e)
    case False{}:
      {==}

# through no swap, Px.check lets no answer by
def check.no(+px: List<&2, Word(8n)>, m: Maybe<&2, Pm.Prim>, +no: {Pm.Ren.ok(Pm.Px.ren(px)) == False{} : Bool}) -> {Pm.Px.check(px, m) == None{} : Maybe<&2, Pm.Prim>}:
  match m:
    case None{}:
      {==}
    case Some{+q}:
      check.no.if(Pm.Ren.ok(Pm.Px.ren(px)), q, no)

# the check at the depth m is the answer, when m is enough for p
def deep(+px: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)), +m: Nat, +t: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>, +p: Pm.Prim, +hm: {D.le(I.depth(p), m) == True{} : Bool}) ->
  {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == says(Pm.Prims.at.px(px, t, c), p) : Bool}:
  %Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), ok)) : {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == says(_, p) : Bool}
  %Equal.sym(Bool, says(Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), p), Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es)), says.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es))) :
    {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == _ : Bool}
  D.is.same(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Unit, F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), Unit{},
    vs => es => r => e => D.fuel(px, m, Pm.Prims.depth(), t, vs, es, D.ranks.of(vs, p, m, D.us.ranks(p, m, hm), e), D.ranks.of(vs, p, Pm.Prims.depth(), D.us.ranks(p, Pm.Prims.depth(), D.depth.top(p)), e)))

# Two books
# ---------

def one.same(+px: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)), +m: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>, +p: Pm.Prim, +hm: {D.le(I.depth(p), m) == True{} : Bool}, h: One(m, px, t, u, c),
  ih: @+vs: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> {D.ranks(vs, m) == True{} : Bool} -> Sp.Same(m, px, t, u, es) -> {Pm.Prims.are(px, m, t, vs, es) == Pm.Prims.are(px, m, u, vs, es) : Bool}) ->
  {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == Pm.Fit.is(So.fit(px, u, c), p, vs => es => Pm.Prims.are(px, m, u, vs, es)) : Bool}:
  match h:
    case Inl{e}:
      +a = Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es))
      %Equal.sym(Bool, Pm.Fit.is(So.fit(px, u, c), p, vs => es => Pm.Prims.are(px, m, u, vs, es)), says(Pm.Prims.at.px(px, u, c), p), deep(px, ok, m, u, c, p, hm)) : {a == _ : Bool}
      %e : {a == says(_, p) : Bool}
      deep(px, ok, m, t, c, p, hm)
    case Inr{g}:
      (e, hs) = g
      %e : {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == Pm.Fit.is(Pm.Def.fit(px, _, c), p, vs => es => Pm.Prims.are(px, m, u, vs, es)) : Bool}
      D.is.same(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es), vs => es => Pm.Prims.are(px, m, u, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Sp.Same(m, px, t, u, es),
        F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), calls.same(m, px, t, u, Nm.Trie.get(Bk.Def, c, t), c, ok, hs), vs => es => r => e2 => ih(vs, es, D.ranks.of(vs, p, m, D.us.ranks(p, m, hm), e2), r))

def are.same(+px: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)), n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +hn: {D.ranks(ps, n) == True{} : Bool}, h: Sp.Same(n, px, t, u, cs)) ->
  {Pm.Prims.are(px, n, t, ps, cs) == Pm.Prims.are(px, n, u, ps, cs) : Bool}:
  match n ps cs:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Nil{} Con{+c, +cs2}:
      {==}
    case 0n Con{+p, +ps2} +cs0:
      K.ff({Pm.Prims.are(px, 0n, t, Con{p, ps2}, cs0) == Pm.Prims.are(px, 0n, u, Con{p, ps2}, cs0) : Bool}, hn)
    case 1n++m Nil{} Nil{}:
      {==}
    case 1n++m Nil{} Con{+c, +cs2}:
      {==}
    case 1n++m Con{+p, +ps2} Nil{}:
      {==}
    case 1n++m Con{+p, +ps2} Con{+c, +cs2}:
      (h1, h2) = h
      +d = D.le(I.depth(p), m)
      D.all.same(Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)), Pm.Fit.is(So.fit(px, u, c), p, vs => es => Pm.Prims.are(px, m, u, vs, es)), Pm.Prims.are(px, 1n+m, t, ps2, cs2), Pm.Prims.are(px, 1n+m, u, ps2, cs2),
        one.same(px, ok, m, t, u, c, p, S.then.l(d, x => D.ranks(ps2, 1n+m), hn), h1, vs => es => r => s => are.same(px, ok, m, t, u, vs, es, r, s)),
        are.same(px, ok, 1n+m, t, u, ps2, cs2, S.then.r(d, x => D.ranks(ps2, 1n+m), hn), h2))

def prim.same(f: Maybe<&2, Pm.Fit>, -ga: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -gb: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Us(f), hr: R(So.calls(f)), ih: @+us: List<&2, Pm.Prim> -> @+es: List<&2, List<&2, Word(8n)>> -> @+q: Pm.Prim -> R(es) -> {us == G.us(q) : List<&2, Pm.Prim>} -> {ga(us, es) == gb(us, es) : Bool}) ->
  {Pm.Fit.prim(f, ga) == Pm.Fit.prim(f, gb) : Maybe<&2, Pm.Prim>}:
  match f:
    case None{}:
      {==}
    case Some{Pm.Fit{+q, +us, +es}}:
      %ih(us, es, q, hr, hf) : {Pm.Prim.if(ga(us, es), q) == Pm.Prim.if(_, q) : Maybe<&2, Pm.Prim>}
      {==}

def at.same.ok(b: Bool, +px: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +o: {Pm.Ren.ok(Pm.Px.ren(px)) == b : Bool},
  e: {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, hs: Sp.Same(Pm.Prims.depth(), px, t, u, Sp.Def.names(Nm.Trie.get(Bk.Def, k, t)))) ->
  {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}:
  match b:
    case False{}:
      Equal.trans(Maybe<&2, Pm.Prim>, Pm.Prims.at.px(px, t, k), None{}, Pm.Prims.at.px(px, u, k), check.no(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), o),
        Equal.sym(Maybe<&2, Pm.Prim>, Pm.Prims.at.px(px, u, k), None{}, check.no(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), o)))
    case True{}:
      %Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), o)) : {_ == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}
      %Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), o)) : {Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t) == _ : Maybe<&2, Pm.Prim>}
      %e : {Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t) == Pm.Fit.prim(Pm.Def.fit(px, _, k), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), u, vs, es)) : Maybe<&2, Pm.Prim>}
      prim.same(So.fit(px, t, k), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), u, vs, es), es => Sp.Same(Pm.Prims.depth(), px, t, u, es),
        F.fit.us(px, Nm.Trie.get(Bk.Def, k, t), k), calls.same(Pm.Prims.depth(), px, t, u, Nm.Trie.get(Bk.Def, k, t), k, o, hs),
        vs => es => q => r => e2 => are.same(px, o, Pm.Prims.depth(), t, u, vs, es, D.ranks.of(vs, q, Pm.Prims.depth(), D.us.ranks(q, Pm.Prims.depth(), D.depth.top(q)), e2), r))

def at.same(+px: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, h: One(Pm.Prims.depth(), px, t, u, k)) -> {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}:
  match h:
    case Inl{e}:
      e
    case Inr{g}:
      (e, hs) = g
      at.same.ok(Pm.Ren.ok(Pm.Px.ren(px)), px, t, u, k, {==}, e, hs)

def Sp.at_same(t, u, k, h):
  (h1, _) = h
  at.same(Pm.Px.of(k), t, u, k, h1)
