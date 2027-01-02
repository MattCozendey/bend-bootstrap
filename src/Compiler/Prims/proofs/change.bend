# Prims: what an answer comes from
# ================================

import Base
import ../../../Book/Same/impl.bend as Smi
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
import ./rn_name.bend as N
import ./rn_term.bend as T
import ../../../Shared/proofs/split.bend as By

# The names that a def calls
# --------------------------

# what Same says of one name
def One(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, -k: List<&2, Word(8n)>) -> Data:
  Either<&2, &2, {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>},
    Sigma<&2, &2, {Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, _ => Sp.Same(m, px, t, u, Sp.Def.names(Nm.Trie.get(Bk.Def, k, t)))>>

def tl(ns: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ns:
    case Nil{}:
      ns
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

def join.same(-m: Nat, -px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, ns: List<&2, List<&2, Word(8n)>>, +ms: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>, +hk: {F.hd(ms) == Some{k} : Maybe<&2, List<&2, Word(8n)>>},
  h: Sp.Same(1n+m, px, t, u, ns), +g: Sp.Same(1n+m, px, t, u, tl(ms))) -> Sp.Same(1n+m, px, t, u, tl(Pm.Names.join(ns, ms))):
  match ns:
    case Nil{}:
      g
    case Con{+n, +rest}:
      (h1, h2) = h
      join.same(m, px, t, u, rest, Pm.Names.add(ms, n), k, F.add.hd(ms, n, k, hk), h2, {\{Nil: hk2 => +h3 => K.ns2(List<&2, Word(8n)>, k, Sp.Same(1n+m, px, t, u, Nil{}), hk2); \{Con: +x => +rest2 => hk2 => +h3 => By.bool(Sd.Name.is_eq(x, n), same => Sp.Same(1n+m, px, t, u, tl(Pm.Names.add.if(same, x, rest2, u2 => Pm.Names.add(rest2, n)))), h3, add.same(m, px, t, u, rest2, n, h3, h1)); \{}}} : @xs2: List<&2, List<&2, Word(8n)>> -> @hk2: {F.hd(xs2) == Some{k} : Maybe<&2, List<&2, Word(8n)>>} -> @+h3: Sp.Same(1n+m, px, t, u, tl(xs2)) -> Sp.Same(1n+m, px, t, u, tl(Pm.Names.add(xs2, n)))}(ms, hk, g))

# the defs that a def calls are among the names in it
def calls.same(m: Nat, +px: List<&2, Word(8n)>, -t: Nm.Trie<Bk.Def>, -u: Nm.Trie<Bk.Def>, d: Maybe<&2, Bk.Def>, +c: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)),
  h: Sp.Same(m, px, t, u, Sp.Def.names(d))) -> Sp.Same(m, px, t, u, So.calls(Pm.Def.fit(px, d, c))):
  match m d:
    case 0n _:
      Unit{}
    case 1n++m2 None{}:
      Unit{}
    case 1n++m2 Some{Bk.Def{_, _, +b, _}}:
      By.maybe(Pm.Prim, Pm.Prim.guess(Pm.Prim.named(Pm.Px.strip(px, c)), b), g => Sp.Same(1n+m2, px, t, u, So.calls(Pm.Guess.fit(px, g, c, b))), Unit{}, +p => (+r = Pm.Px.ren(px); +v = Pm.Term.ren(r, b); +nb = Pm.Term.names(b, Nil{}); +ns = Pm.Names.join(Pm.Term.names(v, Nil{}), [Pm.Ren.name(r, c)]); {\{Pm.Row: +us => +v2 => {\{False: \{Nil: h2 => Unit{}; \{Con: _ => _ => h2 => Unit{}; \{}}}; \{True: \{Nil: h2 => Unit{}; \{Con: _ => +cs => h2 => By.bool(Pm.Ren.ok(r), b2 => Sp.Same(1n+m2, px, t, u, So.calls(Pm.Fit.when(b2, Pm.Fit{p, us, Pm.Ren.names(r, cs)}))), h2, Unit{}); \{}}}; \{}}} : @ok2: Bool -> @ns2: List<&2, List<&2, Word(8n)>> -> @h2: Sp.Same(1n+m2, px, t, u, Pm.Ren.names(r, tl(ns2))) -> Sp.Same(1n+m2, px, t, u, So.calls(Pm.Fit.back(r, Pm.Fit.if(ok2, p, us, ns2))))}(Smi.Term.same(v, Pm.Pat.term(v2, ns, Pg.Program.name.unit())), ns, (%Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Term.names(v, Nil{}), Pm.Ren.names(r, nb), T.names(r, b, Nil{})) : {Sp.Same(1n+m2, px, t, u, Pm.Ren.names(r, tl(Pm.Names.join(_, [Pm.Ren.name(r, c)])))) : Data}; %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Names.join(Pm.Ren.names(r, nb), [Pm.Ren.name(r, c)]), Pm.Ren.names(r, Pm.Names.join(nb, [c])), T.join.ren(r, ok, nb, [c])) : {Sp.Same(1n+m2, px, t, u, Pm.Ren.names(r, tl(_))) : Data}; %Equal.sym(List<&2, List<&2, Word(8n)>>, tl(Pm.Ren.names(r, Pm.Names.join(nb, [c]))), Pm.Ren.names(r, tl(Pm.Names.join(nb, [c]))), {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @ns3: List<&2, List<&2, Word(8n)>> -> {tl(Pm.Ren.names(r, ns3)) == Pm.Ren.names(r, tl(ns3)) : List<&2, List<&2, Word(8n)>>}}(Pm.Names.join(nb, [c]))) : {Sp.Same(1n+m2, px, t, u, Pm.Ren.names(r, _)) : Data}; %Equal.sym(List<&2, List<&2, Word(8n)>>, Pm.Ren.names(r, Pm.Ren.names(r, tl(Pm.Names.join(nb, [c])))), tl(Pm.Names.join(nb, [c])), N.names.inv(r, ok, tl(Pm.Names.join(nb, [c])))) : {Sp.Same(1n+m2, px, t, u, _) : Data}; join.same(m2, px, t, u, nb, [c], c, {==}, h, Unit{}))); \{}} : @r02: Pm.Row -> Sp.Same(1n+m2, px, t, u, So.calls(Pm.Fit.back(r, Pm.Row.fit(r02, p, ns, v))))}(Pm.Prim.row(p))))

# The answer and the checks
# -------------------------

def says(m: Maybe<&2, Pm.Prim>, p: Pm.Prim) -> Bool:
  match m:
    case Some{q}:
      Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p))
    case None{}:
      False{}

# through a swap, Px.check lets each answer by
def check.ok(+px: List<&2, Word(8n)>, m: Maybe<&2, Pm.Prim>, +ok: N.Ok(Pm.Px.ren(px))) -> {Pm.Px.check(px, m) == m : Maybe<&2, Pm.Prim>}:
  match m:
    case None{}:
      {==}
    case Some{+q}:
      By.bool(Pm.Ren.ok(Pm.Px.ren(px)), b => @e: {b == True{} : Bool} -> {Pm.Prim.if(b, q) == Some{q} : Maybe<&2, Pm.Prim>}, e => {==}, e => K.ff({Pm.Prim.if(False{}, q) == Some{q} : Maybe<&2, Pm.Prim>}, e))(ok)

# through no swap, Px.check lets no answer by
def check.no(+px: List<&2, Word(8n)>, m: Maybe<&2, Pm.Prim>, +no: {Pm.Ren.ok(Pm.Px.ren(px)) == False{} : Bool}) -> {Pm.Px.check(px, m) == None{} : Maybe<&2, Pm.Prim>}:
  match m:
    case None{}:
      {==}
    case Some{+q}:
      By.bool(Pm.Ren.ok(Pm.Px.ren(px)), b => @e: {b == False{} : Bool} -> {Pm.Prim.if(b, q) == None{} : Maybe<&2, Pm.Prim>}, e => K.ft({Pm.Prim.if(True{}, q) == None{} : Maybe<&2, Pm.Prim>}, e), e => {==})(no)

# the check at the depth m is the answer, when m is enough for p
def deep(+px: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)), +m: Nat, +t: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>, +p: Pm.Prim, +hm: {D.le(I.depth(p), m) == True{} : Bool}) ->
  {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == says(Pm.Prims.at.px(px, t, c), p) : Bool}:
  %Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), ok)) : {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == says(_, p) : Bool}
  %Equal.sym(Bool, says(Pm.Def.prim(px, Nm.Trie.get(Bk.Def, c, t), c, t), p), Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es)), {\{None: {==}; \{Some: \{Pm.Fit: +q => us => cs => By.bool(Pm.Prims.are(px, Pm.Prims.depth(), t, us, cs), b => {says(Pm.Prim.if(b, q), p) == Pm.Bool.all(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), u => b) : Bool}, By.bool(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), e3 => {e3 == Pm.Bool.all(e3, u2 => True{}) : Bool}, {==}, {==}), By.bool(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), e2 => {False{} == Pm.Bool.all(e2, u3 => False{}) : Bool}, {==}, {==})); \{}}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> {says(Pm.Fit.prim(f2, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es)), p) == Pm.Fit.is(f2, p, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es)) : Bool}}(So.fit(px, t, c))) :
    {Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)) == _ : Bool}
  D.is.same(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Unit, F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), Unit{},
    vs => es => r => e => D.fuel(px, m, Pm.Prims.depth(), t, vs, es, D.ranks.of(vs, p, m, D.us.ranks(p, m, hm), e), D.ranks.of(vs, p, Pm.Prims.depth(), D.us.ranks(p, Pm.Prims.depth(), D.depth.top(p)), e)))

def are.same(+px: List<&2, Word(8n)>, +ok: N.Ok(Pm.Px.ren(px)), n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +hn: {D.ranks(ps, n) == True{} : Bool}, h: Sp.Same(n, px, t, u, cs)) ->
  {Pm.Prims.are(px, n, t, ps, cs) == Pm.Prims.are(px, n, u, ps, cs) : Bool}:
  match n ps cs:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Nil{} Con{_, _}:
      {==}
    case 0n Con{_, _} +cs0:
      K.ff({Pm.Prims.are(px, 0n, t, ps, cs0) == Pm.Prims.are(px, 0n, u, ps, cs0) : Bool}, hn)
    case 1n++m Nil{} Nil{}:
      {==}
    case 1n++m Nil{} Con{_, _}:
      {==}
    case 1n++m Con{_, _} Nil{}:
      {==}
    case 1n++m Con{+p, +ps2} Con{+c, +cs2}:
      (h1, h2) = h
      +d = D.le(I.depth(p), m)
      D.all.same(Pm.Fit.is(So.fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es)), Pm.Fit.is(So.fit(px, u, c), p, vs => es => Pm.Prims.are(px, m, u, vs, es)), Pm.Prims.are(px, 1n+m, t, ps2, cs2), Pm.Prims.are(px, 1n+m, u, ps2, cs2),
        {\{Inl: e => (+a = Pm.Fit.is(So.fit(px, t, c), p, vs2 => es2 => Pm.Prims.are(px, m, t, vs2, es2)); %Equal.sym(Bool, Pm.Fit.is(So.fit(px, u, c), p, vs2 => es2 => Pm.Prims.are(px, m, u, vs2, es2)), says(Pm.Prims.at.px(px, u, c), p), deep(px, ok, m, u, c, p, S.all.l(d, x => D.ranks(ps2, 1n+m), hn))) : {a == _ : Bool}; %e : {a == says(_, p) : Bool}; deep(px, ok, m, t, c, p, S.all.l(d, x => D.ranks(ps2, 1n+m), hn))); \{Inr: \{Tuple: e => hs => (%e : {Pm.Fit.is(So.fit(px, t, c), p, vs2 => es2 => Pm.Prims.are(px, m, t, vs2, es2)) == Pm.Fit.is(Pm.Def.fit(px, _, c), p, vs2 => es2 => Pm.Prims.are(px, m, u, vs2, es2)) : Bool}; D.is.same(So.fit(px, t, c), p, vs2 => es2 => Pm.Prims.are(px, m, t, vs2, es2), vs2 => es2 => Pm.Prims.are(px, m, u, vs2, es2), c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es2 => Sp.Same(m, px, t, u, es2), F.fit.us(px, Nm.Trie.get(Bk.Def, c, t), c), calls.same(m, px, t, u, Nm.Trie.get(Bk.Def, c, t), c, ok, hs), vs2 => es2 => r2 => e2 => are.same(px, ok, m, t, u, vs2, es2, D.ranks.of(vs2, p, m, D.us.ranks(p, m, S.all.l(d, x => D.ranks(ps2, 1n+m), hn)), e2), r2))); \{}}; \{}}} : @h3: One(m, px, t, u, c) -> {Pm.Fit.is(So.fit(px, t, c), p, vs3 => es3 => Pm.Prims.are(px, m, t, vs3, es3)) == Pm.Fit.is(So.fit(px, u, c), p, vs3 => es3 => Pm.Prims.are(px, m, u, vs3, es3)) : Bool}}(h1),
        are.same(px, ok, 1n+m, t, u, ps2, cs2, S.all.r(d, x => D.ranks(ps2, 1n+m), hn), h2))

def at.same(+px: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, h: One(Pm.Prims.depth(), px, t, u, k)) -> {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}:
  match h:
    case Inl{e}:
      e
    case Inr{g}:
      (e, hs) = g
      By.bool.of(Pm.Ren.ok(Pm.Px.ren(px)), b => {Pm.Prims.at.px(px, t, k) == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}, +o => (%Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), o)) : {_ == Pm.Prims.at.px(px, u, k) : Maybe<&2, Pm.Prim>}; %Equal.sym(Maybe<&2, Pm.Prim>, Pm.Px.check(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u)), Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), check.ok(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), o)) : {Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t) == _ : Maybe<&2, Pm.Prim>}; %e : {Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t) == Pm.Fit.prim(Pm.Def.fit(px, _, k), vs => es => Pm.Prims.are(px, Pm.Prims.depth(), u, vs, es)) : Maybe<&2, Pm.Prim>}; {\{None: hf2 => hr2 => {==}; \{Some: \{Pm.Fit: +q2 => +us => +es2 => hf2 => hr2 => (%are.same(px, o, Pm.Prims.depth(), t, u, us, es2, D.ranks.of(us, q2, Pm.Prims.depth(), D.us.ranks(q2, Pm.Prims.depth(), D.depth.top(q2)), hf2), hr2) : {Pm.Prim.if(Pm.Prims.are(px, Pm.Prims.depth(), t, us, es2), q2) == Pm.Prim.if(_, q2) : Maybe<&2, Pm.Prim>}; {==}); \{}}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> @hf2: F.Us(f2) -> @hr2: Sp.Same(Pm.Prims.depth(), px, t, u, So.calls(f2)) -> {Pm.Fit.prim(f2, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es)) == Pm.Fit.prim(f2, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), u, vs, es)) : Maybe<&2, Pm.Prim>}}(So.fit(px, t, k), F.fit.us(px, Nm.Trie.get(Bk.Def, k, t), k), calls.same(Pm.Prims.depth(), px, t, u, Nm.Trie.get(Bk.Def, k, t), k, o, hs))), +o => Equal.trans(Maybe<&2, Pm.Prim>, Pm.Prims.at.px(px, t, k), None{}, Pm.Prims.at.px(px, u, k), check.no(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, t), k, t), o), Equal.sym(Maybe<&2, Pm.Prim>, Pm.Prims.at.px(px, u, k), None{}, check.no(px, Pm.Def.prim(px, Nm.Trie.get(Bk.Def, k, u), k, u), o))))

def Sp.at_same(t, u, k, h):
  (h1, _) = h
  at.same(Pm.Px.of(k), t, u, k, h1)
