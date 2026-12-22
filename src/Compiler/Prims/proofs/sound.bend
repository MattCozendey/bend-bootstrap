# Prims: a recognized def is the primitive
# ========================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../Names/impl.bend as Nm
import ../impl.bend as Pm
import ../spec.bend as Sp
import ./kit.bend as K
import ./same.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F

# The names that an answer comes from
# -----------------------------------

def calls(f: Maybe<&2, Pm.Fit>) -> List<&2, List<&2, Word(8n)>>:
  match f:
    case None{}:
      Nil{}
    case Some{Pm.Fit{_, _, cs}}:
      cs

def fit(+t: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>) -> Maybe<&2, Pm.Fit>:
  Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c)

# the names that Prims.are looks at
def reach(n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n cs:
    case 0n _:
      Nil{}
    case 1n++m Nil{}:
      Nil{}
    case 1n++m Con{+c, rest}:
      Con{c, List.append(&2, List<&2, Word(8n)>, reach(m, t, calls(fit(t, c))), reach(1n+m, t, rest))}

def split(-t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, xs: List<&2, List<&2, Word(8n)>>, -ys: List<&2, List<&2, Word(8n)>>, h: Sp.Holds.at(t, ds, List.append(&2, List<&2, Word(8n)>, xs, ys))) ->
  K.P2(Sp.Holds.at(t, ds, xs), Sp.Holds.at(t, ds, ys)):
  match xs:
    case Nil{}:
      (Unit{}, h)
    case Con{+x, +rest}:
      (hx, h2) = h
      K.both(Sp.Holds.at(t, ds, rest), Sp.Holds.at(t, ds, ys), K.P2(Sp.Holds.at(t, ds, Con{x, rest}), Sp.Holds.at(t, ds, ys)), split(t, ds, rest, ys, h2), a => b => ((hx, a), b))

# One def
# -------

def good.at(-ds: List<&2, Bk.Def>, -p: Pm.Prim, -q: Pm.Prim, -us: List<&2, Pm.Prim>, +cs: List<&2, List<&2, Word(8n)>>, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>,
  +e: {q == p : Pm.Prim}, hu: {us == G.us(q) : List<&2, Pm.Prim>}, hb: {o == Some{G.tm(q, Con{c, cs})} : Maybe<Bk.Term>}, hc: {o == L.bod(El.Book.get(ds, c)) : Maybe<Bk.Term>}, hg: G.Goods(ds, us, cs)) -> G.Good<ds, p, c>:
  G.Good.mk{cs,
    (%e : L.Body(ds, c, G.tm(_, Con{c, cs})); %hc : {_ == Some{G.tm(q, Con{c, cs})} : Maybe<Bk.Term>}; hb),
    (%e : G.Goods(ds, G.us(_), cs); %hu : G.Goods(ds, _, cs); hg)}

# R: what the proof needs to know of the names that the def calls
def is.ok(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, -go: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -ds: List<&2, Bk.Def>, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Ok(o, c, f), hc: {o == L.bod(El.Book.get(ds, c)) : Maybe<Bk.Term>}, hr: R(calls(f)), +h: {Pm.Fit.is(f, p, go) == True{} : Bool},
  ih: @+us: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> R(cs) -> {go(us, cs) == True{} : Bool} -> G.Goods(ds, us, cs)) -> G.Good<ds, p, c>:
  match f:
    case None{}:
      K.ff(G.Good<ds, p, c>, h)
    case Some{Pm.Fit{+q, +us, +cs}}:
      (hu, hb) = hf
      +same = Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p))
      +e = I.id.inj(q, p, S.nat.eq(Pm.Prim.id(q), Pm.Prim.id(p), S.all.l(same, u => go(us, cs), h)))
      good.at(ds, p, q, us, cs, c, o, e, hu, hb, hc, ih(us, cs, hr, S.all.r(same, u => go(us, cs), h)))

def body.eq(-t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, -c: List<&2, Word(8n)>, h: {Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)) == El.Book.get(ds, c) : Maybe<Bk.Def>}) ->
  {L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))) == L.bod(El.Book.get(ds, c)) : Maybe<Bk.Term>}:
  %h : {L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))) == L.bod(_) : Maybe<Bk.Term>}
  {==}

# Many defs
# ---------

def are.ok(n: Nat, +t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, h: Sp.Holds.at(t, ds, reach(n, t, cs)), +hp: {Pm.Prims.are(n, t, ps, cs) == True{} : Bool}) -> G.Goods(ds, ps, cs):
  match n ps cs:
    case 0n Nil{} Nil{}:
      Unit{}
    case 0n Nil{} Con{+c, +cs2}:
      K.ff(G.Goods(ds, Nil{}, Con{c, cs2}), hp)
    case 0n Con{+p, +ps2} Nil{}:
      K.ff(G.Goods(ds, Con{p, ps2}, Nil{}), hp)
    case 0n Con{+p, +ps2} Con{+c, +cs2}:
      K.ff(G.Goods(ds, Con{p, ps2}, Con{c, cs2}), hp)
    case 1n++m Nil{} Nil{}:
      Unit{}
    case 1n++m Nil{} Con{+c, +cs2}:
      K.ff(G.Goods(ds, Nil{}, Con{c, cs2}), hp)
    case 1n++m Con{+p, +ps2} Nil{}:
      K.ff(G.Goods(ds, Con{p, ps2}, Nil{}), hp)
    case 1n++m Con{+p, +ps2} Con{+c, +cs2}:
      (hc, h2) = h
      +first = Pm.Fit.is(fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es))
      +h1 = S.all.l(first, u => Pm.Prims.are(1n+m, t, ps2, cs2), hp)
      +h2p = S.all.r(first, u => Pm.Prims.are(1n+m, t, ps2, cs2), hp)
      K.both(Sp.Holds.at(t, ds, reach(m, t, calls(fit(t, c)))), Sp.Holds.at(t, ds, reach(1n+m, t, cs2)), G.Goods(ds, Con{p, ps2}, Con{c, cs2}), split(t, ds, reach(m, t, calls(fit(t, c))), reach(1n+m, t, cs2), h2), ha => hb =>
        (is.ok(fit(t, c), p, vs => es => Pm.Prims.are(m, t, vs, es), ds, c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Sp.Holds.at(t, ds, reach(m, t, es)),
          F.fit.ok(Nm.Trie.get(Bk.Def, c, t), c), body.eq(t, ds, c, hc), ha, h1, vs => es => hr => hg => are.ok(m, t, ds, vs, es, hr, hg)),
          are.ok(1n+m, t, ds, ps2, cs2, hb, h2p)))

# The answer
# ----------

# the names that Prims.at looks at for k
def at.reach(+t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Con{k, reach(Pm.Prims.depth(), t, calls(fit(t, k)))}

def prim.if(ok: Bool, +p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.if(ok, p) == Some{q} : Maybe<&2, Pm.Prim>}) -> K.P2({ok == True{} : Bool}, {p == q : Pm.Prim}):
  match ok:
    case True{}:
      ({==}, K.inj2(Pm.Prim, p, q, h))
    case False{}:
      K.ns2(Pm.Prim, q, K.P2({False{} == True{} : Bool}, {p == q : Pm.Prim}), h)

def prim.ok(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, go: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -ds: List<&2, Bk.Def>, -c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data,
  hf: F.Ok(o, c, f), hc: {o == L.bod(El.Book.get(ds, c)) : Maybe<Bk.Term>}, hr: R(calls(f)), h: {Pm.Fit.prim(f, go) == Some{p} : Maybe<&2, Pm.Prim>},
  ih: @+us: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> R(cs) -> {go(us, cs) == True{} : Bool} -> G.Goods(ds, us, cs)) -> G.Good<ds, p, c>:
  match f:
    case None{}:
      K.ns2(Pm.Prim, p, G.Good<ds, p, c>, h)
    case Some{Pm.Fit{+q, +us, +cs}}:
      (hu, hb) = hf
      K.both({go(us, cs) == True{} : Bool}, {q == p : Pm.Prim}, G.Good<ds, p, c>, prim.if(go(us, cs), q, p, h), hg => e =>
        good.at(ds, p, q, us, cs, c, o, e, hu, hb, hc, ih(us, cs, hr, hg)))

# a def that is recognized as p has the body of p, and so do the defs that it calls
def at.ok.of(+t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Sp.Holds.at(t, ds, at.reach(t, k)), +p: Pm.Prim, hp: Sp.Is(t, k, p)) -> G.Good<ds, p, k>:
  (hc, h2) = h
  prim.ok(fit(t, k), p, vs => es => Pm.Prims.are(Pm.Prims.depth(), t, vs, es), ds, k, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, k, t))), es => Sp.Holds.at(t, ds, reach(Pm.Prims.depth(), t, es)),
    F.fit.ok(Nm.Trie.get(Bk.Def, k, t), k), body.eq(t, ds, k, hc), h2, hp, vs => es => hr => hg => are.ok(Pm.Prims.depth(), t, ds, vs, es, hr, hg))

def at.ok(+t: Nm.Trie<Bk.Def>, -ds: List<&2, Bk.Def>, h: Sp.Holds(t, ds), +k: List<&2, Word(8n)>, +p: Pm.Prim, hp: Sp.Is(t, k, p)) -> G.Good<ds, p, k>:
  at.ok.of(t, ds, k, h(at.reach(t, k)), p, hp)
