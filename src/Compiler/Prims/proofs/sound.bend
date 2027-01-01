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
import ../../../Book/Same/proof.bend as S
import ./call.bend as L
import ./good.bend as G
import ./ids.bend as I
import ./fit.bend as F
import ./rn_name.bend as N
import ./rn_term.bend as T

# The names that an answer comes from
# -----------------------------------

def calls(f: Maybe<&2, Pm.Fit>) -> List<&2, List<&2, Word(8n)>>:
  match f:
    case None{}:
      Nil{}
    case Some{Pm.Fit{_, _, cs}}:
      cs

def fit(+px: List<&2, Word(8n)>, +t: Nm.Trie<Bk.Def>, +c: List<&2, Word(8n)>) -> Maybe<&2, Pm.Fit>:
  Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c)

# the names that Prims.are looks at
def reach(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n cs:
    case 0n _:
      Nil{}
    case 1n++m Nil{}:
      Nil{}
    case 1n++m Con{+c, rest}:
      Con{c, List.append(&2, List<&2, Word(8n)>, reach(px, m, t, calls(fit(px, t, c))), reach(px, 1n+m, t, rest))}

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

# R: what the proof needs to know of the names that the def calls. Through r,
# the def is Ren.name(r, c), in the book ds
def is.ok(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, -go: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -ds: List<&2, Bk.Def>, +c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data, +r: Pm.Ren,
  hf: F.OkV(r, o, c, f), hc: {T.Mt.ren(r, o) == L.bod(El.Book.get(ds, Pm.Ren.name(r, c))) : Maybe<Bk.Term>}, hr: R(calls(f)), +h: {Pm.Fit.is(f, p, go) == True{} : Bool},
  ih: @+us: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> R(cs) -> {go(us, cs) == True{} : Bool} -> G.Goods(ds, us, Pm.Ren.names(r, cs))) -> G.Good<ds, p, Pm.Ren.name(r, c)>:
  match f:
    case None{}:
      K.ff(G.Good<ds, p, Pm.Ren.name(r, c)>, h)
    case Some{Pm.Fit{+q, +us, +cs}}:
      (hu, hb) = hf
      +same = Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p))
      +e = I.id.inj(q, p, S.nat.eq(Pm.Prim.id(q), Pm.Prim.id(p), S.then.l(same, u => go(us, cs), h)))
      good.at(ds, p, q, us, Pm.Ren.names(r, cs), Pm.Ren.name(r, c), T.Mt.ren(r, o), e, hu, hb, hc, ih(us, cs, hr, S.then.r(same, u => go(us, cs), h)))

def bod.ren(+r: Pm.Ren, m: Maybe<Bk.Def>) -> {L.bod(T.Mdef.ren(r, m)) == T.Mt.ren(r, L.bod(m)) : Maybe<Bk.Term>}:
  match m:
    case None{}:
      {==}
    case Some{Bk.Def{_, _, _, _}}:
      {==}

# the body of c in the book that Prims reads through r
def body.v(+r: Pm.Ren, +ok: N.Ok(r), -t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +c: List<&2, Word(8n)>, h: {Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)) == El.Book.get(ds, c) : Maybe<Bk.Def>}) ->
  {T.Mt.ren(r, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)))) == L.bod(El.Book.get(T.Defs.ren(r, ds), Pm.Ren.name(r, c))) : Maybe<Bk.Term>}:
  %Equal.sym(Maybe<Bk.Def>, El.Book.get(T.Defs.ren(r, ds), Pm.Ren.name(r, c)), T.Mdef.ren(r, El.Book.get(ds, c)), T.get(r, ok, ds, c)) :
    {T.Mt.ren(r, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)))) == L.bod(_) : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Term>, L.bod(T.Mdef.ren(r, El.Book.get(ds, c))), T.Mt.ren(r, L.bod(El.Book.get(ds, c))), bod.ren(r, El.Book.get(ds, c))) :
    {T.Mt.ren(r, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)))) == _ : Maybe<Bk.Term>}
  %Equal.sym(Maybe<Bk.Def>, Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t)), El.Book.get(ds, c), h) : {T.Mt.ren(r, L.bod(_)) == T.Mt.ren(r, L.bod(El.Book.get(ds, c))) : Maybe<Bk.Term>}
  {==}

# Many defs
# ---------

def are.ok(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +ok: N.Ok(Pm.Px.ren(px)), ps: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, h: Sp.Holds.at(t, ds, reach(px, n, t, cs)),
  +hp: {Pm.Prims.are(px, n, t, ps, cs) == True{} : Bool}) -> G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), ps, Pm.Ren.names(Pm.Px.ren(px), cs)):
  match n ps cs:
    case 0n Nil{} Nil{}:
      Unit{}
    case 0n Nil{} Con{+c, +cs2}:
      K.ff(G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), Nil{}, Pm.Ren.names(Pm.Px.ren(px), Con{c, cs2})), hp)
    case 0n Con{+p, +ps2} Nil{}:
      K.ff(G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), Con{p, ps2}, Nil{}), hp)
    case 0n Con{+p, +ps2} Con{+c, +cs2}:
      K.ff(G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), Con{p, ps2}, Pm.Ren.names(Pm.Px.ren(px), Con{c, cs2})), hp)
    case 1n++m Nil{} Nil{}:
      Unit{}
    case 1n++m Nil{} Con{+c, +cs2}:
      K.ff(G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), Nil{}, Pm.Ren.names(Pm.Px.ren(px), Con{c, cs2})), hp)
    case 1n++m Con{+p, +ps2} Nil{}:
      K.ff(G.Goods(T.Defs.ren(Pm.Px.ren(px), ds), Con{p, ps2}, Nil{}), hp)
    case 1n++m Con{+p, +ps2} Con{+c, +cs2}:
      (hc, h2) = h
      +r = Pm.Px.ren(px)
      +vs = T.Defs.ren(r, ds)
      +first = Pm.Fit.is(fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es))
      +h1 = S.then.l(first, u => Pm.Prims.are(px, 1n+m, t, ps2, cs2), hp)
      +h2p = S.then.r(first, u => Pm.Prims.are(px, 1n+m, t, ps2, cs2), hp)
      K.both(Sp.Holds.at(t, ds, reach(px, m, t, calls(fit(px, t, c)))), Sp.Holds.at(t, ds, reach(px, 1n+m, t, cs2)), G.Goods(vs, Con{p, ps2}, Pm.Ren.names(r, Con{c, cs2})),
        split(t, ds, reach(px, m, t, calls(fit(px, t, c))), reach(px, 1n+m, t, cs2), h2), ha => hb =>
        (is.ok(fit(px, t, c), p, vs => es => Pm.Prims.are(px, m, t, vs, es), vs, c, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, c, t))), es => Sp.Holds.at(t, ds, reach(px, m, t, es)), r,
          F.fit.ok(px, Nm.Trie.get(Bk.Def, c, t), c, ok), body.v(r, ok, t, ds, c, hc), ha, h1, us => es => hr => hg => are.ok(px, m, t, ds, ok, us, es, hr, hg)),
          are.ok(px, 1n+m, t, ds, ok, ps2, cs2, hb, h2p)))

# The answer
# ----------

# the names that Prims.at looks at for k
def at.reach(+t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  Con{k, reach(Pm.Px.of(k), Pm.Prims.depth(), t, calls(fit(Pm.Px.of(k), t, k)))}

def prim.if(ok: Bool, +p: Pm.Prim, +q: Pm.Prim, h: {Pm.Prim.if(ok, p) == Some{q} : Maybe<&2, Pm.Prim>}) -> K.P2({ok == True{} : Bool}, {p == q : Pm.Prim}):
  match ok:
    case True{}:
      ({==}, K.inj2(Pm.Prim, p, q, h))
    case False{}:
      K.ns2(Pm.Prim, q, K.P2({False{} == True{} : Bool}, {p == q : Pm.Prim}), h)

def prim.ok(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, go: List<&2, Pm.Prim> -> List<&2, List<&2, Word(8n)>> -> Bool, -ds: List<&2, Bk.Def>, +c: List<&2, Word(8n)>, -o: Maybe<Bk.Term>, -R: List<&2, List<&2, Word(8n)>> -> Data, +r: Pm.Ren,
  hf: F.OkV(r, o, c, f), hc: {T.Mt.ren(r, o) == L.bod(El.Book.get(ds, Pm.Ren.name(r, c))) : Maybe<Bk.Term>}, hr: R(calls(f)), h: {Pm.Fit.prim(f, go) == Some{p} : Maybe<&2, Pm.Prim>},
  ih: @+us: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> R(cs) -> {go(us, cs) == True{} : Bool} -> G.Goods(ds, us, Pm.Ren.names(r, cs))) -> G.Good<ds, p, Pm.Ren.name(r, c)>:
  match f:
    case None{}:
      K.ns2(Pm.Prim, p, G.Good<ds, p, Pm.Ren.name(r, c)>, h)
    case Some{Pm.Fit{+q, +us, +cs}}:
      (hu, hb) = hf
      K.both({go(us, cs) == True{} : Bool}, {q == p : Pm.Prim}, G.Good<ds, p, Pm.Ren.name(r, c)>, prim.if(go(us, cs), q, p, h), hg => e =>
        good.at(ds, p, q, us, Pm.Ren.names(r, cs), Pm.Ren.name(r, c), T.Mt.ren(r, o), e, hu, hb, hc, ih(us, cs, hr, hg)))

# the swap through which Prims reads the def k, and the book and the name of k
# there
def R(+k: List<&2, Word(8n)>) -> Pm.Ren:
  Pm.Px.ren(Pm.Px.of(k))

def V(+k: List<&2, Word(8n)>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  T.Defs.ren(R(k), ds)

def Vk(+k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Pm.Ren.name(R(k), k)

def check.of(+px: List<&2, Word(8n)>, m: Maybe<&2, Pm.Prim>, +p: Pm.Prim, h: {Pm.Px.check(px, m) == Some{p} : Maybe<&2, Pm.Prim>}) ->
  K.P2(N.Ok(Pm.Px.ren(px)), {m == Some{p} : Maybe<&2, Pm.Prim>}):
  match m:
    case None{}:
      K.ns2(Pm.Prim, p, K.P2(N.Ok(Pm.Px.ren(px)), {None{} == Some{p} : Maybe<&2, Pm.Prim>}), h)
    case Some{+q}:
      K.both({Pm.Ren.ok(Pm.Px.ren(px)) == True{} : Bool}, {q == p : Pm.Prim}, K.P2(N.Ok(Pm.Px.ren(px)), {Some{q} == Some{p} : Maybe<&2, Pm.Prim>}), prim.if(Pm.Ren.ok(Pm.Px.ren(px)), q, p, h), o => e =>
        (o, (%e : {Some{q} == Some{_} : Maybe<&2, Pm.Prim>}; {==})))

def at.of(+t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, h: Sp.Holds.at(t, ds, at.reach(t, k)), +p: Pm.Prim, +ok: N.Ok(R(k)),
  hp: {Pm.Def.prim(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, t), k, t) == Some{p} : Maybe<&2, Pm.Prim>}) -> G.Good<V(k, ds), p, Vk(k)>:
  (hc, h2) = h
  +px = Pm.Px.of(k)
  prim.ok(fit(px, t, k), p, vs => es => Pm.Prims.are(px, Pm.Prims.depth(), t, vs, es), V(k, ds), k, L.bod(Sp.Defs.first(Nm.Trie.get(Bk.Def, k, t))), es => Sp.Holds.at(t, ds, reach(px, Pm.Prims.depth(), t, es)), R(k),
    F.fit.ok(px, Nm.Trie.get(Bk.Def, k, t), k, ok), body.v(R(k), ok, t, ds, k, hc), h2, hp, vs => es => hr => hg => are.ok(px, Pm.Prims.depth(), t, ds, ok, vs, es, hr, hg))

# a def that is recognized as p is read through a swap, and there it has the body
# of p, and so do the defs that it calls
def at.both(+t: Nm.Trie<Bk.Def>, +ds: List<&2, Bk.Def>, h: Sp.Holds(t, ds), +k: List<&2, Word(8n)>, +p: Pm.Prim, hp: Sp.Is(t, k, p)) -> K.P2(N.Ok(R(k)), G.Good<V(k, ds), p, Vk(k)>):
  K.both(N.Ok(R(k)), {Pm.Def.prim(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, t), k, t) == Some{p} : Maybe<&2, Pm.Prim>}, K.P2(N.Ok(R(k)), G.Good<V(k, ds), p, Vk(k)>),
    check.of(Pm.Px.of(k), Pm.Def.prim(Pm.Px.of(k), Nm.Trie.get(Bk.Def, k, t), k, t), p, hp), +o => e => (o, at.of(t, ds, k, h(at.reach(t, k)), p, o, e)))
