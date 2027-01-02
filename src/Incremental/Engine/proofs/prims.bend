# The engine: what Prims.at depends on
# ====================================
#
# It depends on the defs of the names that Prims.names gives, and so do these names.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Prims/impl.bend as Pm
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K1

# whether the def c is p, when f is what its body says; and then whether the next
# ones are what they should be
def names.fit(+px: List<&2, Word(8n)>, +c: List<&2, Word(8n)>, +t: Nm.Trie<(Bk.Def)>, +m: Nat, rest: List<&2, List<&2, Word(8n)>>, js: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  Eg.Fit.names(Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(px, 1n+m, t, rest, js), ds => ks => Eg.Prims.under(px, m, t, ds, ks))

def Are(+px: List<&2, Word(8n)>, f: Maybe<&2, Pm.Fit>, p: Pm.Prim, +m: Nat, +t: Nm.Trie<Bk.Def>, us: List<&2, Pm.Prim>, rest: List<&2, List<&2, Word(8n)>>) -> Bool:
  Sd.Bool.then(Pm.Fit.is(f, p, vs => ds => Pm.Prims.are(px, m, t, vs, ds)), u => Pm.Prims.are(px, 1n+m, t, us, rest))

# the names js are the last ones of those of cs
def under.rest.fit(+px: List<&2, Word(8n)>, f: Maybe<&2, Pm.Fit>, +js: List<&2, List<&2, Word(8n)>>, -m: Nat, -t: Nm.Trie<Bk.Def>, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Eg.Fit.names(f, js, ds => ks => Eg.Prims.under(px, m, t, ds, ks)), g, h),
  ih: @+cs: List<&2, List<&2, Word(8n)>> -> K.Same(V, Eg.Prims.under(px, m, t, cs, js), g, h) -> K.Same(V, js, g, h)) -> K.Same(V, js, g, h):
  match f:
    case Some{Pm.Fit{_, _, +cs}}:
      ih(cs, e)
    case None{}:
      e

def under.rest(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Eg.Prims.under(px, n, t, cs, js), g, h)) -> K.Same(V, js, g, h):
  match n cs:
    case _ Nil{}:
      e
    case 0n Con{_, _}:
      e
    case 1n++m Con{+c, +rest}:
      under.rest(px, 1n+m, t, rest, js, V, g, h,
        under.rest.fit(px, Pm.Def.fit(px, Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(px, 1n+m, t, rest, js), m, t, V, g, h,
          K1.p2.snd({Nm.Trie.get(V, c, g) == Nm.Trie.get(V, c, h) : Maybe<&2, V>}, K.Same(V, names.fit(px, c, t, m, rest, js), g, h), e),
          ds => x => under.rest(px, m, t, ds, Eg.Prims.under(px, 1n+m, t, rest, js), V, g, h, x)))

def are.same(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, us: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +e: K.Same(Bk.Def, Eg.Prims.under(px, n, t, cs, js), t, u)) ->
  {Pm.Prims.are(px, n, t, us, cs) == Pm.Prims.are(px, n, u, us, cs) : Bool}:
  match n us cs:
    case _ Nil{} Nil{}:
      {==}
    case _ Nil{} Con{_, _}:
      {==}
    case _ Con{_, _} Nil{}:
      {==}
    case 0n Con{_, _} Con{_, _}:
      {==}
    case 1n++m Con{+p, +us2} Con{+c, +rest}:
      -t3 = K.Same(Bk.Def, names.fit(px, c, t, m, rest, js), t, u)
      +t2 = Nm.Trie.get(Bk.Def, c, t)
      +t4 = Pm.Def.fit(px, t2, c)
      +t1 = Eg.Prims.under(px, 1n+m, t, rest, js)
      %K1.p2.fst({t2 == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, t3, e) :
        {Are(px, t4, p, m, t, us2, rest) == Are(px, Pm.Def.fit(px, _, c), p, m, u, us2, rest) : Bool}
      +tail = K1.p2.snd({t2 == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, t3, e)
      {\{Some: \{Pm.Fit: q => +vs2 => +cs2 => e2 => K.cong2(Bool, Bool, Bool, a => b => Sd.Bool.then(Sd.Bool.then(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), x2 => a), y => b), Pm.Prims.are(px, m, t, vs2, cs2), Pm.Prims.are(px, m, u, vs2, cs2), Pm.Prims.are(px, 1n+m, t, us2, rest), Pm.Prims.are(px, 1n+m, u, us2, rest), are.same(px, m, t, u, vs2, cs2, t1, e2), are.same(px, 1n+m, t, u, us2, rest, js, under.rest.fit(px, t4, t1, m, t, Bk.Def, t, u, tail, ds => x => under.rest(px, m, t, ds, t1, Bk.Def, t, u, x)))); \{}}; \{None: e2 => {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> @e2: K.Same(Bk.Def, Eg.Fit.names(f2, t1, ds2 => ks2 => Eg.Prims.under(px, m, t, ds2, ks2)), t, u) -> {Are(px, f2, p, m, t, us2, rest) == Are(px, f2, p, m, u, us2, rest) : Bool}}(t4, tail)

def under.same(+px: List<&2, Word(8n)>, n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +e: K.Same(Bk.Def, Eg.Prims.under(px, n, t, cs, js), t, u)) ->
  {Eg.Prims.under(px, n, t, cs, js) == Eg.Prims.under(px, n, u, cs, js) : List<&2, List<&2, Word(8n)>>}:
  match n cs:
    case _ Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n++m Con{+c, +rest}:
      +t5 = Nm.Trie.get(Bk.Def, c, t)
      -t4 = Eg.Prims.under(px, 1n+m, u, rest, js)
      -t3 = names.fit(px, c, t, m, rest, js)
      +t2 = Pm.Def.fit(px, t5, c)
      +t1 = Eg.Prims.under(px, 1n+m, t, rest, js)
      %K1.p2.fst({t5 == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, t3, t, u), e) :
        {Con{c, t3} ==
          Con{c, Eg.Fit.names(Pm.Def.fit(px, _, c), t4, ds => ks => Eg.Prims.under(px, m, u, ds, ks))} : List<&2, List<&2, Word(8n)>>}
      +tail = K1.p2.snd({t5 == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, t3, t, u), e)
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, x => Con{c, x},
        t3,
        Eg.Fit.names(t2, t4, ds => ks => Eg.Prims.under(px, m, u, ds, ks)),
        {\{Some: \{Pm.Fit: _ => _ => +cs2 => e2 => (%under.same(px, 1n+m, t, u, rest, js, under.rest.fit(px, t2, t1, m, t, Bk.Def, t, u, tail, ds => x => under.rest(px, m, t, ds, t1, Bk.Def, t, u, x))) : {Eg.Prims.under(px, m, t, cs2, t1) == Eg.Prims.under(px, m, u, cs2, _) : List<&2, List<&2, Word(8n)>>}; under.same(px, m, t, u, cs2, t1, e2)); \{}}; \{None: e2 => under.same(px, 1n+m, t, u, rest, js, under.rest.fit(px, t2, t1, m, t, Bk.Def, t, u, tail, ds => x => under.rest(px, m, t, ds, t1, Bk.Def, t, u, x))); \{}}} : @f2: Maybe<&2, Pm.Fit> -> @e2: K.Same(Bk.Def, Eg.Fit.names(f2, t1, ds3 => x3 => Eg.Prims.under(px, m, t, ds3, x3)), t, u) -> {Eg.Fit.names(f2, t1, ds3 => x3 => Eg.Prims.under(px, m, t, ds3, x3)) == Eg.Fit.names(f2, t4, ds3 => x3 => Eg.Prims.under(px, m, u, ds3, x3)) : List<&2, List<&2, Word(8n)>>}}(t2, tail))
# The def k
# ---------


def at.same(+t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: K.Same(Bk.Def, Eg.Prims.names(t, k), t, u)) -> {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}:
  +t3 = Nm.Trie.get(Bk.Def, k, t)
  +t1 = Pm.Def.fit(Pm.Px.of(k), t3, k)
  -t2 = K.Same(Bk.Def, Eg.Fit.names(t1, Nil{}, ds => ks => Eg.Prims.under(Pm.Px.of(k), Pm.Prims.depth(), t, ds, ks)), t, u)
  %K1.p2.fst({t3 == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, t2, e) : {Pm.Prims.at.px(Pm.Px.of(k), t, k) == Pm.Px.check(Pm.Px.of(k), Pm.Fit.prim(Pm.Def.fit(Pm.Px.of(k), _, k), us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), u, us, cs))) : Maybe<&2, Pm.Prim>}
  Equal.cong(Maybe<&2, Pm.Prim>, Maybe<&2, Pm.Prim>, m => Pm.Px.check(Pm.Px.of(k), m), Pm.Fit.prim(t1, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t, us, cs)), Pm.Fit.prim(t1, us => cs => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), u, us, cs)), {\{Some: \{Pm.Fit: p => +us2 => +cs2 => e2 => (%are.same(Pm.Px.of(k), Pm.Prims.depth(), t, u, us2, cs2, Nil{}, e2) : {Pm.Prim.if(Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t, us2, cs2), p) == Pm.Prim.if(_, p) : Maybe<&2, Pm.Prim>}; {==}); \{}}; \{None: e2 => {==}; \{}}} : @f2: Maybe<&2, Pm.Fit> -> @+e2: K.Same(Bk.Def, Eg.Fit.names(f2, Nil{}, ds2 => ks2 => Eg.Prims.under(Pm.Px.of(k), Pm.Prims.depth(), t, ds2, ks2)), t, u) -> {Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), t, us3, cs3)) == Pm.Fit.prim(f2, us3 => cs3 => Pm.Prims.are(Pm.Px.of(k), Pm.Prims.depth(), u, us3, cs3)) : Maybe<&2, Pm.Prim>}}(t1, K1.p2.snd({t3 == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, t2, e)))
