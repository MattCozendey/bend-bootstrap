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

# whether the def c is p, when f is what its body says; and then whether the next
# ones are what they should be
def Are(f: Maybe<&2, Pm.Fit>, p: Pm.Prim, +m: Nat, +t: Nm.Trie<Bk.Def>, us: List<&2, Pm.Prim>, rest: List<&2, List<&2, Word(8n)>>) -> Bool:
  Pm.Bool.all(Pm.Fit.is(f, p, vs => ds => Pm.Prims.are(m, t, vs, ds)), u => Pm.Prims.are(1n+m, t, us, rest))

# the names js are the last ones of those of cs
def under.rest.fit(f: Maybe<&2, Pm.Fit>, +js: List<&2, List<&2, Word(8n)>>, -m: Nat, -t: Nm.Trie<Bk.Def>, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Eg.Fit.names(f, js, ds => ks => Eg.Prims.under(m, t, ds, ks)), g, h),
  ih: @+cs: List<&2, List<&2, Word(8n)>> -> K.Same(V, Eg.Prims.under(m, t, cs, js), g, h) -> K.Same(V, js, g, h)) -> K.Same(V, js, g, h):
  match f:
    case Some{Pm.Fit{_, _, +cs}}:
      ih(cs, e)
    case None{}:
      e

def under.rest(n: Nat, +t: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, -V: Data, -g: Nm.Trie<V>, -h: Nm.Trie<V>, e: K.Same(V, Eg.Prims.under(n, t, cs, js), g, h)) -> K.Same(V, js, g, h):
  match n cs:
    case 0n Nil{}:
      e
    case 0n Con{c, r}:
      e
    case 1n+m Nil{}:
      e
    case 1n++m Con{+c, +rest}:
      under.rest(1n+m, t, rest, js, V, g, h,
        under.rest.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), m, t, V, g, h,
          K.p2.snd({Nm.Trie.get(V, c, g) == Nm.Trie.get(V, c, h) : Maybe<&2, V>}, K.Same(V, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)), g, h), e),
          ds => x => under.rest(m, t, ds, Eg.Prims.under(1n+m, t, rest, js), V, g, h, x)))

# Answers
# -------

def are.fit(f: Maybe<&2, Pm.Fit>, +p: Pm.Prim, +m: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +us: List<&2, Pm.Prim>, +rest: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>,
  e: K.Same(Bk.Def, Eg.Fit.names(f, js, ds => ks => Eg.Prims.under(m, t, ds, ks)), t, u),
  ih: @+vs: List<&2, Pm.Prim> -> @+cs: List<&2, List<&2, Word(8n)>> -> K.Same(Bk.Def, Eg.Prims.under(m, t, cs, js), t, u) -> {Pm.Prims.are(m, t, vs, cs) == Pm.Prims.are(m, u, vs, cs) : Bool},
  r: {Pm.Prims.are(1n+m, t, us, rest) == Pm.Prims.are(1n+m, u, us, rest) : Bool}) -> {Are(f, p, m, t, us, rest) == Are(f, p, m, u, us, rest) : Bool}:
  match f:
    case Some{Pm.Fit{+q, +vs, +cs}}:
      K.cong2(Bool, Bool, Bool, a => b => Pm.Bool.all(Pm.Bool.all(Nat.is_eq(Pm.Prim.id(q), Pm.Prim.id(p)), x => a), y => b),
        Pm.Prims.are(m, t, vs, cs), Pm.Prims.are(m, u, vs, cs), Pm.Prims.are(1n+m, t, us, rest), Pm.Prims.are(1n+m, u, us, rest), ih(vs, cs, e), r)
    case None{}:
      {==}

def are.same(n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, us: List<&2, Pm.Prim>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +e: K.Same(Bk.Def, Eg.Prims.under(n, t, cs, js), t, u)) ->
  {Pm.Prims.are(n, t, us, cs) == Pm.Prims.are(n, u, us, cs) : Bool}:
  match n us cs:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Nil{} Con{_, _}:
      {==}
    case 0n Con{_, _} Nil{}:
      {==}
    case 0n Con{_, _} Con{_, _}:
      {==}
    case 1n+m Nil{} Nil{}:
      {==}
    case 1n+m Nil{} Con{_, _}:
      {==}
    case 1n+m Con{_, _} Nil{}:
      {==}
    case 1n++m Con{+p, +us2} Con{+c, +rest}:
      %K.p2.fst({Nm.Trie.get(Bk.Def, c, t) == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)), t, u), e) :
        {Are(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), p, m, t, us2, rest) == Are(Pm.Def.fit(_, c), p, m, u, us2, rest) : Bool}
      +tail = K.p2.snd({Nm.Trie.get(Bk.Def, c, t) == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)), t, u), e)
      are.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), p, m, t, u, us2, rest, Eg.Prims.under(1n+m, t, rest, js), tail, vs => ds => x => are.same(m, t, u, vs, ds, Eg.Prims.under(1n+m, t, rest, js), x),
        are.same(1n+m, t, u, us2, rest, js, under.rest.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), m, t, Bk.Def, t, u, tail, ds => x => under.rest(m, t, ds, Eg.Prims.under(1n+m, t, rest, js), Bk.Def, t, u, x))))

# Names
# -----

def under.fit(f: Maybe<&2, Pm.Fit>, +m: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>,
  e: K.Same(Bk.Def, Eg.Fit.names(f, js, ds => x => Eg.Prims.under(m, t, ds, x)), t, u),
  ih: @+cs: List<&2, List<&2, Word(8n)>> -> K.Same(Bk.Def, Eg.Prims.under(m, t, cs, js), t, u) -> {Eg.Prims.under(m, t, cs, js) == Eg.Prims.under(m, u, cs, js) : List<&2, List<&2, Word(8n)>>},
  r: {js == ks : List<&2, List<&2, Word(8n)>>}) -> {Eg.Fit.names(f, js, ds => x => Eg.Prims.under(m, t, ds, x)) == Eg.Fit.names(f, ks, ds => x => Eg.Prims.under(m, u, ds, x)) : List<&2, List<&2, Word(8n)>>}:
  match f:
    case Some{Pm.Fit{_, _, +cs}}:
      %r : {Eg.Prims.under(m, t, cs, js) == Eg.Prims.under(m, u, cs, _) : List<&2, List<&2, Word(8n)>>}
      ih(cs, e)
    case None{}:
      r

def under.same(n: Nat, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, cs: List<&2, List<&2, Word(8n)>>, +js: List<&2, List<&2, Word(8n)>>, +e: K.Same(Bk.Def, Eg.Prims.under(n, t, cs, js), t, u)) ->
  {Eg.Prims.under(n, t, cs, js) == Eg.Prims.under(n, u, cs, js) : List<&2, List<&2, Word(8n)>>}:
  match n cs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n++m Con{+c, +rest}:
      %K.p2.fst({Nm.Trie.get(Bk.Def, c, t) == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)), t, u), e) :
        {Con{c, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks))} ==
          Con{c, Eg.Fit.names(Pm.Def.fit(_, c), Eg.Prims.under(1n+m, u, rest, js), ds => ks => Eg.Prims.under(m, u, ds, ks))} : List<&2, List<&2, Word(8n)>>}
      +tail = K.p2.snd({Nm.Trie.get(Bk.Def, c, t) == Nm.Trie.get(Bk.Def, c, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)), t, u), e)
      Equal.cong(List<&2, List<&2, Word(8n)>>, List<&2, List<&2, Word(8n)>>, x => Con{c, x},
        Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), ds => ks => Eg.Prims.under(m, t, ds, ks)),
        Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, u, rest, js), ds => ks => Eg.Prims.under(m, u, ds, ks)),
        under.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), m, t, u, Eg.Prims.under(1n+m, t, rest, js), Eg.Prims.under(1n+m, u, rest, js), tail, ds => x => under.same(m, t, u, ds, Eg.Prims.under(1n+m, t, rest, js), x),
          under.same(1n+m, t, u, rest, js, under.rest.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, c, t), c), Eg.Prims.under(1n+m, t, rest, js), m, t, Bk.Def, t, u, tail, ds => x => under.rest(m, t, ds, Eg.Prims.under(1n+m, t, rest, js), Bk.Def, t, u, x)))))

# The def k
# ---------

# two maps that say the same of the names of k give the same names
def names.same(+t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: K.Same(Bk.Def, Eg.Prims.names(t, k), t, u)) -> {Eg.Prims.names(t, k) == Eg.Prims.names(u, k) : List<&2, List<&2, Word(8n)>>}:
  under.same(1n+Pm.Prims.depth(), t, u, [k], Nil{}, e)

def at.fit(f: Maybe<&2, Pm.Fit>, +t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +e: K.Same(Bk.Def, Eg.Fit.names(f, Nil{}, ds => ks => Eg.Prims.under(Pm.Prims.depth(), t, ds, ks)), t, u)) ->
  {Pm.Fit.prim(f, us => cs => Pm.Prims.are(Pm.Prims.depth(), t, us, cs)) == Pm.Fit.prim(f, us => cs => Pm.Prims.are(Pm.Prims.depth(), u, us, cs)) : Maybe<&2, Pm.Prim>}:
  match f:
    case Some{Pm.Fit{+p, +us, +cs}}:
      Equal.cong(Bool, Maybe<&2, Pm.Prim>, b => Pm.Prim.if(b, p), Pm.Prims.are(Pm.Prims.depth(), t, us, cs), Pm.Prims.are(Pm.Prims.depth(), u, us, cs), are.same(Pm.Prims.depth(), t, u, us, cs, Nil{}, e))
    case None{}:
      {==}

# and the same answer
def at.same(+t: Nm.Trie<Bk.Def>, +u: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>, +e: K.Same(Bk.Def, Eg.Prims.names(t, k), t, u)) -> {Pm.Prims.at(t, k) == Pm.Prims.at(u, k) : Maybe<&2, Pm.Prim>}:
  %K.p2.fst({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, k, t), k), Nil{}, ds => ks => Eg.Prims.under(Pm.Prims.depth(), t, ds, ks)), t, u), e) :
    {Pm.Prims.at(t, k) == Pm.Fit.prim(Pm.Def.fit(_, k), us => cs => Pm.Prims.are(Pm.Prims.depth(), u, us, cs)) : Maybe<&2, Pm.Prim>}
  at.fit(Pm.Def.fit(Nm.Trie.get(Bk.Def, k, t), k), t, u, K.p2.snd({Nm.Trie.get(Bk.Def, k, t) == Nm.Trie.get(Bk.Def, k, u) : Maybe<&2, Bk.Def>}, K.Same(Bk.Def, Eg.Fit.names(Pm.Def.fit(Nm.Trie.get(Bk.Def, k, t), k), Nil{}, ds => ks => Eg.Prims.under(Pm.Prims.depth(), t, ds, ks)), t, u), e))
