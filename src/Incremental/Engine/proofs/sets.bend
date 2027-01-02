# The engine: sets of names
# =========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../impl.bend as Eg
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# Bools
# -----

# Lists of names
# --------------

# k is one of the names ks
def xor.go(+k: List<&2, Word(8n)>) -> U32:
  U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261)))))))))))))))))

def In(-ks: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>) -> Data:
  K1.Yes(Sd.Names.has(ks, k))

# k is none of them
def Out(-ks: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>) -> Data:
  K1.No(Sd.Names.has(ks, k))

def in.here(+k: List<&2, Word(8n)>, -ks: List<&2, List<&2, Word(8n)>>) -> In(Con{k, ks}, k):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) :
    K1.Yes(Bool.or(_, Sd.Names.has(ks, k)))
  {==}

def in.there(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(ks, k)) -> In(Con{j, ks}, k):
  Bo.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(ks, k), h)

# js are names of ks
def Sub(js: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K1.P2(In(ks, j), Sub(rest, ks))

def sub.con(js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: Sub(js, ks)) -> Sub(js, Con{k, ks}):
  match js:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match h:
        case Tuple{fst, snd}:
          +head = head
          Tuple{Bo.or.r(Sd.Name.is_eq(k, head), Sd.Names.has(ks, head), fst), sub.con(tail, ks, k, snd)}

def sub.refl(ks: List<&2, List<&2, Word(8n)>>) -> Sub(ks, ks):
  match ks:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      +head = head
      +tail = tail
      Tuple{in.here(head, tail), sub.con(tail, tail, head, sub.refl(tail))}

# each of the names ks comes once
def Once(ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      K1.P2(Out(rest, k), Once(rest))

# Picked
# ------

def Keys(ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Unit>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      Nm.Trie.set(Unit, k, Some{Unit{}}, Keys(rest))

def Good(s: Eg.Picked) -> Data:
  match s:
    case Eg.Picked{ks, t}:
      K1.P2({t == Keys(ks) : Nm.Trie<Unit>}, Once(ks))

def keys.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Keys(ks))) == Sd.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      -t1 = Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest))
      By.bool.of(Sd.Name.is_eq(j, k), b => {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, t1)) == Bool.or(b, Sd.Names.has(rest, k)) : Bool}, e => (%Np.name.eq(j, k, e) : K1.Yes(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, t1))); %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, t1), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, Keys(rest))) : K1.Yes(Maybe.is_some(&2, Unit, _)); {==}), e => (%Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, t1), Nm.Trie.get(Unit, k, Keys(rest)), Np.get.other(Unit, k, j, Some{Unit{}}, Keys(rest), Np.name.sym(j, k, e))) : {Maybe.is_some(&2, Unit, _) == Sd.Names.has(rest, k) : Bool}; keys.has(rest, k)))

# s has the names of its list
def picked.has(s: Eg.Picked, +k: List<&2, Word(8n)>, g: Good(s)) -> {Eg.Picked.has(s, k) == Te.has.names(s, k) : Bool}:
  match s:
    case Eg.Picked{+ks, +t}:
      %Equal.sym(Nm.Trie<Unit>, t, Keys(ks), K1.p2.fst({t == Keys(ks) : Nm.Trie<Unit>}, Once(ks), g)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _)) == Sd.Names.has(ks, k) : Bool}
      keys.has(ks, k)

def picked.once(s: Eg.Picked, g: Good(s)) -> Once(Eg.Picked.names(s)):
  match s:
    case Eg.Picked{_, _}:
      match g:
        case Tuple{_, snd}:
          snd

def good.empty() -> Good(Eg.Picked.empty()):
  Tuple{{==}, Unit{}}

def add.good(+k: List<&2, Word(8n)>, +s: Eg.Picked, +g: Good(s)) -> Good(Eg.Picked.add(k, s)):
  {\{False: \{Eg.Picked: ks => t => +g3 => e2 => (-t1 = Nm.Trie.put(Unit, t, xor.go(k), xor.go(k), k, Some{Unit{}}); (+ks = ks; Tuple{{\{Tuple: g1 => g2 => (%g1 : {t1 == Nm.Trie.put(Unit, _, xor.go(k), xor.go(k), k, Some{Unit{}}) : Nm.Trie<Unit>}; {==})} : Good(Eg.Picked{ks, t}) -> {t1 == Nm.Trie.put(Unit, Keys(ks), xor.go(k), xor.go(k), k, Some{Unit{}}) : Nm.Trie<Unit>}}(g3), Tuple{{\{Tuple: g1 => g2 => (%keys.has(ks, k) : K1.No(_); (%g1 : K1.No(Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _))); e2))} : Good(Eg.Picked{ks, t}) -> K1.No(Sd.Names.has(ks, k))}(g3), picked.once(Eg.Picked{ks, t}, g3)}})); \{}}; \{True: s2 => g3 => e2 => g3; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @+g3: Good(s2) -> @e2: {Eg.Picked.has(s2, k) == b2 : Bool} -> Good(Eg.Picked.if(b2, k, s2))}(Eg.Picked.has(s, k), s, g, {==})

def adds.good(ks: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +g: Good(s)) -> Good(Eg.Picked.adds(ks, s)):
  match ks:
    case Nil{}:
      g
    case Con{head, tail}:
      +head = head
      adds.good(tail, Eg.Picked.if(Eg.Picked.has(s, head), head, s), add.good(head, s, g))

def of.good(+ks: List<&2, List<&2, Word(8n)>>) -> Good(Eg.Picked.of(ks)):
  adds.good(ks, Eg.Picked{[], Nm.Trie.empty{}}, good.empty())

def add.here(+k: List<&2, Word(8n)>, +s: Eg.Picked, +g: Good(s)) -> In(Eg.Picked.names(Eg.Picked.add(k, s)), k):
  {\{False: \{Eg.Picked: ks => _ => g2 => e2 => in.here(k, ks); \{}}; \{True: s2 => g2 => e2 => (%picked.has(s2, k, g2) : K1.Yes(_); e2); \{}}} : @b2: Bool -> @s2: Eg.Picked -> @+g2: Good(s2) -> @e2: {Eg.Picked.has(s2, k) == b2 : Bool} -> In(Eg.Picked.names(Eg.Picked.if(b2, k, s2)), k)}(Eg.Picked.has(s, k), s, g, {==})

def add.keep(+j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  {\{False: \{Eg.Picked: ks => _ => h2 => Bo.or.r(Sd.Name.is_eq(j, k), Sd.Names.has(ks, k), h2); \{}}; \{True: s2 => h2 => h2; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @h2: In(Eg.Picked.names(s2), k) -> In(Eg.Picked.names(Eg.Picked.if(b2, j, s2)), k)}(Eg.Picked.has(s, j), s, h)

def adds.keep(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      adds.keep(rest, Eg.Picked.add(j, s), k, add.keep(j, s, k, h))

def adds.here(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: Good(s), h: In(js, k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      K1.ff(In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      +t1 = Eg.Picked.add(j, s)
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: K1.Yes(Bool.or(b, Sd.Names.has(rest, k))) -> In(Eg.Picked.names(Eg.Picked.adds(rest, t1)), k), e => h2 => adds.keep(rest, t1, k, (%Np.name.eq(j, k, e) : In(Eg.Picked.names(t1), _); add.here(j, s, g) : In(Eg.Picked.names(t1), k))), e => h2 => adds.here(rest, t1, k, add.good(j, s, g), h2))(h)

def of.here(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(ks, k)) -> In(Eg.Picked.names(Eg.Picked.of(ks)), k):
  adds.here(ks, Eg.Picked{[], Nm.Trie.empty{}}, k, good.empty(), h)

def others.out(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: K1.Yes(Eg.Picked.has(s, k))) -> Out(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Eg.Picked.has(s, j), b => Out(Eg.Picked.others.if(b, j, Eg.Picked.others(rest, s)), k), e => others.out(rest, s, k, h), e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, By.bool.of(Sd.Name.is_eq(j, k), b2 => K1.No(b2), e2 => K1.ft(K1.No(True{}), (%h : {_ == False{} : Bool}; (%Np.name.eq(j, k, e2) : K1.No(Eg.Picked.has(s, _)); e : K1.No(Eg.Picked.has(s, k))))), e2 => {==})) : K1.No(Bool.or(_, Sd.Names.has(Eg.Picked.others(rest, s), k))); others.out(rest, s, k, h)))

def others.in(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: K1.No(Eg.Picked.has(s, k)), i: In(js, k)) -> In(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      K1.ff(In(js, k), i)
    case Con{+j, +rest}:
      +t2 = Eg.Picked.has(s, j)
      +t1 = Eg.Picked.others(rest, s)
      By.bool.of(Sd.Name.is_eq(j, k), c => @i2: K1.Yes(Bool.or(c, Sd.Names.has(rest, k))) -> In(Eg.Picked.others.if(t2, j, t1), k), +e => i2 => (%Np.name.eq(j, k, e) : In(Eg.Picked.others.if(t2, j, t1), _); By.bool(t2, +b => @h2: K1.No(b) -> In(Eg.Picked.others.if(b, j, t1), j), h2 => K1.ft(In(t1, j), h2), h2 => in.here(j, t1))((%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : K1.No(Eg.Picked.has(s, _)); h : K1.No(t2)))), e => +i2 => By.bool(t2, b2 => In(Eg.Picked.others.if(b2, j, t1), k), others.in(rest, s, k, h, i2), in.there(j, t1, k, others.in(rest, s, k, h, i2))))(i)

# Nothing else is put in
# ----------------------

def add.inv.if(b: Bool, +j: List<&2, Word(8n)>, s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.if(b, j, s)), k)) -> K1.Yes(Bool.or(Sd.Name.is_eq(j, k), Te.has.names(s, k))):
  match b s:
    case True{} +s0:
      Bo.or.r(Sd.Name.is_eq(j, k), Te.has.names(s0, k), h)
    case False{} Eg.Picked{_, _}:
      h

def adds.inv.step(b: Bool, c: Bool, -x: Bool, -y: Bool, h: K1.Yes(Bool.or(b, x)), n: K1.Yes(x) -> K1.Yes(Bool.or(c, y))) -> K1.Yes(Bool.or(Bool.or(c, b), y)):
  match b c:
    case _ True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} False{}:
      n(h)

def adds.inv(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.adds(js, s)), k)) -> K1.Yes(Bool.or(Sd.Names.has(js, k), Te.has.names(s, k))):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      adds.inv.step(Sd.Names.has(rest, k), Sd.Name.is_eq(j, k), Sd.Names.has(Eg.Picked.names(Eg.Picked.add(j, s)), k), Te.has.names(s, k), adds.inv(rest, Eg.Picked.add(j, s), k, h), x => add.inv.if(Eg.Picked.has(s, j), j, s, k, x))

# a set of the names ks has no others
def of.inv(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.of(ks)), k)) -> In(ks, k):
  By.bool(Sd.Names.has(ks, k), b => @h2: K1.Yes(Bool.or(b, False{})) -> K1.Yes(b), h2 => {==}, h2 => h2)(adds.inv(ks, Eg.Picked.empty(), k, h))
