# The engine: sets of names
# =========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg
import ../../../Shared/proofs/split.bend as By

# Bools
# -----

def or.l(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) :
    {Bool.or(_, b) == True{} : Bool}
  {==}

def or.r(a: Bool, b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

# a is no, so b is what is left
def or.rest(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}, n: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      Empty.absurd({b == a : Bool}, {(%n : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

def or.no.l(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or.no.r(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      Empty.absurd({b == False{} : Bool}, {(%h : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

# Lists of names
# --------------

# k is one of the names ks
def In(-ks: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>) -> Data:
  {Eg.Names.has(ks, k) == True{} : Bool}

# k is none of them
def Out(-ks: List<&2, List<&2, Word(8n)>>, -k: List<&2, Word(8n)>) -> Data:
  {Eg.Names.has(ks, k) == False{} : Bool}

def in.here(+k: List<&2, Word(8n)>, -ks: List<&2, List<&2, Word(8n)>>) -> In(Con{k, ks}, k):
  %Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Np.name.refl(k)) :
    {Bool.or(_, Eg.Names.has(ks, k)) == True{} : Bool}
  {==}

def in.there(+j: List<&2, Word(8n)>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(ks, k)) -> In(Con{j, ks}, k):
  or.r(Sd.Name.is_eq(j, k), Eg.Names.has(ks, k), h)

# js are names of ks
def Sub(js: List<&2, List<&2, Word(8n)>>, -ks: List<&2, List<&2, Word(8n)>>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      K.P2(In(ks, j), Sub(rest, ks))

def sub.con(js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: Sub(js, ks)) -> Sub(js, Con{k, ks}):
  match js:
    case Nil{}:
      Unit{}
    case Con{head, tail}:
      match h:
        case Tuple{fst, snd}:
          +head = head
          Tuple{or.r(Sd.Name.is_eq(k, head), Eg.Names.has(ks, head), fst), sub.con(tail, ks, k, snd)}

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
      K.P2(Out(rest, k), Once(rest))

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
      K.P2({t == Keys(ks) : Nm.Trie<Unit>}, Once(ks))

def keys.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Keys(ks))) == Eg.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest)))) == Bool.or(b, Eg.Names.has(rest, k)) : Bool}, e => (%Np.name.eq(j, k, e) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest)))) == True{} : Bool}; %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest))), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, Keys(rest))) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}; {==}), e => (%Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest))), Nm.Trie.get(Unit, k, Keys(rest)), Np.get.other(Unit, k, j, Some{Unit{}}, Keys(rest), Np.name.sym(j, k, e))) : {Maybe.is_some(&2, Unit, _) == Eg.Names.has(rest, k) : Bool}; keys.has(rest, k)))

# s has the names of its list
def picked.has(s: Eg.Picked, +k: List<&2, Word(8n)>, g: Good(s)) -> {Eg.Picked.has(s, k) == Eg.Names.has(Eg.Picked.names(s), k) : Bool}:
  match s:
    case Eg.Picked{+ks, +t}:
      %Equal.sym(Nm.Trie<Unit>, t, Keys(ks), K.p2.fst({t == Keys(ks) : Nm.Trie<Unit>}, Once(ks), g)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _)) == Eg.Names.has(ks, k) : Bool}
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
  {\{False: \{Eg.Picked: ks => t => +g3 => e2 => (+ks = ks; Tuple{{\{Tuple: g1 => g2 => (%g1 : {Nm.Trie.put(Unit, t, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) == Nm.Trie.put(Unit, _, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) : Nm.Trie<Unit>}; {==})} : Good(Eg.Picked{ks, t}) -> {Nm.Trie.put(Unit, t, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) == Nm.Trie.put(Unit, Keys(ks), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) : Nm.Trie<Unit>}}(g3), Tuple{{\{Tuple: g1 => g2 => (%keys.has(ks, k) : {_ == False{} : Bool}; (%g1 : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _)) == False{} : Bool}; e2))} : Good(Eg.Picked{ks, t}) -> {Eg.Names.has(ks, k) == False{} : Bool}}(g3), picked.once(Eg.Picked{ks, t}, g3)}}); \{}}; \{True: s2 => +g3 => e2 => g3; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @+g3: Good(s2) -> @e2: {Eg.Picked.has(s2, k) == b2 : Bool} -> Good(Eg.Picked.if(b2, k, s2))}(Eg.Picked.has(s, k), s, g, {==})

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
  {\{False: \{Eg.Picked: ks => _ => +g2 => e2 => in.here(k, ks); \{}}; \{True: s2 => +g2 => e2 => (%picked.has(s2, k, g2) : {_ == True{} : Bool}; e2); \{}}} : @b2: Bool -> @s2: Eg.Picked -> @+g2: Good(s2) -> @e2: {Eg.Picked.has(s2, k) == b2 : Bool} -> In(Eg.Picked.names(Eg.Picked.if(b2, k, s2)), k)}(Eg.Picked.has(s, k), s, g, {==})

def add.keep(+j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  {\{False: \{Eg.Picked: ks => _ => h2 => or.r(Sd.Name.is_eq(j, k), Eg.Names.has(ks, k), h2); \{}}; \{True: s2 => h2 => h2; \{}}} : @b2: Bool -> @s2: Eg.Picked -> @h2: In(Eg.Picked.names(s2), k) -> In(Eg.Picked.names(Eg.Picked.if(b2, j, s2)), k)}(Eg.Picked.has(s, j), s, h)

def adds.keep(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      adds.keep(rest, Eg.Picked.add(j, s), k, add.keep(j, s, k, h))

def adds.here(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: Good(s), h: In(js, k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      K.ff(In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), b => @h2: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool} -> In(Eg.Picked.names(Eg.Picked.adds(rest, Eg.Picked.add(j, s))), k), e => h2 => adds.keep(rest, Eg.Picked.add(j, s), k, (%Np.name.eq(j, k, e) : In(Eg.Picked.names(Eg.Picked.add(j, s)), _); add.here(j, s, g) : In(Eg.Picked.names(Eg.Picked.add(j, s)), k))), e => h2 => adds.here(rest, Eg.Picked.add(j, s), k, add.good(j, s, g), h2))(h)

def of.here(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(ks, k)) -> In(Eg.Picked.names(Eg.Picked.of(ks)), k):
  adds.here(ks, Eg.Picked{[], Nm.Trie.empty{}}, k, good.empty(), h)

def others.out(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: {Eg.Picked.has(s, k) == True{} : Bool}) -> Out(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      By.bool.of(Eg.Picked.has(s, j), b => Out(Eg.Picked.others.if(b, j, Eg.Picked.others(rest, s)), k), e => others.out(rest, s, k, h), e => (%Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, By.bool.of(Sd.Name.is_eq(j, k), b2 => {b2 == False{} : Bool}, e2 => K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Eg.Picked.has(s, k), False{}, Equal.sym(Bool, Eg.Picked.has(s, k), True{}, h), (%Np.name.eq(j, k, e2) : {Eg.Picked.has(s, _) == False{} : Bool}; e : {Eg.Picked.has(s, k) == False{} : Bool}))), e2 => {==})) : {Bool.or(_, Eg.Names.has(Eg.Picked.others(rest, s), k)) == False{} : Bool}; others.out(rest, s, k, h)))

def others.in(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: {Eg.Picked.has(s, k) == False{} : Bool}, i: In(js, k)) -> In(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      K.ff(In(js, k), i)
    case Con{+j, +rest}:
      By.bool.of(Sd.Name.is_eq(j, k), c => @i2: {Bool.or(c, Eg.Names.has(rest, k)) == True{} : Bool} -> In(Eg.Picked.others.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s)), k), +e => i2 => (%Np.name.eq(j, k, e) : In(Eg.Picked.others.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s)), _); By.bool(Eg.Picked.has(s, j), +b => @h2: {b == False{} : Bool} -> In(Eg.Picked.others.if(b, j, Eg.Picked.others(rest, s)), j), h2 => K.ft(In(Eg.Picked.others(rest, s), j), h2), h2 => in.here(j, Eg.Picked.others(rest, s)))((%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Eg.Picked.has(s, _) == False{} : Bool}; h : {Eg.Picked.has(s, j) == False{} : Bool}))), +e => +i2 => By.bool(Eg.Picked.has(s, j), b2 => In(Eg.Picked.others.if(b2, j, Eg.Picked.others(rest, s)), k), others.in(rest, s, k, h, i2), in.there(j, Eg.Picked.others(rest, s), k, others.in(rest, s, k, h, i2))))(i)

# Nothing else is put in
# ----------------------

def add.inv.if(b: Bool, +j: List<&2, Word(8n)>, s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.if(b, j, s)), k)) -> {Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Picked.names(s), k)) == True{} : Bool}:
  match b s:
    case True{} +s0:
      or.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Picked.names(s0), k), h)
    case False{} Eg.Picked{_, _}:
      h

def adds.inv.step(b: Bool, c: Bool, -x: Bool, -y: Bool, h: {Bool.or(b, x) == True{} : Bool}, n: {x == True{} : Bool} -> {Bool.or(c, y) == True{} : Bool}) -> {Bool.or(Bool.or(c, b), y) == True{} : Bool}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      n(h)

def adds.inv(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.adds(js, s)), k)) -> {Bool.or(Eg.Names.has(js, k), Eg.Names.has(Eg.Picked.names(s), k)) == True{} : Bool}:
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      adds.inv.step(Eg.Names.has(rest, k), Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Picked.names(Eg.Picked.add(j, s)), k), Eg.Names.has(Eg.Picked.names(s), k), adds.inv(rest, Eg.Picked.add(j, s), k, h), x => add.inv.if(Eg.Picked.has(s, j), j, s, k, x))

# a set of the names ks has no others
def of.inv(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.of(ks)), k)) -> In(ks, k):
  By.bool(Eg.Names.has(ks, k), b => @h2: {Bool.or(b, False{}) == True{} : Bool} -> {b == True{} : Bool}, h2 => {==}, h2 => h2)(adds.inv(ks, Eg.Picked.empty(), k, h))
