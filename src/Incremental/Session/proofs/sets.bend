# The engine: sets of names
# =========================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/Build/proofs/kit.bend as K
import ../impl.bend as Eg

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
      Empty.absurd({b == True{} : Bool}, {(%n : {\{False: Empty; \{True: Unit; \{}}} : Bool -> Type}(_); Unit{}) : Empty})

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

def has.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool},
  h: {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Keys(rest))) == Eg.Names.has(rest, k) : Bool}) ->
  {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest)))) == Bool.or(b, Eg.Names.has(rest, k)) : Bool}:
  match b:
    case True{}:
      %Np.name.eq(j, k, e) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, _, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest)))) == True{} : Bool}
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, j, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest))), Some{Unit{}}, Np.get.same(Unit, j, Some{Unit{}}, Keys(rest))) : {Maybe.is_some(&2, Unit, _) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Unit>, Nm.Trie.get(Unit, k, Nm.Trie.set(Unit, j, Some{Unit{}}, Keys(rest))), Nm.Trie.get(Unit, k, Keys(rest)), Np.get.other(Unit, k, j, Some{Unit{}}, Keys(rest), Np.name.sym(j, k, e))) : {Maybe.is_some(&2, Unit, _) == Eg.Names.has(rest, k) : Bool}
      h

def keys.has(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, Keys(ks))) == Eg.Names.has(ks, k) : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      has.if(Sd.Name.is_eq(j, k), j, rest, k, {==}, keys.has(rest, k))

# s has the names of its list
def picked.has(s: Eg.Picked, +k: List<&2, Word(8n)>, g: Good(s)) -> {Eg.Picked.has(s, k) == Eg.Names.has(Eg.Picked.names(s), k) : Bool}:
  match s:
    case Eg.Picked{+ks, +t}:
      %Equal.sym(Nm.Trie<Unit>, t, Keys(ks), K.p2.fst({t == Keys(ks) : Nm.Trie<Unit>}, Once(ks), g)) : {Maybe.is_some(&2, Unit, Nm.Trie.get(Unit, k, _)) == Eg.Names.has(ks, k) : Bool}
      keys.has(ks, k)

def picked.once(s: Eg.Picked, g: Good(s)) -> Once(Eg.Picked.names(s)):
  match s:
    case Eg.Picked{ks, t}:
      match g:
        case Tuple{fst, snd}:
          snd

def good.empty() -> Good(Eg.Picked.empty()):
  Tuple{{==}, Unit{}}

def add.good.if(b: Bool, +k: List<&2, Word(8n)>, s: Eg.Picked, +g: Good(s), e: {Eg.Picked.has(s, k) == b : Bool}) -> Good(Eg.Picked.if(b, k, s)):
  match b:
    case False{}:
      match s:
        case Eg.Picked{ks, t}:
          +ks = ks
          Tuple{{\{Tuple: g1 => g2 => (%g1 : {Nm.Trie.put(Unit, t, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) == Nm.Trie.put(Unit, _, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) : Nm.Trie<Unit>}; {==})} : Good(Eg.Picked{ks, t}) -> {Nm.Trie.put(Unit, t, U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) == Nm.Trie.put(Unit, Keys(ks), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), U32.xor(Nm.Name.hash.go(k, 2166136261), U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(U32.shr(Nm.Name.hash.go(k, 2166136261))))))))))))))))), k, Some{Unit{}}) : Nm.Trie<Unit>}}(g), Tuple{{\{Tuple: g1 => g2 => (%keys.has(ks, k) : {_ == False{} : Bool}; (%g1 : {Maybe.is_some(&2, Unit, Nm.Trie.find(Unit, _, Nm.Name.hash(k), Nm.Name.hash(k), k)) == False{} : Bool}; e))} : Good(Eg.Picked{ks, t}) -> {Eg.Names.has(ks, k) == False{} : Bool}}(g), picked.once(Eg.Picked{ks, t}, g)}}
    case True{}:
      g

def add.good(+k: List<&2, Word(8n)>, +s: Eg.Picked, +g: Good(s)) -> Good(Eg.Picked.add(k, s)):
  add.good.if(Eg.Picked.has(s, k), k, s, g, {==})

def adds.good(ks: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +g: Good(s)) -> Good(Eg.Picked.adds(ks, s)):
  match ks:
    case Nil{}:
      g
    case Con{head, tail}:
      +head = head
      adds.good(tail, Eg.Picked.if(Eg.Picked.has(s, head), head, s), add.good(head, s, g))

def of.good(+ks: List<&2, List<&2, Word(8n)>>) -> Good(Eg.Picked.of(ks)):
  adds.good(ks, Eg.Picked{[], Nm.Trie.empty{}}, good.empty())

# what add and adds put in, and what they keep
def add.here.if(b: Bool, +k: List<&2, Word(8n)>, s: Eg.Picked, +g: Good(s), e: {Eg.Picked.has(s, k) == b : Bool}) -> In(Eg.Picked.names(Eg.Picked.if(b, k, s)), k):
  match b:
    case False{}:
      match s:
        case Eg.Picked{ks, t}:
          in.here(k, ks)
    case True{}:
      %picked.has(s, k, g) :
        {_ == True{} : Bool}
      e

def add.here(+k: List<&2, Word(8n)>, +s: Eg.Picked, +g: Good(s)) -> In(Eg.Picked.names(Eg.Picked.add(k, s)), k):
  add.here.if(Eg.Picked.has(s, k), k, s, g, {==})

def add.keep.if(b: Bool, +j: List<&2, Word(8n)>, s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.if(b, j, s)), k):
  match b:
    case False{}:
      match s:
        case Eg.Picked{ks, t}:
          or.r(Sd.Name.is_eq(j, k), Eg.Names.has(ks, k), h)
    case True{}:
      h

def add.keep(+j: List<&2, Word(8n)>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.add(j, s)), k):
  add.keep.if(Eg.Picked.has(s, j), j, s, k, h)

def adds.keep(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(s), k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      h
    case Con{+j, +rest}:
      adds.keep(rest, Eg.Picked.add(j, s), k, add.keep(j, s, k, h))

def adds.here.if(b: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: Good(s), e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Bool.or(b, Eg.Names.has(rest, k)) == True{} : Bool},
  next: In(rest, k) -> In(Eg.Picked.names(Eg.Picked.adds(rest, Eg.Picked.add(j, s))), k)) -> In(Eg.Picked.names(Eg.Picked.adds(rest, Eg.Picked.add(j, s))), k):
  match b:
    case True{}:
      adds.keep(rest, Eg.Picked.add(j, s), k, (%Np.name.eq(j, k, e) : In(Eg.Picked.names(Eg.Picked.add(j, s)), _); add.here(j, s, g) : In(Eg.Picked.names(Eg.Picked.add(j, s)), k)))
    case False{}:
      next(h)

def adds.here(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +g: Good(s), h: In(js, k)) -> In(Eg.Picked.names(Eg.Picked.adds(js, s)), k):
  match js:
    case Nil{}:
      K.ff(In(Eg.Picked.names(s), k), h)
    case Con{+j, +rest}:
      adds.here.if(Sd.Name.is_eq(j, k), j, rest, s, k, g, {==}, h, i => adds.here(rest, Eg.Picked.add(j, s), k, add.good(j, s, g), i))

def of.here(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(ks, k)) -> In(Eg.Picked.names(Eg.Picked.of(ks)), k):
  adds.here(ks, Eg.Picked{[], Nm.Trie.empty{}}, k, good.empty(), h)

# Others
# ------

# a name of s is not among the others
def others.out.cons(b: Bool, +j: List<&2, Word(8n)>, +js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, e: {Sd.Name.is_eq(j, k) == b : Bool}, h: {Eg.Picked.has(s, k) == True{} : Bool}, n: {Eg.Picked.has(s, j) == False{} : Bool}) ->
  {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Eg.Picked.has(s, k), False{}, Equal.sym(Bool, Eg.Picked.has(s, k), True{}, h), (%Np.name.eq(j, k, e) : {Eg.Picked.has(s, _) == False{} : Bool}; n : {Eg.Picked.has(s, k) == False{} : Bool})))
    case False{}:
      {==}

def others.out.if(b: Bool, +j: List<&2, Word(8n)>, +js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, e: {Eg.Picked.has(s, j) == b : Bool}, h: {Eg.Picked.has(s, k) == True{} : Bool}, i: Out(js, k)) -> Out(Eg.Picked.others.if(b, j, js), k):
  match b:
    case True{}:
      i
    case False{}:
      %Equal.sym(Bool, Sd.Name.is_eq(j, k), False{}, others.out.cons(Sd.Name.is_eq(j, k), j, js, s, k, {==}, h, e)) : {Bool.or(_, Eg.Names.has(js, k)) == False{} : Bool}
      i

def others.out(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: {Eg.Picked.has(s, k) == True{} : Bool}) -> Out(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      {==}
    case Con{+j, +rest}:
      others.out.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s), s, k, {==}, h, others.out(rest, s, k, h))

# a name that s does not have is
def others.in.if(b: Bool, +j: List<&2, Word(8n)>, +js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, i: In(js, k)) -> In(Eg.Picked.others.if(b, j, js), k):
  match b:
    case True{}:
      i
    case False{}:
      in.there(j, js, k, i)

def others.here.if(b: Bool, +j: List<&2, Word(8n)>, +js: List<&2, List<&2, Word(8n)>>, h: {b == False{} : Bool}) -> In(Eg.Picked.others.if(b, j, js), j):
  match b:
    case True{}:
      K.ft(In(js, j), h)
    case False{}:
      in.here(j, js)

def others.in.go(c: Bool, +j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +e: {Sd.Name.is_eq(j, k) == c : Bool}, h: {Eg.Picked.has(s, k) == False{} : Bool}, i: {Bool.or(c, Eg.Names.has(rest, k)) == True{} : Bool},
  next: In(rest, k) -> In(Eg.Picked.others(rest, s), k)) -> In(Eg.Picked.others.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s)), k):
  match c:
    case True{}:
      %Np.name.eq(j, k, e) : In(Eg.Picked.others.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s)), _)
      others.here.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s), (%Equal.sym(List<&2, Word(8n)>, j, k, Np.name.eq(j, k, e)) : {Eg.Picked.has(s, _) == False{} : Bool}; h : {Eg.Picked.has(s, j) == False{} : Bool}))
    case False{}:
      others.in.if(Eg.Picked.has(s, j), j, Eg.Picked.others(rest, s), k, next(i))

def others.in(js: List<&2, List<&2, Word(8n)>>, +s: Eg.Picked, +k: List<&2, Word(8n)>, +h: {Eg.Picked.has(s, k) == False{} : Bool}, i: In(js, k)) -> In(Eg.Picked.others(js, s), k):
  match js:
    case Nil{}:
      K.ff(In(Nil{}, k), i)
    case Con{+j, +rest}:
      others.in.go(Sd.Name.is_eq(j, k), j, rest, s, k, {==}, h, i, x => others.in(rest, s, k, h, x))

# Nothing else is put in
# ----------------------

def add.inv.if(b: Bool, +j: List<&2, Word(8n)>, s: Eg.Picked, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.if(b, j, s)), k)) -> {Bool.or(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Picked.names(s), k)) == True{} : Bool}:
  match b s:
    case True{} +s0:
      or.r(Sd.Name.is_eq(j, k), Eg.Names.has(Eg.Picked.names(s0), k), h)
    case False{} Eg.Picked{ks, t}:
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

def or.false(b: Bool, h: {Bool.or(b, False{}) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# a set of the names ks has no others
def of.inv(+ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, h: In(Eg.Picked.names(Eg.Picked.of(ks)), k)) -> In(ks, k):
  or.false(Eg.Names.has(ks, k), adds.inv(ks, Eg.Picked.empty(), k, h))
