import Base
import ../tree.bend as Tr

# Facts about the map from numbers
# ================================

def set.go(-V: Data, d: Nat, k: Word(d), +x: V, t: Tr.Tree<V>) -> {Tr.Tree.get.go(V, d, k, Tr.Tree.set.go(V, d, k, x, t)) == Some{x} : Maybe<&2, V>}:
  match d:
    case 0n:
      {==}
    case 1n+dp:
      match k:
        case WCon{head, tail}:
          match head:
            case False{}:
              match t:
                case Tr.Tree.none{}:
                  set.go(V, dp, tail, x, Tr.Tree.none{})
                case Tr.Tree.leaf{x1}:
                  set.go(V, dp, tail, x, Tr.Tree.none{})
                case Tr.Tree.node{lo, hi}:
                  set.go(V, dp, tail, x, lo)
            case True{}:
              match t:
                case Tr.Tree.none{}:
                  set.go(V, dp, tail, x, Tr.Tree.none{})
                case Tr.Tree.leaf{x1}:
                  set.go(V, dp, tail, x, Tr.Tree.none{})
                case Tr.Tree.node{lo, hi}:
                  set.go(V, dp, tail, x, hi)

# what is at k after x went there
def set(-V: Data, k: U32, +x: V, +t: Tr.Tree<V>) -> {Tr.Tree.get(V, Tr.Tree.set(V, t, k, x), k) == Some{x} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      set.go(V, 32n, w, x, t)

def none.go(-V: Data, d: Nat, k: Word(d)) -> {Tr.Tree.get.go(V, d, k, Tr.Tree.none{}) == None{} : Maybe<&2, V>}:
  match d:
    case 0n:
      {==}
    case 1n+dp:
      match k:
        case WCon{head, tail}:
          match head:
            case False{}:
              {==}
            case True{}:
              {==}

def none(-V: Data, k: U32) -> {Tr.Tree.get(V, Tr.Tree.none{}, k) == None{} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      none.go(V, 32n, w)

def Is(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def clash(-G: Type, h: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%h : Is(_); Unit{}))

# the first bit is the last one that an order looks at
def cmp.same(b: Bool, c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(b, b, c)) == Cmp.is_eq(c) : Bool}:
  match b c:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}

def cmp.rest(b: Bool, +c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(b, b, c)) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  %cmp.same(b, c) : {_ == False{} : Bool}
  h

# what is at j after x went to another place k
def other.go(-V: Data, d: Nat, j: Word(d), k: Word(d), +x: V, t: Tr.Tree<V>, h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Tr.Tree.get.go(V, d, j, Tr.Tree.set.go(V, d, k, x, t)) == Tr.Tree.get.go(V, d, j, t) : Maybe<&2, V>}:
  match d j k t:
    case 0n WNil{} WNil{} t:
      clash({Some{x} == Tr.Tree.get.go(V, 0n, WNil{}, t) : Maybe<&2, V>}, h)
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.node{lo, hi}:
      other.go(V, p, r, s, x, hi, cmp.rest(True{}, Word.cmp(p, r, s), h))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.node{lo, hi}:
      other.go(V, p, r, s, x, lo, cmp.rest(False{}, Word.cmp(p, r, s), h))
    case 1n++p WCon{True{}, +r} WCon{False{}, +s} Tr.Tree.node{lo, hi}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{True{}, +s} Tr.Tree.node{lo, hi}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.none{}:
      Equal.trans(Maybe<&2, V>, Tr.Tree.get.go(V, p, r, Tr.Tree.set.go(V, p, s, x, Tr.Tree.none{})), Tr.Tree.get.go(V, p, r, Tr.Tree.none{}), None{},
        other.go(V, p, r, s, x, Tr.Tree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)), none.go(V, p, r))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.none{}:
      Equal.trans(Maybe<&2, V>, Tr.Tree.get.go(V, p, r, Tr.Tree.set.go(V, p, s, x, Tr.Tree.none{})), Tr.Tree.get.go(V, p, r, Tr.Tree.none{}), None{},
        other.go(V, p, r, s, x, Tr.Tree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)), none.go(V, p, r))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Tr.Tree.leaf{_}:
      Equal.trans(Maybe<&2, V>, Tr.Tree.get.go(V, p, r, Tr.Tree.set.go(V, p, s, x, Tr.Tree.none{})), Tr.Tree.get.go(V, p, r, Tr.Tree.none{}), None{},
        other.go(V, p, r, s, x, Tr.Tree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)), none.go(V, p, r))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Tr.Tree.leaf{_}:
      Equal.trans(Maybe<&2, V>, Tr.Tree.get.go(V, p, r, Tr.Tree.set.go(V, p, s, x, Tr.Tree.none{})), Tr.Tree.get.go(V, p, r, Tr.Tree.none{}), None{},
        other.go(V, p, r, s, x, Tr.Tree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)), none.go(V, p, r))
    case 1n++p WCon{True{}, +r} WCon{False{}, +s} Tr.Tree.none{}:
      none.go(V, p, r)
    case 1n++p WCon{False{}, +r} WCon{True{}, +s} Tr.Tree.none{}:
      none.go(V, p, r)
    case 1n++p WCon{True{}, +r} WCon{False{}, +s} Tr.Tree.leaf{_}:
      none.go(V, p, r)
    case 1n++p WCon{False{}, +r} WCon{True{}, +s} Tr.Tree.leaf{_}:
      none.go(V, p, r)

def other(-V: Data, j: U32, k: U32, +x: V, t: Tr.Tree<V>, h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Tr.Tree.get(V, Tr.Tree.set(V, t, k, x), j) == Tr.Tree.get(V, t, j) : Maybe<&2, V>}:
  match j k:
    case U32{a} U32{b}:
      other.go(V, 32n, a, b, x, t, h)
