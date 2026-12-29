import Base
import ../shared.bend as Sd
import ../bittree.bend as Bt
import ./kit.bend as K

# Facts about BitTree and MonTree
# ===============================
#
# Complete equational theory for fixed-depth sparse binary bit-trees:
# get/set/del/other/same, zero-default get_or/get_low_or/set_low, parallel
# merge, canonical extensionality, and MonTree measure invariants.

# Key inequality helper
# ---------------------

def cmp.rest(b: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(b, b, c)) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match b c:
    case _ LT{}:
      {==}
    case _ GT{}:
      {==}
    case False{} EQ{}:
      h
    case True{} EQ{}:
      h

def node.eq.l(-V: Data, -a: Bt.BitTree<V>, -b: Bt.BitTree<V>, -c: Bt.BitTree<V>, h: {a == b : Bt.BitTree<V>}) ->
  {Bt.BitTree.node{a, c} == Bt.BitTree.node{b, c} : Bt.BitTree<V>}:
  Equal.cong(Bt.BitTree<V>, Bt.BitTree<V>, x => Bt.BitTree.node{x, c}, a, b, h)

def node.eq.r(-V: Data, -a: Bt.BitTree<V>, -b: Bt.BitTree<V>, -c: Bt.BitTree<V>, h: {a == b : Bt.BitTree<V>}) ->
  {Bt.BitTree.node{c, a} == Bt.BitTree.node{c, b} : Bt.BitTree<V>}:
  Equal.cong(Bt.BitTree<V>, Bt.BitTree<V>, x => Bt.BitTree.node{c, x}, a, b, h)

# BitTree get / set / del
# -----------------------

def get.none(-V: Data, d: Nat, k: Word(d)) -> {Bt.BitTree.get(V, d, k, Bt.BitTree.none{}) == None{} : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def get32.none(-V: Data, k: U32) -> {Bt.BitTree.get32(V, Bt.BitTree.none{}, k) == None{} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      get.none(V, 32n, w)

def get.set(-V: Data, d: Nat, k: Word(d), +x: V, t: Bt.BitTree<V>) ->
  {Bt.BitTree.get(V, d, k, Bt.BitTree.set(V, d, k, x, t)) == Some{x} : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, r}:
      match t:
        case Bt.BitTree.node{lo, _}:
          get.set(V, p, r, x, lo)
        case Bt.BitTree.none{}:
          get.set(V, p, r, x, Bt.BitTree.none{})
        case Bt.BitTree.leaf{_}:
          get.set(V, p, r, x, Bt.BitTree.none{})
    case 1n+p WCon{True{}, r}:
      match t:
        case Bt.BitTree.node{_, hi}:
          get.set(V, p, r, x, hi)
        case Bt.BitTree.none{}:
          get.set(V, p, r, x, Bt.BitTree.none{})
        case Bt.BitTree.leaf{_}:
          get.set(V, p, r, x, Bt.BitTree.none{})

def get32.set(-V: Data, k: U32, +x: V, +t: Bt.BitTree<V>) ->
  {Bt.BitTree.get32(V, Bt.BitTree.set32(V, t, k, x), k) == Some{x} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      get.set(V, 32n, w, x, t)

def get.other(-V: Data, d: Nat, j: Word(d), k: Word(d), +x: V, t: Bt.BitTree<V>,
  h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Bt.BitTree.get(V, d, j, Bt.BitTree.set(V, d, k, x, t)) == Bt.BitTree.get(V, d, j, t) : Maybe<&2, V>}:
  match d j k t:
    case 0n WNil{} WNil{} t0:
      K.ft({Some{x} == Bt.BitTree.get(V, 0n, WNil{}, t0) : Maybe<&2, V>}, h)
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.BitTree.node{lo, _}:
      get.other(V, p, r, s, x, lo, cmp.rest(False{}, Word.cmp(p, r, s), h))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.BitTree.node{_, hi}:
      get.other(V, p, r, s, x, hi, cmp.rest(True{}, Word.cmp(p, r, s), h))
    case 1n+_ WCon{False{}, _} WCon{True{}, _} Bt.BitTree.node{_, _}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _} Bt.BitTree.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.BitTree.none{}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, p, r, Bt.BitTree.set(V, p, s, x, Bt.BitTree.none{})),
        Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{},
        get.other(V, p, r, s, x, Bt.BitTree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)),
        get.none(V, p, r))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.BitTree.none{}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, p, r, Bt.BitTree.set(V, p, s, x, Bt.BitTree.none{})),
        Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{},
        get.other(V, p, r, s, x, Bt.BitTree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)),
        get.none(V, p, r))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.BitTree.leaf{_}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, p, r, Bt.BitTree.set(V, p, s, x, Bt.BitTree.none{})),
        Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{},
        get.other(V, p, r, s, x, Bt.BitTree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)),
        get.none(V, p, r))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.BitTree.leaf{_}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, p, r, Bt.BitTree.set(V, p, s, x, Bt.BitTree.none{})),
        Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{},
        get.other(V, p, r, s, x, Bt.BitTree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)),
        get.none(V, p, r))
    case 1n++p WCon{False{}, +r} WCon{True{}, _} Bt.BitTree.none{}:
      get.none(V, p, r)
    case 1n++p WCon{True{}, +r} WCon{False{}, _} Bt.BitTree.none{}:
      get.none(V, p, r)
    case 1n++p WCon{False{}, +r} WCon{True{}, _} Bt.BitTree.leaf{_}:
      get.none(V, p, r)
    case 1n++p WCon{True{}, +r} WCon{False{}, _} Bt.BitTree.leaf{_}:
      get.none(V, p, r)

def get32.other(-V: Data, j: U32, k: U32, +x: V, t: Bt.BitTree<V>,
  h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Bt.BitTree.get32(V, Bt.BitTree.set32(V, t, k, x), j) == Bt.BitTree.get32(V, t, j) : Maybe<&2, V>}:
  match j k:
    case U32{a} U32{b}:
      get.other(V, 32n, a, b, x, t, h)

# writing at k the value already at k changes nothing
def set.same(-V: Data, d: Nat, k: Word(d), +x: V, t: Bt.BitTree<V>,
  h: {Bt.BitTree.get(V, d, k, t) == Some{x} : Maybe<&2, V>}) ->
  {Bt.BitTree.set(V, d, k, x, t) == t : Bt.BitTree<V>}:
  match d k t:
    case 0n WNil{} Bt.BitTree.leaf{+y}:
      Equal.cong(V, Bt.BitTree<V>, z => Bt.BitTree.leaf{z}, x, y, Equal.sym(V, y, x, K.some.inj(V, y, x, h)))
    case 0n WNil{} Bt.BitTree.none{}:
      K.none.some(V, {Bt.BitTree.leaf{x} == Bt.BitTree.none{} : Bt.BitTree<V>}, x, h)
    case 0n WNil{} Bt.BitTree.node{+a, +b}:
      K.none.some(V, {Bt.BitTree.leaf{x} == Bt.BitTree.node{a, b} : Bt.BitTree<V>}, x, h)
    case 1n++p WCon{False{}, +r} Bt.BitTree.node{+a, +b}:
      node.eq.l(V, Bt.BitTree.set(V, p, r, x, a), a, b, set.same(V, p, r, x, a, h))
    case 1n++p WCon{True{}, +r} Bt.BitTree.node{+a, +b}:
      node.eq.r(V, Bt.BitTree.set(V, p, r, x, b), b, a, set.same(V, p, r, x, b, h))
    case 1n++p WCon{False{}, +r} Bt.BitTree.none{}:
      K.none.some(V, {Bt.BitTree.node{Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{}), Bt.BitTree.none{}} == Bt.BitTree.none{} : Bt.BitTree<V>}, x, h)
    case 1n++p WCon{True{}, +r} Bt.BitTree.none{}:
      K.none.some(V, {Bt.BitTree.node{Bt.BitTree.none{}, Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{})} == Bt.BitTree.none{} : Bt.BitTree<V>}, x, h)
    case 1n++p WCon{False{}, +r} Bt.BitTree.leaf{+y}:
      K.none.some(V, {Bt.BitTree.node{Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{}), Bt.BitTree.none{}} == Bt.BitTree.leaf{y} : Bt.BitTree<V>}, x, h)
    case 1n++p WCon{True{}, +r} Bt.BitTree.leaf{+y}:
      K.none.some(V, {Bt.BitTree.node{Bt.BitTree.none{}, Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{})} == Bt.BitTree.leaf{y} : Bt.BitTree<V>}, x, h)

def set32.same(-V: Data, k: U32, +x: V, t: Bt.BitTree<V>,
  h: {Bt.BitTree.get32(V, t, k) == Some{x} : Maybe<&2, V>}) ->
  {Bt.BitTree.set32(V, t, k, x) == t : Bt.BitTree<V>}:
  match k:
    case U32{w}:
      set.same(V, 32n, w, x, t, h)

def get.pair(-V: Data, +p: Nat, bit: Bool, +r: Word(p), lo: Bt.BitTree<V>, hi: Bt.BitTree<V>) ->
  {Bt.BitTree.get(V, 1n+p, WCon{bit, r}, Bt.BitTree.pair(V, lo, hi)) == Bt.BitTree.get(V, 1n+p, WCon{bit, r}, Bt.BitTree.node{lo, hi}) : Maybe<&2, V>}:
  match bit lo hi:
    case False{} Bt.BitTree.none{} Bt.BitTree.none{}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case True{} Bt.BitTree.none{} Bt.BitTree.none{}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case _ Bt.BitTree.none{} Bt.BitTree.leaf{_}:
      {==}
    case _ Bt.BitTree.none{} Bt.BitTree.node{_, _}:
      {==}
    case _ Bt.BitTree.leaf{_} _:
      {==}
    case _ Bt.BitTree.node{_, _} _:
      {==}

def get.del(-V: Data, d: Nat, k: Word(d), t: Bt.BitTree<V>) ->
  {Bt.BitTree.get(V, d, k, Bt.BitTree.del(V, d, k, t)) == None{} : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +r}:
      match t:
        case Bt.BitTree.node{+lo, +hi}:
          Equal.trans(Maybe<&2, V>,
            Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, Bt.BitTree.pair(V, Bt.BitTree.del(V, p, r, lo), hi)),
            Bt.BitTree.get(V, p, r, Bt.BitTree.del(V, p, r, lo)), None{},
            get.pair(V, p, False{}, r, Bt.BitTree.del(V, p, r, lo), hi),
            get.del(V, p, r, lo))
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}
    case 1n++p WCon{True{}, +r}:
      match t:
        case Bt.BitTree.node{+lo, +hi}:
          Equal.trans(Maybe<&2, V>,
            Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, Bt.BitTree.pair(V, lo, Bt.BitTree.del(V, p, r, hi))),
            Bt.BitTree.get(V, p, r, Bt.BitTree.del(V, p, r, hi)), None{},
            get.pair(V, p, True{}, r, lo, Bt.BitTree.del(V, p, r, hi)),
            get.del(V, p, r, hi))
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}

def get.del.other(-V: Data, d: Nat, j: Word(d), k: Word(d), t: Bt.BitTree<V>,
  h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Bt.BitTree.get(V, d, j, Bt.BitTree.del(V, d, k, t)) == Bt.BitTree.get(V, d, j, t) : Maybe<&2, V>}:
  match d j k t:
    case 0n WNil{} WNil{} t0:
      K.ft({None{} == Bt.BitTree.get(V, 0n, WNil{}, t0) : Maybe<&2, V>}, h)
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.BitTree.node{+lo, +hi}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, Bt.BitTree.pair(V, Bt.BitTree.del(V, p, s, lo), hi)),
        Bt.BitTree.get(V, p, r, Bt.BitTree.del(V, p, s, lo)),
        Bt.BitTree.get(V, p, r, lo),
        get.pair(V, p, False{}, r, Bt.BitTree.del(V, p, s, lo), hi),
        get.del.other(V, p, r, s, lo, cmp.rest(False{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.BitTree.node{+lo, +hi}:
      Equal.trans(Maybe<&2, V>,
        Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, Bt.BitTree.pair(V, lo, Bt.BitTree.del(V, p, s, hi))),
        Bt.BitTree.get(V, p, r, Bt.BitTree.del(V, p, s, hi)),
        Bt.BitTree.get(V, p, r, hi),
        get.pair(V, p, True{}, r, lo, Bt.BitTree.del(V, p, s, hi)),
        get.del.other(V, p, r, s, hi, cmp.rest(True{}, Word.cmp(p, r, s), h)))
    case 1n++p WCon{False{}, +r} WCon{True{}, +s} Bt.BitTree.node{+lo, +hi}:
      get.pair(V, p, False{}, r, lo, Bt.BitTree.del(V, p, s, hi))
    case 1n++p WCon{True{}, +r} WCon{False{}, +s} Bt.BitTree.node{+lo, +hi}:
      get.pair(V, p, True{}, r, Bt.BitTree.del(V, p, s, lo), hi)
    case 1n+_ WCon{False{}, _} WCon{False{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{True{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{True{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _} Bt.BitTree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{False{}, _} Bt.BitTree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{True{}, _} Bt.BitTree.leaf{_}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{True{}, _} Bt.BitTree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _} Bt.BitTree.leaf{_}:
      {==}

# Zero-default and low-bit views
# ------------------------------

def get_or.eq(~V: Data, ~z: V, d: Nat, k: Word(d), t: Bt.BitTree<V>) ->
  {Bt.BitTree.get_or(~V, ~z, d, k, t) == K.Maybe.or_else(V, Bt.BitTree.get(V, d, k, t), z) : V}:
  match d k:
    case 0n WNil{}:
      match t:
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}
        case Bt.BitTree.node{_, _}:
          {==}
    case 1n+p WCon{False{}, r}:
      match t:
        case Bt.BitTree.node{lo, _}:
          get_or.eq(~V, ~z, p, r, lo)
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}
    case 1n+p WCon{True{}, r}:
      match t:
        case Bt.BitTree.node{_, hi}:
          get_or.eq(~V, ~z, p, r, hi)
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}

def get_or.none(~V: Data, ~z: V, d: Nat, k: Word(d)) ->
  {Bt.BitTree.get_or(~V, ~z, d, k, Bt.BitTree.none{}) == z : V}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def get_or.set(~V: Data, ~z: V, +d: Nat, +k: Word(d), +x: V, +t: Bt.BitTree<V>) ->
  {Bt.BitTree.get_or(~V, ~z, d, k, Bt.BitTree.set(V, d, k, x, t)) == x : V}:
  Equal.trans(V,
    Bt.BitTree.get_or(~V, ~z, d, k, Bt.BitTree.set(V, d, k, x, t)),
    K.Maybe.or_else(V, Bt.BitTree.get(V, d, k, Bt.BitTree.set(V, d, k, x, t)), z), x,
    get_or.eq(~V, ~z, d, k, Bt.BitTree.set(V, d, k, x, t)),
    Equal.cong(Maybe<&2, V>, V, m => K.Maybe.or_else(V, m, z),
      Bt.BitTree.get(V, d, k, Bt.BitTree.set(V, d, k, x, t)), Some{x},
      get.set(V, d, k, x, t)))

def get_or.other(~V: Data, ~z: V, +d: Nat, +j: Word(d), +k: Word(d), +x: V, +t: Bt.BitTree<V>,
  h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Bt.BitTree.get_or(~V, ~z, d, j, Bt.BitTree.set(V, d, k, x, t)) == Bt.BitTree.get_or(~V, ~z, d, j, t) : V}:
  Equal.trans(V,
    Bt.BitTree.get_or(~V, ~z, d, j, Bt.BitTree.set(V, d, k, x, t)),
    K.Maybe.or_else(V, Bt.BitTree.get(V, d, j, Bt.BitTree.set(V, d, k, x, t)), z),
    Bt.BitTree.get_or(~V, ~z, d, j, t),
    get_or.eq(~V, ~z, d, j, Bt.BitTree.set(V, d, k, x, t)),
    Equal.trans(V,
      K.Maybe.or_else(V, Bt.BitTree.get(V, d, j, Bt.BitTree.set(V, d, k, x, t)), z),
      K.Maybe.or_else(V, Bt.BitTree.get(V, d, j, t), z),
      Bt.BitTree.get_or(~V, ~z, d, j, t),
      Equal.cong(Maybe<&2, V>, V, m => K.Maybe.or_else(V, m, z),
        Bt.BitTree.get(V, d, j, Bt.BitTree.set(V, d, k, x, t)), Bt.BitTree.get(V, d, j, t),
        get.other(V, d, j, k, x, t, h)),
      Equal.sym(V, Bt.BitTree.get_or(~V, ~z, d, j, t), K.Maybe.or_else(V, Bt.BitTree.get(V, d, j, t), z),
        get_or.eq(~V, ~z, d, j, t))))

def get_low_or.eq(~V: Data, ~z: V, d: Nat, +k: Nat, w: Word(Nat.add(d, k)), t: Bt.BitTree<V>) ->
  {Bt.BitTree.get_low_or(~V, ~z, d, k, w, t) == Bt.BitTree.get_or(~V, ~z, d, Sd.Word.low(d, k, w), t) : V}:
  match d:
    case 0n:
      match t:
        case Bt.BitTree.none{}:
          {==}
        case Bt.BitTree.leaf{_}:
          {==}
        case Bt.BitTree.node{_, _}:
          {==}
    case 1n+p:
      match w t:
        case WCon{False{}, r} Bt.BitTree.node{lo, _}:
          get_low_or.eq(~V, ~z, p, k, r, lo)
        case WCon{True{}, r} Bt.BitTree.node{_, hi}:
          get_low_or.eq(~V, ~z, p, k, r, hi)
        case WCon{False{}, _} Bt.BitTree.none{}:
          {==}
        case WCon{True{}, _} Bt.BitTree.none{}:
          {==}
        case WCon{False{}, _} Bt.BitTree.leaf{_}:
          {==}
        case WCon{True{}, _} Bt.BitTree.leaf{_}:
          {==}

def set_low.eq(-V: Data, d: Nat, +k: Nat, w: Word(Nat.add(d, k)), +x: V, t: Bt.BitTree<V>) ->
  {Bt.BitTree.set_low(V, d, k, w, x, t) == Bt.BitTree.set(V, d, Sd.Word.low(d, k, w), x, t) : Bt.BitTree<V>}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      match w t:
        case WCon{False{}, +r} Bt.BitTree.node{+lo, +hi}:
          node.eq.l(V, Bt.BitTree.set_low(V, p, k, r, x, lo), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, lo), hi,
            set_low.eq(V, p, k, r, x, lo))
        case WCon{True{}, +r} Bt.BitTree.node{+lo, +hi}:
          node.eq.r(V, Bt.BitTree.set_low(V, p, k, r, x, hi), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, hi), lo,
            set_low.eq(V, p, k, r, x, hi))
        case WCon{False{}, +r} Bt.BitTree.none{}:
          node.eq.l(V, Bt.BitTree.set_low(V, p, k, r, x, Bt.BitTree.none{}), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, Bt.BitTree.none{}), Bt.BitTree.none{},
            set_low.eq(V, p, k, r, x, Bt.BitTree.none{}))
        case WCon{True{}, +r} Bt.BitTree.none{}:
          node.eq.r(V, Bt.BitTree.set_low(V, p, k, r, x, Bt.BitTree.none{}), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, Bt.BitTree.none{}), Bt.BitTree.none{},
            set_low.eq(V, p, k, r, x, Bt.BitTree.none{}))
        case WCon{False{}, +r} Bt.BitTree.leaf{_}:
          node.eq.l(V, Bt.BitTree.set_low(V, p, k, r, x, Bt.BitTree.none{}), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, Bt.BitTree.none{}), Bt.BitTree.none{},
            set_low.eq(V, p, k, r, x, Bt.BitTree.none{}))
        case WCon{True{}, +r} Bt.BitTree.leaf{_}:
          node.eq.r(V, Bt.BitTree.set_low(V, p, k, r, x, Bt.BitTree.none{}), Bt.BitTree.set(V, p, Sd.Word.low(p, k, r), x, Bt.BitTree.none{}), Bt.BitTree.none{},
            set_low.eq(V, p, k, r, x, Bt.BitTree.none{}))

# Depth well-formedness and parallel merge
# ----------------------------------------

def Wf(-V: Data, t: Bt.BitTree<V>, d: Nat) -> Bool:
  match t:
    case Bt.BitTree.none{}:
      True{}
    case Bt.BitTree.leaf{_}:
      match d:
        case 0n:
          True{}
        case 1n+_:
          False{}
    case Bt.BitTree.node{lo, hi}:
      match d:
        case 0n:
          False{}
        case 1n++p:
          Bool.and(Wf(V, lo, p), Wf(V, hi, p))

def wf.set(-V: Data, d: Nat, k: Word(d), +x: V, t: Bt.BitTree<V>, +h: {Wf(V, t, d) == True{} : Bool}) ->
  {Wf(V, Bt.BitTree.set(V, d, k, x, t), d) == True{} : Bool}:
  match d k t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Bt.BitTree.node{+lo, +hi}:
      K.and.i(Wf(V, Bt.BitTree.set(V, p, r, x, lo), p), Wf(V, hi, p),
        wf.set(V, p, r, x, lo, K.and.l(Wf(V, lo, p), Wf(V, hi, p), h)),
        K.and.r(Wf(V, lo, p), Wf(V, hi, p), h))
    case 1n++p WCon{True{}, +r} Bt.BitTree.node{+lo, +hi}:
      K.and.i(Wf(V, lo, p), Wf(V, Bt.BitTree.set(V, p, r, x, hi), p),
        K.and.l(Wf(V, lo, p), Wf(V, hi, p), h),
        wf.set(V, p, r, x, hi, K.and.r(Wf(V, lo, p), Wf(V, hi, p), h)))
    case 1n++p WCon{False{}, +r} Bt.BitTree.none{}:
      K.and.i(Wf(V, Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{}), p), True{},
        wf.set(V, p, r, x, Bt.BitTree.none{}, {==}), {==})
    case 1n++p WCon{True{}, +r} Bt.BitTree.none{}:
      K.and.i(True{}, Wf(V, Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{}), p),
        {==}, wf.set(V, p, r, x, Bt.BitTree.none{}, {==}))
    case 1n++p WCon{False{}, +r} Bt.BitTree.leaf{_}:
      K.ff({Wf(V, Bt.BitTree.node{Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{}), Bt.BitTree.none{}}, 1n+p) == True{} : Bool}, h)
    case 1n++p WCon{True{}, +r} Bt.BitTree.leaf{_}:
      K.ff({Wf(V, Bt.BitTree.node{Bt.BitTree.none{}, Bt.BitTree.set(V, p, r, x, Bt.BitTree.none{})}, 1n+p) == True{} : Bool}, h)

def wf.merge(~V: Data, ~f: V -> V -> V, d: Nat, a: Bt.BitTree<V>, b: Bt.BitTree<V>,
  +ha: {Wf(V, a, d) == True{} : Bool}, +hb: {Wf(V, b, d) == True{} : Bool}) ->
  {Wf(V, Bt.BitTree.merge(~V, ~f, a, b), d) == True{} : Bool}:
  match d a b:
    case _ Bt.BitTree.none{} _:
      hb
    case _ Bt.BitTree.leaf{_} Bt.BitTree.none{}:
      ha
    case _ Bt.BitTree.node{_, _} Bt.BitTree.none{}:
      ha
    case 0n Bt.BitTree.leaf{_} Bt.BitTree.leaf{_}:
      {==}
    case 0n Bt.BitTree.node{_, _} Bt.BitTree.leaf{_}:
      K.ff({Wf(V, Bt.BitTree.merge(~V, ~f, a, b), 0n) == True{} : Bool}, ha)
    case 0n Bt.BitTree.node{_, _} Bt.BitTree.node{_, _}:
      K.ff({Wf(V, Bt.BitTree.merge(~V, ~f, a, b), 0n) == True{} : Bool}, ha)
    case 0n Bt.BitTree.leaf{x} Bt.BitTree.node{_, _}:
      K.ff({Wf(V, Bt.BitTree.leaf{x}, 0n) == True{} : Bool}, hb)
    case 1n++p Bt.BitTree.node{+l1, +r1} Bt.BitTree.node{+l2, +r2}:
      K.and.i(Wf(V, Bt.BitTree.merge(~V, ~f, l1, l2), p), Wf(V, Bt.BitTree.merge(~V, ~f, r1, r2), p),
        wf.merge(~V, ~f, p, l1, l2, K.and.l(Wf(V, l1, p), Wf(V, r1, p), ha), K.and.l(Wf(V, l2, p), Wf(V, r2, p), hb)),
        wf.merge(~V, ~f, p, r1, r2, K.and.r(Wf(V, l1, p), Wf(V, r1, p), ha), K.and.r(Wf(V, l2, p), Wf(V, r2, p), hb)))
    case 1n++p Bt.BitTree.leaf{x} Bt.BitTree.leaf{y}:
      K.ff({Wf(V, Bt.BitTree.leaf{f(x, y)}, 1n+p) == True{} : Bool}, ha)
    case 1n++p Bt.BitTree.leaf{x} Bt.BitTree.node{_, _}:
      K.ff({Wf(V, Bt.BitTree.leaf{x}, 1n+p) == True{} : Bool}, ha)
    case 1n++p Bt.BitTree.node{_, _} Bt.BitTree.leaf{y}:
      K.ff({Wf(V, Bt.BitTree.leaf{y}, 1n+p) == True{} : Bool}, hb)

def Maybe.merge(~V: Data, ~f: V -> V -> V, a: Maybe<&2, V>, b: Maybe<&2, V>) -> Maybe<&2, V>:
  match a:
    case None{}:
      b
    case Some{x}:
      match b:
        case None{}:
          Some{x}
        case Some{y}:
          Some{f(x, y)}

def maybe.merge.none_r(~V: Data, ~f: V -> V -> V, a: Maybe<&2, V>) ->
  {Maybe.merge(~V, ~f, a, None{}) == a : Maybe<&2, V>}:
  match a:
    case None{}:
      {==}
    case Some{_}:
      {==}

def get.merge(~V: Data, ~f: V -> V -> V, d: Nat, k: Word(d), a: Bt.BitTree<V>, b: Bt.BitTree<V>,
  +ha: {Wf(V, a, d) == True{} : Bool}, +hb: {Wf(V, b, d) == True{} : Bool}) ->
  {Bt.BitTree.get(V, d, k, Bt.BitTree.merge(~V, ~f, a, b)) == Maybe.merge(~V, ~f, Bt.BitTree.get(V, d, k, a), Bt.BitTree.get(V, d, k, b)) : Maybe<&2, V>}:
  match d k a b:
    case _ _ Bt.BitTree.none{} _:
      %Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, d, k, Bt.BitTree.none{}), None{}, get.none(V, d, k)) :
        {Bt.BitTree.get(V, d, k, b) == Maybe.merge(~V, ~f, _, Bt.BitTree.get(V, d, k, b)) : Maybe<&2, V>}
      {==}
    case _ _ Bt.BitTree.leaf{+x} Bt.BitTree.none{}:
      %Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, d, k, Bt.BitTree.none{}), None{}, get.none(V, d, k)) :
        {Bt.BitTree.get(V, d, k, Bt.BitTree.leaf{x}) == Maybe.merge(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.leaf{x}), _) : Maybe<&2, V>}
      Equal.sym(Maybe<&2, V>, Maybe.merge(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.leaf{x}), None{}), Bt.BitTree.get(V, d, k, Bt.BitTree.leaf{x}),
        maybe.merge.none_r(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.leaf{x})))
    case _ _ Bt.BitTree.node{+l, +r} Bt.BitTree.none{}:
      %Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, d, k, Bt.BitTree.none{}), None{}, get.none(V, d, k)) :
        {Bt.BitTree.get(V, d, k, Bt.BitTree.node{l, r}) == Maybe.merge(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.node{l, r}), _) : Maybe<&2, V>}
      Equal.sym(Maybe<&2, V>, Maybe.merge(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.node{l, r}), None{}), Bt.BitTree.get(V, d, k, Bt.BitTree.node{l, r}),
        maybe.merge.none_r(~V, ~f, Bt.BitTree.get(V, d, k, Bt.BitTree.node{l, r})))
    case 0n WNil{} Bt.BitTree.leaf{_} Bt.BitTree.leaf{_}:
      {==}
    case 0n WNil{} Bt.BitTree.node{_, _} Bt.BitTree.leaf{_}:
      K.ff({Bt.BitTree.get(V, 0n, WNil{}, Bt.BitTree.merge(~V, ~f, a, b)) == Maybe.merge(~V, ~f, None{}, Bt.BitTree.get(V, 0n, WNil{}, b)) : Maybe<&2, V>}, ha)
    case 0n WNil{} Bt.BitTree.node{_, _} Bt.BitTree.node{_, _}:
      K.ff({Bt.BitTree.get(V, 0n, WNil{}, Bt.BitTree.merge(~V, ~f, a, b)) == None{} : Maybe<&2, V>}, ha)
    case 0n WNil{} Bt.BitTree.leaf{x} Bt.BitTree.node{_, _}:
      K.ff({Some{x} == Some{x} : Maybe<&2, V>}, hb)
    case 1n++p WCon{False{}, +r} Bt.BitTree.node{+l1, +r1} Bt.BitTree.node{+l2, +r2}:
      get.merge(~V, ~f, p, r, l1, l2, K.and.l(Wf(V, l1, p), Wf(V, r1, p), ha), K.and.l(Wf(V, l2, p), Wf(V, r2, p), hb))
    case 1n++p WCon{True{}, +r} Bt.BitTree.node{+l1, +r1} Bt.BitTree.node{+l2, +r2}:
      get.merge(~V, ~f, p, r, r1, r2, K.and.r(Wf(V, l1, p), Wf(V, r1, p), ha), K.and.r(Wf(V, l2, p), Wf(V, r2, p), hb))
    case 1n++p WCon{_, _} Bt.BitTree.leaf{_} Bt.BitTree.leaf{_}:
      K.ff({Bt.BitTree.get(V, 1n+p, k, Bt.BitTree.merge(~V, ~f, a, b)) == None{} : Maybe<&2, V>}, ha)
    case 1n++p WCon{_, _} Bt.BitTree.leaf{_} Bt.BitTree.node{_, _}:
      K.ff({Bt.BitTree.get(V, 1n+p, k, Bt.BitTree.merge(~V, ~f, a, b)) == Maybe.merge(~V, ~f, None{}, Bt.BitTree.get(V, 1n+p, k, b)) : Maybe<&2, V>}, ha)
    case 1n++p WCon{_, _} Bt.BitTree.node{_, _} Bt.BitTree.leaf{_}:
      K.ff({Bt.BitTree.get(V, 1n+p, k, Bt.BitTree.merge(~V, ~f, a, b)) == Maybe.merge(~V, ~f, Bt.BitTree.get(V, 1n+p, k, a), None{}) : Maybe<&2, V>}, hb)

# Canonical shape and extensionality
# ----------------------------------

# canonical: depth-d well-formed and no redundant node{none, none}
def Canon(-V: Data, t: Bt.BitTree<V>, d: Nat) -> Bool:
  match t:
    case Bt.BitTree.none{}:
      True{}
    case Bt.BitTree.leaf{_}:
      match d:
        case 0n:
          True{}
        case 1n+_:
          False{}
    case Bt.BitTree.node{+lo, +hi}:
      match d:
        case 0n:
          False{}
        case 1n++p:
          Bool.and(Bool.not(Bool.and(Bt.BitTree.is_none(V, lo), Bt.BitTree.is_none(V, hi))),
            Bool.and(Canon(V, lo, p), Canon(V, hi, p)))

# a non-none canonical tree contains at least one key with Some{v}
type HasKey<-V: Data, -d: Nat, -t: Bt.BitTree<V>> is Data:
  HasKey{k: Word(d), v: V, e: {Bt.BitTree.get(V, d, k, t) == Some{v} : Maybe<&2, V>}}

def has_key.lo(-V: Data, -p: Nat, -lo: Bt.BitTree<V>, -hi: Bt.BitTree<V>, hk: HasKey<V, p, lo>) ->
  HasKey<V, 1n+p, Bt.BitTree.node{lo, hi}>:
  match hk:
    case HasKey{r, v, e}:
      HasKey{WCon{False{}, r}, v, e}

def has_key.hi(-V: Data, -p: Nat, -lo: Bt.BitTree<V>, -hi: Bt.BitTree<V>, hk: HasKey<V, p, hi>) ->
  HasKey<V, 1n+p, Bt.BitTree.node{lo, hi}>:
  match hk:
    case HasKey{r, v, e}:
      HasKey{WCon{True{}, r}, v, e}

def canon.some(-V: Data, d: Nat, t: Bt.BitTree<V>,
  +hc: {Canon(V, t, d) == True{} : Bool}, hn: {Bt.BitTree.is_none(V, t) == False{} : Bool}) -> HasKey<V, d, t>:
  match d t:
    case _ Bt.BitTree.none{}:
      K.ft(HasKey<V, d, Bt.BitTree.none{}>, hn)
    case 0n Bt.BitTree.leaf{x}:
      HasKey{WNil{}, x, {==}}
    case 0n Bt.BitTree.node{lo, hi}:
      K.ff(HasKey<V, 0n, Bt.BitTree.node{lo, hi}>, hc)
    case 1n+p Bt.BitTree.leaf{x}:
      K.ff(HasKey<V, 1n+p, Bt.BitTree.leaf{x}>, hc)
    case 1n++p Bt.BitTree.node{Bt.BitTree.none{}, +hi}:
      +hnb = K.not.t(Bt.BitTree.is_none(V, hi),
        K.and.l(Bool.not(Bt.BitTree.is_none(V, hi)), Canon(V, hi, p), hc))
      +hhi = K.and.r(Bool.not(Bt.BitTree.is_none(V, hi)), Canon(V, hi, p), hc)
      has_key.hi(V, p, Bt.BitTree.none{}, hi, canon.some(V, p, hi, hhi, hnb))
    case 1n++p Bt.BitTree.node{Bt.BitTree.leaf{+x}, +hi}:
      +hlo = K.and.l(Canon(V, Bt.BitTree.leaf{x}, p), Canon(V, hi, p), hc)
      has_key.lo(V, p, Bt.BitTree.leaf{x}, hi, canon.some(V, p, Bt.BitTree.leaf{x}, hlo, {==}))
    case 1n++p Bt.BitTree.node{Bt.BitTree.node{+a, +b}, +hi}:
      +hlo = K.and.l(Canon(V, Bt.BitTree.node{a, b}, p), Canon(V, hi, p), hc)
      has_key.lo(V, p, Bt.BitTree.node{a, b}, hi, canon.some(V, p, Bt.BitTree.node{a, b}, hlo, {==}))

# extensional equality at depth d (Data, so linearly splittable and duplicable)
def ExtEq(-V: Data, d: Nat, a: Bt.BitTree<V>, b: Bt.BitTree<V>) -> Data:
  match d:
    case 0n:
      {Bt.BitTree.get(V, 0n, WNil{}, a) == Bt.BitTree.get(V, 0n, WNil{}, b) : Maybe<&2, V>}
    case 1n++p:
      K.P2(ExtEq(V, p, Bt.BitTree.lo(V, a), Bt.BitTree.lo(V, b)),
           ExtEq(V, p, Bt.BitTree.hi(V, a), Bt.BitTree.hi(V, b)))

def get.step_lo(-V: Data, +p: Nat, +r: Word(p), t: Bt.BitTree<V>) ->
  {Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, t) == Bt.BitTree.get(V, p, r, Bt.BitTree.lo(V, t)) : Maybe<&2, V>}:
  match t:
    case Bt.BitTree.none{}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case Bt.BitTree.leaf{_}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case Bt.BitTree.node{_, _}:
      {==}

def get.step_hi(-V: Data, +p: Nat, +r: Word(p), t: Bt.BitTree<V>) ->
  {Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, t) == Bt.BitTree.get(V, p, r, Bt.BitTree.hi(V, t)) : Maybe<&2, V>}:
  match t:
    case Bt.BitTree.none{}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case Bt.BitTree.leaf{_}:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.none{}), None{}, get.none(V, p, r))
    case Bt.BitTree.node{_, _}:
      {==}

def ext_eq.get(-V: Data, d: Nat, k: Word(d), +a: Bt.BitTree<V>, +b: Bt.BitTree<V>, heq: ExtEq(V, d, a, b)) ->
  {Bt.BitTree.get(V, d, k, a) == Bt.BitTree.get(V, d, k, b) : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      heq
    case 1n++p WCon{False{}, +r}:
      (hl, _) = heq
      Equal.trans(Maybe<&2, V>, Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, a), Bt.BitTree.get(V, p, r, Bt.BitTree.lo(V, a)), Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, b),
        get.step_lo(V, p, r, a),
        Equal.trans(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.lo(V, a)), Bt.BitTree.get(V, p, r, Bt.BitTree.lo(V, b)), Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, b),
          ext_eq.get(V, p, r, Bt.BitTree.lo(V, a), Bt.BitTree.lo(V, b), hl),
          Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, 1n+p, WCon{False{}, r}, b), Bt.BitTree.get(V, p, r, Bt.BitTree.lo(V, b)), get.step_lo(V, p, r, b))))
    case 1n++p WCon{True{}, +r}:
      (_, hr) = heq
      Equal.trans(Maybe<&2, V>, Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, a), Bt.BitTree.get(V, p, r, Bt.BitTree.hi(V, a)), Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, b),
        get.step_hi(V, p, r, a),
        Equal.trans(Maybe<&2, V>, Bt.BitTree.get(V, p, r, Bt.BitTree.hi(V, a)), Bt.BitTree.get(V, p, r, Bt.BitTree.hi(V, b)), Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, b),
          ext_eq.get(V, p, r, Bt.BitTree.hi(V, a), Bt.BitTree.hi(V, b), hr),
          Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, 1n+p, WCon{True{}, r}, b), Bt.BitTree.get(V, p, r, Bt.BitTree.hi(V, b)), get.step_hi(V, p, r, b))))

def ext_eq.sym(-V: Data, d: Nat, +a: Bt.BitTree<V>, +b: Bt.BitTree<V>, heq: ExtEq(V, d, a, b)) ->
  ExtEq(V, d, b, a):
  match d:
    case 0n:
      Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, 0n, WNil{}, a), Bt.BitTree.get(V, 0n, WNil{}, b), heq)
    case 1n++p:
      (hl, hr) = heq
      (ext_eq.sym(V, p, Bt.BitTree.lo(V, a), Bt.BitTree.lo(V, b), hl),
       ext_eq.sym(V, p, Bt.BitTree.hi(V, a), Bt.BitTree.hi(V, b), hr))

def ext.contra(-V: Data, +d: Nat, -G: Type, +t: Bt.BitTree<V>, hk: HasKey<V, d, t>,
  heq: ExtEq(V, d, Bt.BitTree.none{}, t)) -> G:
  match hk:
    case HasKey{+k, +v, e}:
      K.none.some(V, G, v,
        Equal.trans(Maybe<&2, V>, None{}, Bt.BitTree.get(V, d, k, t), Some{v},
          Equal.trans(Maybe<&2, V>, None{}, Bt.BitTree.get(V, d, k, Bt.BitTree.none{}), Bt.BitTree.get(V, d, k, t),
            Equal.sym(Maybe<&2, V>, Bt.BitTree.get(V, d, k, Bt.BitTree.none{}), None{}, get.none(V, d, k)),
            ext_eq.get(V, d, k, Bt.BitTree.none{}, t, heq)), e))

# extensionality: two canonical depth-d BitTrees with identical lookups are equal
def ext(-V: Data, d: Nat, a: Bt.BitTree<V>, b: Bt.BitTree<V>,
  +ha: {Canon(V, a, d) == True{} : Bool}, +hb: {Canon(V, b, d) == True{} : Bool},
  heq: ExtEq(V, d, a, b)) ->
  {a == b : Bt.BitTree<V>}:
  match d a b:
    case _ Bt.BitTree.none{} Bt.BitTree.none{}:
      {==}
    case 0n Bt.BitTree.leaf{+x} Bt.BitTree.leaf{+y}:
      Equal.cong(V, Bt.BitTree<V>, z => Bt.BitTree.leaf{z}, x, y, K.some.inj(V, x, y, heq))
    case 0n Bt.BitTree.none{} Bt.BitTree.leaf{+y}:
      K.none.some(V, {Bt.BitTree.none{} == Bt.BitTree.leaf{y} : Bt.BitTree<V>}, y, heq)
    case 0n Bt.BitTree.leaf{+x} Bt.BitTree.none{}:
      K.none.some(V, {Bt.BitTree.leaf{x} == Bt.BitTree.none{} : Bt.BitTree<V>}, x,
        Equal.sym(Maybe<&2, V>, Some{x}, None{}, heq))
    case 0n Bt.BitTree.node{_, _} _:
      K.ff({a == b : Bt.BitTree<V>}, ha)
    case 0n _ Bt.BitTree.node{_, _}:
      K.ff({a == b : Bt.BitTree<V>}, hb)
    case 1n+p Bt.BitTree.leaf{_} _:
      K.ff({a == b : Bt.BitTree<V>}, ha)
    case 1n+p _ Bt.BitTree.leaf{_}:
      K.ff({a == b : Bt.BitTree<V>}, hb)
    case 1n++p Bt.BitTree.none{} Bt.BitTree.node{+l2, +r2}:
      ext.contra(V, 1n+p, {Bt.BitTree.none{} == Bt.BitTree.node{l2, r2} : Bt.BitTree<V>}, Bt.BitTree.node{l2, r2},
        canon.some(V, 1n+p, Bt.BitTree.node{l2, r2}, hb, {==}), heq)
    case 1n++p Bt.BitTree.node{+l1, +r1} Bt.BitTree.none{}:
      ext.contra(V, 1n+p, {Bt.BitTree.node{l1, r1} == Bt.BitTree.none{} : Bt.BitTree<V>}, Bt.BitTree.node{l1, r1},
        canon.some(V, 1n+p, Bt.BitTree.node{l1, r1}, ha, {==}),
        ext_eq.sym(V, 1n+p, Bt.BitTree.node{l1, r1}, Bt.BitTree.none{}, heq))
    case 1n++p Bt.BitTree.node{+l1, +r1} Bt.BitTree.node{+l2, +r2}:
      (hl, hr) = heq
      +ha2 = K.and.r(Bool.not(Bool.and(Bt.BitTree.is_none(V, l1), Bt.BitTree.is_none(V, r1))),
        Bool.and(Canon(V, l1, p), Canon(V, r1, p)), ha)
      +hb2 = K.and.r(Bool.not(Bool.and(Bt.BitTree.is_none(V, l2), Bt.BitTree.is_none(V, r2))),
        Bool.and(Canon(V, l2, p), Canon(V, r2, p)), hb)
      +el = ext(V, p, l1, l2, K.and.l(Canon(V, l1, p), Canon(V, r1, p), ha2), K.and.l(Canon(V, l2, p), Canon(V, r2, p), hb2), hl)
      +er = ext(V, p, r1, r2, K.and.r(Canon(V, l1, p), Canon(V, r1, p), ha2), K.and.r(Canon(V, l2, p), Canon(V, r2, p), hb2), hr)
      %el : {Bt.BitTree.node{l1, r1} == Bt.BitTree.node{_, r2} : Bt.BitTree<V>}
      node.eq.r(V, r1, r2, l1, er)

# MonTree laws
# ------------

def mon.get.none(-M: Data, -V: Data, d: Nat, k: Word(d)) ->
  {Bt.MonTree.get(M, V, d, k, Bt.MonTree.none{}) == None{} : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def mon.get.set(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  d: Nat, k: Word(d), +x: V, t: Bt.MonTree<M, V>) ->
  {Bt.MonTree.get(M, V, d, k, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, d, k, x, t)) == Some{x} : Maybe<&2, V>}:
  match d k:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, r}:
      match t:
        case Bt.MonTree.node{_, lo, _}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo)
        case Bt.MonTree.none{}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})
        case Bt.MonTree.leaf{_}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})
    case 1n+p WCon{True{}, r}:
      match t:
        case Bt.MonTree.node{_, _, hi}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi)
        case Bt.MonTree.none{}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})
        case Bt.MonTree.leaf{_}:
          mon.get.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})

def mon.get.other(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  d: Nat, j: Word(d), k: Word(d), +x: V, t: Bt.MonTree<M, V>,
  h: {Cmp.is_eq(Word.cmp(d, j, k)) == False{} : Bool}) ->
  {Bt.MonTree.get(M, V, d, j, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, d, k, x, t)) == Bt.MonTree.get(M, V, d, j, t) : Maybe<&2, V>}:
  match d j k t:
    case 0n WNil{} WNil{} t0:
      K.ft({Some{x} == Bt.MonTree.get(M, V, 0n, WNil{}, t0) : Maybe<&2, V>}, h)
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.MonTree.node{_, lo, _}:
      mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, lo, cmp.rest(False{}, Word.cmp(p, r, s), h))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.MonTree.node{_, _, hi}:
      mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, hi, cmp.rest(True{}, Word.cmp(p, r, s), h))
    case 1n+_ WCon{False{}, _} WCon{True{}, _} Bt.MonTree.node{_, _, _}:
      {==}
    case 1n+_ WCon{True{}, _} WCon{False{}, _} Bt.MonTree.node{_, _, _}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.MonTree.none{}:
      Equal.trans(Maybe<&2, V>,
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, s, x, Bt.MonTree.none{})),
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.none{}), None{},
        mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, Bt.MonTree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)),
        mon.get.none(M, V, p, r))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.MonTree.none{}:
      Equal.trans(Maybe<&2, V>,
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, s, x, Bt.MonTree.none{})),
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.none{}), None{},
        mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, Bt.MonTree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)),
        mon.get.none(M, V, p, r))
    case 1n++p WCon{False{}, +r} WCon{False{}, +s} Bt.MonTree.leaf{_}:
      Equal.trans(Maybe<&2, V>,
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, s, x, Bt.MonTree.none{})),
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.none{}), None{},
        mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, Bt.MonTree.none{}, cmp.rest(False{}, Word.cmp(p, r, s), h)),
        mon.get.none(M, V, p, r))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s} Bt.MonTree.leaf{_}:
      Equal.trans(Maybe<&2, V>,
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, s, x, Bt.MonTree.none{})),
        Bt.MonTree.get(M, V, p, r, Bt.MonTree.none{}), None{},
        mon.get.other(~M, ~V, ~z, ~of_leaf, ~op, p, r, s, x, Bt.MonTree.none{}, cmp.rest(True{}, Word.cmp(p, r, s), h)),
        mon.get.none(M, V, p, r))
    case 1n++p WCon{False{}, +r} WCon{True{}, _} Bt.MonTree.none{}:
      mon.get.none(M, V, p, r)
    case 1n++p WCon{True{}, +r} WCon{False{}, _} Bt.MonTree.none{}:
      mon.get.none(M, V, p, r)
    case 1n++p WCon{False{}, +r} WCon{True{}, _} Bt.MonTree.leaf{_}:
      mon.get.none(M, V, p, r)
    case 1n++p WCon{True{}, +r} WCon{False{}, _} Bt.MonTree.leaf{_}:
      mon.get.none(M, V, p, r)

def mon.measure.join(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  +lo: Bt.MonTree<M, V>, +hi: Bt.MonTree<M, V>) ->
  {Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, lo, hi)) ==
    op(Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, lo), Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, hi)) : M}:
  {==}

def mon.measure.join_sparse(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  hzz: {op(z, z) == z : M}, lo: Bt.MonTree<M, V>, hi: Bt.MonTree<M, V>) ->
  {Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, Bt.MonTree.join_sparse(~M, ~V, ~z, ~of_leaf, ~op, lo, hi)) ==
    op(Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, lo), Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, hi)) : M}:
  match lo hi:
    case Bt.MonTree.none{} Bt.MonTree.none{}:
      Equal.sym(M, op(z, z), z, hzz)
    case Bt.MonTree.none{} Bt.MonTree.leaf{_}:
      {==}
    case Bt.MonTree.none{} Bt.MonTree.node{_, _, _}:
      {==}
    case Bt.MonTree.leaf{_} _:
      {==}
    case Bt.MonTree.node{_, _, _} _:
      {==}

# cached-summary invariant: every internal node holds op(measure(lo), measure(hi))
def MonValid(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, t: Bt.MonTree<M, V>) -> Data:
  match t:
    case Bt.MonTree.none{}:
      Unit
    case Bt.MonTree.leaf{_}:
      Unit
    case Bt.MonTree.node{m, +lo, +hi}:
      K.P2({m == op(Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, lo), Bt.MonTree.measure(~M, ~V, ~z, ~of_leaf, hi)) : M},
        K.P2(MonValid(~M, ~V, ~z, ~of_leaf, ~op, lo), MonValid(~M, ~V, ~z, ~of_leaf, ~op, hi)))

def mon.valid.join(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  +lo: Bt.MonTree<M, V>, +hi: Bt.MonTree<M, V>,
  hl: MonValid(~M, ~V, ~z, ~of_leaf, ~op, lo), hr: MonValid(~M, ~V, ~z, ~of_leaf, ~op, hi)) ->
  MonValid(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, lo, hi)):
  ({==}, (hl, hr))

def mon.valid.set(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  d: Nat, k: Word(d), +x: V, t: Bt.MonTree<M, V>, hv: MonValid(~M, ~V, ~z, ~of_leaf, ~op, t)) ->
  MonValid(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, d, k, x, t)):
  match d k:
    case 0n WNil{}:
      Unit{}
    case 1n++p WCon{False{}, +r}:
      match t:
        case Bt.MonTree.node{_, +lo, +hi}:
          (_, (hl, hr)) = hv
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo), hi,
            mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo, hl), hr)
        case Bt.MonTree.none{}:
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), Bt.MonTree.none{},
            mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}, Unit{}), Unit{})
        case Bt.MonTree.leaf{_}:
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), Bt.MonTree.none{},
            mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}, Unit{}), Unit{})
    case 1n++p WCon{True{}, +r}:
      match t:
        case Bt.MonTree.node{_, +lo, +hi}:
          (_, (hl, hr)) = hv
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, lo, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi),
            hl, mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi, hr))
        case Bt.MonTree.none{}:
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}),
            Unit{}, mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}, Unit{}))
        case Bt.MonTree.leaf{_}:
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}),
            Unit{}, mon.valid.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}, Unit{}))

def mon.valid.merge(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, ~combine: V -> V -> V,
  a: Bt.MonTree<M, V>, b: Bt.MonTree<M, V>,
  ha: MonValid(~M, ~V, ~z, ~of_leaf, ~op, a), hb: MonValid(~M, ~V, ~z, ~of_leaf, ~op, b)) ->
  MonValid(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, a, b)):
  match a:
    case Bt.MonTree.none{}:
      hb
    case Bt.MonTree.leaf{_}:
      match b:
        case Bt.MonTree.none{}:
          Unit{}
        case Bt.MonTree.leaf{_}:
          Unit{}
        case Bt.MonTree.node{_, _, _}:
          Unit{}
    case Bt.MonTree.node{_, +l1, +r1}:
      match b:
        case Bt.MonTree.none{}:
          ha
        case Bt.MonTree.leaf{_}:
          Unit{}
        case Bt.MonTree.node{_, +l2, +r2}:
          (_, (hl1, hr1)) = ha
          (_, (hl2, hr2)) = hb
          mon.valid.join(~M, ~V, ~z, ~of_leaf, ~op,
            Bt.MonTree.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, l1, l2),
            Bt.MonTree.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, r1, r2),
            mon.valid.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, l1, l2, hl1, hl2),
            mon.valid.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, r1, r2, hr1, hr2))
