import Base
import ./impl.bend as Tr

# Incremental.Trie Proofs (internal data-structure lemmas)
# ========================================================

def TP.get_empty(-V: Data, n: Nat, w: Word(n)) -> {Tr.Trie.get_w(V, n, w, Tr.Trie.empty{}) == None{} : Maybe<&2, V>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}

def TP.get_after_set_w(-V: Data, n: Nat, w: Word(n), +v: V, t: Tr.Trie<V>) ->
  {Tr.Trie.get_w(V, n, w, Tr.Trie.set_w(V, n, w, v, t)) == Some{v} : Maybe<&2, V>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, rest}:
      match t:
        case Tr.Trie.empty{}:
          TP.get_after_set_w(V, p, rest, v, Tr.Trie.empty{})
        case Tr.Trie.leaf{_}:
          TP.get_after_set_w(V, p, rest, v, Tr.Trie.empty{})
        case Tr.Trie.node{lo, _}:
          TP.get_after_set_w(V, p, rest, v, lo)
    case 1n+p WCon{True{}, rest}:
      match t:
        case Tr.Trie.empty{}:
          TP.get_after_set_w(V, p, rest, v, Tr.Trie.empty{})
        case Tr.Trie.leaf{_}:
          TP.get_after_set_w(V, p, rest, v, Tr.Trie.empty{})
        case Tr.Trie.node{_, hi}:
          TP.get_after_set_w(V, p, rest, v, hi)

def TP.trie_get_after_set(-V: Data, k: U32, +v: V, t: Tr.Trie<V>) ->
  {Tr.Trie.get(V, k, Tr.Trie.set(V, k, v, t)) == Some{v} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      TP.get_after_set_w(V, 32n, w, v, t)

def TP.set_frame_w(-V: Data, n: Nat, w1: Word(n), w2: Word(n), +v: V, t: Tr.Trie<V>,
  neq: {w1 != w2 : Word(n)}) ->
  {Tr.Trie.get_w(V, n, w2, Tr.Trie.set_w(V, n, w1, v, t)) == Tr.Trie.get_w(V, n, w2, t) : Maybe<&2, V>}:
  match n w1 w2:
    case 0n WNil{} WNil{}:
      Empty.absurd({Tr.Trie.get_w(V, 0n, WNil{}, Tr.Trie.leaf{v}) == Tr.Trie.get_w(V, 0n, WNil{}, t) : Maybe<&2, V>}, neq({==}))
    case 1n+(+p) WCon{False{}, r1} WCon{False{}, +r2}:
      match t:
        case Tr.Trie.empty{}:
          Equal.trans(Maybe<&2, V>,
            Tr.Trie.get_w(V, p, r2, Tr.Trie.set_w(V, p, r1, v, Tr.Trie.empty{})),
            Tr.Trie.get_w(V, p, r2, Tr.Trie.empty{}),
            None{},
            TP.set_frame_w(V, p, r1, r2, v, Tr.Trie.empty{}, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, r1, r2, eq))),
            TP.get_empty(V, p, r2))
        case Tr.Trie.leaf{_}:
          Equal.trans(Maybe<&2, V>,
            Tr.Trie.get_w(V, p, r2, Tr.Trie.set_w(V, p, r1, v, Tr.Trie.empty{})),
            Tr.Trie.get_w(V, p, r2, Tr.Trie.empty{}),
            None{},
            TP.set_frame_w(V, p, r1, r2, v, Tr.Trie.empty{}, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, r1, r2, eq))),
            TP.get_empty(V, p, r2))
        case Tr.Trie.node{lo, _}:
          TP.set_frame_w(V, p, r1, r2, v, lo, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, r1, r2, eq)))
    case 1n+p WCon{False{}, _} WCon{True{}, r2}:
      match t:
        case Tr.Trie.empty{}:
          TP.get_empty(V, p, r2)
        case Tr.Trie.leaf{_}:
          TP.get_empty(V, p, r2)
        case Tr.Trie.node{_, _}:
          {==}
    case 1n+p WCon{True{}, _} WCon{False{}, r2}:
      match t:
        case Tr.Trie.empty{}:
          TP.get_empty(V, p, r2)
        case Tr.Trie.leaf{_}:
          TP.get_empty(V, p, r2)
        case Tr.Trie.node{_, _}:
          {==}
    case 1n+(+p) WCon{True{}, r1} WCon{True{}, +r2}:
      match t:
        case Tr.Trie.empty{}:
          Equal.trans(Maybe<&2, V>,
            Tr.Trie.get_w(V, p, r2, Tr.Trie.set_w(V, p, r1, v, Tr.Trie.empty{})),
            Tr.Trie.get_w(V, p, r2, Tr.Trie.empty{}),
            None{},
            TP.set_frame_w(V, p, r1, r2, v, Tr.Trie.empty{}, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, r1, r2, eq))),
            TP.get_empty(V, p, r2))
        case Tr.Trie.leaf{_}:
          Equal.trans(Maybe<&2, V>,
            Tr.Trie.get_w(V, p, r2, Tr.Trie.set_w(V, p, r1, v, Tr.Trie.empty{})),
            Tr.Trie.get_w(V, p, r2, Tr.Trie.empty{}),
            None{},
            TP.set_frame_w(V, p, r1, r2, v, Tr.Trie.empty{}, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, r1, r2, eq))),
            TP.get_empty(V, p, r2))
        case Tr.Trie.node{_, hi}:
          TP.set_frame_w(V, p, r1, r2, v, hi, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, r1, r2, eq)))

def TP.trie_set_frame(-V: Data, k1: U32, k2: U32, +v: V, t: Tr.Trie<V>, neq: {k1 != k2 : U32}) ->
  {Tr.Trie.get(V, k2, Tr.Trie.set(V, k1, v, t)) == Tr.Trie.get(V, k2, t) : Maybe<&2, V>}:
  match k1 k2:
    case U32{w1} U32{w2}:
      TP.set_frame_w(V, 32n, w1, w2, v, t, eq => neq(Equal.cong(Word(32n), U32, x => U32{x}, w1, w2, eq)))

def TP.get_prune_lo(-V: Data, p: Nat, r: Word(p), lo: Tr.Trie<V>, hi: Tr.Trie<V>) ->
  {Tr.Trie.get_w(V, 1n+p, WCon{False{}, r}, Tr.Trie.node_prune(V, lo, hi)) == Tr.Trie.get_w(V, p, r, lo) : Maybe<&2, V>}:
  match lo hi:
    case Tr.Trie.empty{} Tr.Trie.empty{}:
      Equal.sym(Maybe<&2, V>, Tr.Trie.get_w(V, p, r, Tr.Trie.empty{}), None{}, TP.get_empty(V, p, r))
    case Tr.Trie.empty{} Tr.Trie.leaf{_}:
      {==}
    case Tr.Trie.empty{} Tr.Trie.node{_, _}:
      {==}
    case Tr.Trie.leaf{_} _:
      {==}
    case Tr.Trie.node{_, _} _:
      {==}

def TP.get_prune_hi(-V: Data, p: Nat, r: Word(p), lo: Tr.Trie<V>, hi: Tr.Trie<V>) ->
  {Tr.Trie.get_w(V, 1n+p, WCon{True{}, r}, Tr.Trie.node_prune(V, lo, hi)) == Tr.Trie.get_w(V, p, r, hi) : Maybe<&2, V>}:
  match lo hi:
    case Tr.Trie.empty{} Tr.Trie.empty{}:
      Equal.sym(Maybe<&2, V>, Tr.Trie.get_w(V, p, r, Tr.Trie.empty{}), None{}, TP.get_empty(V, p, r))
    case Tr.Trie.empty{} Tr.Trie.leaf{_}:
      {==}
    case Tr.Trie.empty{} Tr.Trie.node{_, _}:
      {==}
    case Tr.Trie.leaf{_} _:
      {==}
    case Tr.Trie.node{_, _} _:
      {==}

def TP.get_after_del_w(-V: Data, n: Nat, w: Word(n), t: Tr.Trie<V>) ->
  {Tr.Trie.get_w(V, n, w, Tr.Trie.del_w(V, n, w, t)) == None{} : Maybe<&2, V>}:
  match n w t:
    case 0n WNil{} Tr.Trie.empty{}:
      {==}
    case 1n+(+p) WCon{False{}, +r} Tr.Trie.empty{}:
      {==}
    case 1n+(+p) WCon{True{}, +r} Tr.Trie.empty{}:
      {==}
    case 0n WNil{} Tr.Trie.leaf{_}:
      {==}
    case 0n WNil{} Tr.Trie.node{_, _}:
      {==}
    case 1n+(+p) WCon{False{}, +r} Tr.Trie.leaf{_}:
      {==}
    case 1n+(+p) WCon{True{}, +r} Tr.Trie.leaf{_}:
      {==}
    case 1n+p WCon{False{}, +r} Tr.Trie.node{+lo, hi}:
      Equal.trans(Maybe<&2, V>,
        Tr.Trie.get_w(V, 1n+p, WCon{False{}, r}, Tr.Trie.node_prune(V, Tr.Trie.del_w(V, p, r, lo), hi)),
        Tr.Trie.get_w(V, p, r, Tr.Trie.del_w(V, p, r, lo)),
        None{},
        TP.get_prune_lo(V, p, r, Tr.Trie.del_w(V, p, r, lo), hi),
        TP.get_after_del_w(V, p, r, lo))
    case 1n+p WCon{True{}, +r} Tr.Trie.node{lo, +hi}:
      Equal.trans(Maybe<&2, V>,
        Tr.Trie.get_w(V, 1n+p, WCon{True{}, r}, Tr.Trie.node_prune(V, lo, Tr.Trie.del_w(V, p, r, hi))),
        Tr.Trie.get_w(V, p, r, Tr.Trie.del_w(V, p, r, hi)),
        None{},
        TP.get_prune_hi(V, p, r, lo, Tr.Trie.del_w(V, p, r, hi)),
        TP.get_after_del_w(V, p, r, hi))

def TP.trie_get_after_del(-V: Data, k: U32, t: Tr.Trie<V>) ->
  {Tr.Trie.get(V, k, Tr.Trie.del(V, k, t)) == None{} : Maybe<&2, V>}:
  match k:
    case U32{w}:
      TP.get_after_del_w(V, 32n, w, t)

def TP.del_frame_w(-V: Data, n: Nat, w1: Word(n), w2: Word(n), t: Tr.Trie<V>,
  neq: {w1 != w2 : Word(n)}) ->
  {Tr.Trie.get_w(V, n, w2, Tr.Trie.del_w(V, n, w1, t)) == Tr.Trie.get_w(V, n, w2, t) : Maybe<&2, V>}:
  match n w1 w2 t:
    case 0n WNil{} WNil{} _:
      Empty.absurd({Tr.Trie.get_w(V, 0n, WNil{}, Tr.Trie.del_w(V, 0n, WNil{}, t)) == Tr.Trie.get_w(V, 0n, WNil{}, t) : Maybe<&2, V>}, neq({==}))
    case 1n+(+p) WCon{False{}, +r1} WCon{False{}, +r2} Tr.Trie.empty{}: {==}
    case 1n+(+p) WCon{False{}, +r1} WCon{True{}, +r2} Tr.Trie.empty{}: {==}
    case 1n+(+p) WCon{True{}, +r1} WCon{False{}, +r2} Tr.Trie.empty{}: {==}
    case 1n+(+p) WCon{True{}, +r1} WCon{True{}, +r2} Tr.Trie.empty{}: {==}
    case 1n+(+p) WCon{False{}, +r1} WCon{False{}, +r2} Tr.Trie.leaf{_}: {==}
    case 1n+(+p) WCon{False{}, +r1} WCon{True{}, +r2} Tr.Trie.leaf{_}: {==}
    case 1n+(+p) WCon{True{}, +r1} WCon{False{}, +r2} Tr.Trie.leaf{_}: {==}
    case 1n+(+p) WCon{True{}, +r1} WCon{True{}, +r2} Tr.Trie.leaf{_}: {==}
    case 1n+(+p) WCon{False{}, r1} WCon{False{}, +r2} Tr.Trie.node{+lo, hi}:
      Equal.trans(Maybe<&2, V>,
        Tr.Trie.get_w(V, 1n+p, WCon{False{}, r2}, Tr.Trie.node_prune(V, Tr.Trie.del_w(V, p, r1, lo), hi)),
        Tr.Trie.get_w(V, p, r2, Tr.Trie.del_w(V, p, r1, lo)),
        Tr.Trie.get_w(V, p, r2, lo),
        TP.get_prune_lo(V, p, r2, Tr.Trie.del_w(V, p, r1, lo), hi),
        TP.del_frame_w(V, p, r1, r2, lo, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{False{}, x}, r1, r2, eq))))
    case 1n+(+p) WCon{False{}, r1} WCon{True{}, +r2} Tr.Trie.node{lo, hi}:
      TP.get_prune_hi(V, p, r2, Tr.Trie.del_w(V, p, r1, lo), hi)
    case 1n+(+p) WCon{True{}, r1} WCon{False{}, +r2} Tr.Trie.node{lo, hi}:
      TP.get_prune_lo(V, p, r2, lo, Tr.Trie.del_w(V, p, r1, hi))
    case 1n+(+p) WCon{True{}, r1} WCon{True{}, +r2} Tr.Trie.node{lo, +hi}:
      Equal.trans(Maybe<&2, V>,
        Tr.Trie.get_w(V, 1n+p, WCon{True{}, r2}, Tr.Trie.node_prune(V, lo, Tr.Trie.del_w(V, p, r1, hi))),
        Tr.Trie.get_w(V, p, r2, Tr.Trie.del_w(V, p, r1, hi)),
        Tr.Trie.get_w(V, p, r2, hi),
        TP.get_prune_hi(V, p, r2, lo, Tr.Trie.del_w(V, p, r1, hi)),
        TP.del_frame_w(V, p, r1, r2, hi, eq => neq(Equal.cong(Word(p), Word(1n+p), x => WCon{True{}, x}, r1, r2, eq))))

def TP.trie_del_frame(-V: Data, k1: U32, k2: U32, t: Tr.Trie<V>, neq: {k1 != k2 : U32}) ->
  {Tr.Trie.get(V, k2, Tr.Trie.del(V, k1, t)) == Tr.Trie.get(V, k2, t) : Maybe<&2, V>}:
  match k1 k2:
    case U32{w1} U32{w2}:
      TP.del_frame_w(V, 32n, w1, w2, t, eq => neq(Equal.cong(Word(32n), U32, x => U32{x}, w1, w2, eq)))
