import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Compiler/shared/wasm/kit.bend as K
import ../solver_spec.bend as Sp

# Every value of a trie
# =====================

def And.l(-A: Data, -B: Data, x: Sp.And<A, B>) -> A:
  match x:
    case Sp.And{a, _}:
      a

def And.r(-A: Data, -B: Data, x: Sp.And<A, B>) -> B:
  match x:
    case Sp.And{_, b}:
      b

def Every(-A: Data, t: Nm.Trie<A>, -P: A -> Data) -> Data:
  Sp.Trie.Every(A, t, P)

def put_if(-A: Data, has: Bool, zero: Bool, -h: U32, -k: List<&2, Word(8n)>, -v: Maybe<&2, A>, -x: A, -lo: Nm.Trie<A>, -hi: Nm.Trie<A>, -l: Nm.Trie<A>, -r: Nm.Trie<A>, -P: A -> Data,
  ev: Sp.Maybe.Every(A, v, P), px: P(x), +elo: Every(A, lo, P), +ehi: Every(A, hi, P), el: Every(A, l, P), er: Every(A, r, P)) ->
  Every(A, Nm.Put.if(A, has, zero, u => Nm.Trie.node{h, k, Some{x}, lo, hi}, u => Nm.Trie.node{h, k, v, l, hi}, u => Nm.Trie.node{h, k, v, lo, r}), P):
  match has zero:
    case True{} _:
      Sp.And{px, Sp.And{elo, ehi}}
    case False{} True{}:
      Sp.And{ev, Sp.And{el, ehi}}
    case False{} False{}:
      Sp.And{ev, Sp.And{elo, er}}

def put(-A: Data, t: Nm.Trie<A>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +x: A, -P: A -> Data, +px: P(x), e: Every(A, t, P)) -> Every(A, Nm.Trie.put(A, t, b, h, k, Some{x}), P):
  match t e:
    case Nm.Trie.empty{} _:
      Sp.And{px, Sp.And{Unit{}, Unit{}}}
    case Nm.Trie.node{+i, +j, v, +lo, +hi} Sp.And{ev, Sp.And{+elo, +ehi}}:
      put_if(A, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), i, j, v, x, lo, hi, Nm.Trie.put(A, lo, U32.shr(b), h, k, Some{x}), Nm.Trie.put(A, hi, U32.shr(b), h, k, Some{x}), P,
        ev, px, elo, ehi, put(A, lo, U32.shr(b), h, k, x, P, px, elo), put(A, hi, U32.shr(b), h, k, x, P, px, ehi))

def set(-A: Data, +k: List<&2, Word(8n)>, +x: A, t: Nm.Trie<A>, -P: A -> Data, px: P(x), e: Every(A, t, P)) -> Every(A, Nm.Trie.set(A, k, Some{x}, t), P):
  put(A, t, Nm.Name.hash(k), Nm.Name.hash(k), k, x, P, px, e)

def find_if(-A: Data, has: Bool, zero: Bool, -v: Maybe<&2, A>, -l: Maybe<&2, A>, -r: Maybe<&2, A>, -P: A -> Data, ev: Sp.Maybe.Every(A, v, P), el: Sp.Maybe.Every(A, l, P), er: Sp.Maybe.Every(A, r, P)) ->
  Sp.Maybe.Every(A, Nm.Find.if(A, has, zero, v, u => l, u => r), P):
  match has zero:
    case True{} _:
      ev
    case False{} True{}:
      el
    case False{} False{}:
      er

def find(-A: Data, t: Nm.Trie<A>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, -P: A -> Data, e: Every(A, t, P)) -> Sp.Maybe.Every(A, Nm.Trie.find(A, t, b, h, k), P):
  match t e:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{+i, +j, v, lo, hi} Sp.And{ev, Sp.And{elo, ehi}}:
      find_if(A, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), v, Nm.Trie.find(A, lo, U32.shr(b), h, k), Nm.Trie.find(A, hi, U32.shr(b), h, k), P,
        ev, find(A, lo, U32.shr(b), h, k, P, elo), find(A, hi, U32.shr(b), h, k, P, ehi))

def get(-A: Data, +k: List<&2, Word(8n)>, +t: Nm.Trie<A>, -P: A -> Data, e: Every(A, t, P)) -> Sp.Maybe.Every(A, Nm.Trie.get(A, k, t), P):
  Np.to.get(A, m => Sp.Maybe.Every(A, m, P), k, t, find(A, t, Nm.Name.hash(k), Nm.Name.hash(k), k, P, e))
