import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/proofs/kit.bend as K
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

def put(-A: Data, t: Nm.Trie<A>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +x: A, -P: A -> Data, +px: P(x), e: Every(A, t, P)) -> Every(A, Nm.Trie.put(A, t, b, h, k, Some{x}), P):
  match t e:
    case Nm.Trie.empty{} _:
      Sp.And{px, Sp.And{Unit{}, Unit{}}}
    case Nm.Trie.node{+i, +j, v, +lo, +hi} Sp.And{ev, Sp.And{+elo, +ehi}}:
      {\{True: _ => Sp.And{px, Sp.And{elo, ehi}}; \{False: \{True: Sp.And{ev, Sp.And{put(A, lo, U32.shr(b), h, k, x, P, px, elo), ehi}}; \{False: Sp.And{ev, Sp.And{elo, put(A, hi, U32.shr(b), h, k, x, P, px, ehi)}}; \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> Every(A, Nm.Put.if(A, has2, zero2, u => Nm.Trie.node{i, j, Some{x}, lo, hi}, u => Nm.Trie.node{i, j, v, Nm.Trie.put(A, lo, U32.shr(b), h, k, Some{x}), hi}, u => Nm.Trie.node{i, j, v, lo, Nm.Trie.put(A, hi, U32.shr(b), h, k, Some{x})}), P)}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b))

def set(-A: Data, +k: List<&2, Word(8n)>, +x: A, t: Nm.Trie<A>, -P: A -> Data, px: P(x), e: Every(A, t, P)) -> Every(A, Nm.Trie.set(A, k, Some{x}, t), P):
  put(A, t, Nm.Name.hash(k), Nm.Name.hash(k), k, x, P, px, e)

def find(-A: Data, t: Nm.Trie<A>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, -P: A -> Data, e: Every(A, t, P)) -> Sp.Maybe.Every(A, Nm.Trie.find(A, t, b, h, k), P):
  match t e:
    case Nm.Trie.empty{} _:
      Unit{}
    case Nm.Trie.node{+i, +j, v, lo, hi} Sp.And{ev, Sp.And{elo, ehi}}:
      {\{True: _ => ev; \{False: \{True: find(A, lo, U32.shr(b), h, k, P, elo); \{False: find(A, hi, U32.shr(b), h, k, P, ehi); \{}}}; \{}}} : @has2: Bool -> @zero2: Bool -> Sp.Maybe.Every(A, Nm.Find.if(A, has2, zero2, v, u => Nm.Trie.find(A, lo, U32.shr(b), h, k), u => Nm.Trie.find(A, hi, U32.shr(b), h, k)), P)}(Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b))

def get(-A: Data, +k: List<&2, Word(8n)>, +t: Nm.Trie<A>, -P: A -> Data, e: Every(A, t, P)) -> Sp.Maybe.Every(A, Nm.Trie.get(A, k, t), P):
  Np.to.get(A, m => Sp.Maybe.Every(A, m, P), k, t, find(A, t, Nm.Name.hash(k), Nm.Name.hash(k), k, P, e))
