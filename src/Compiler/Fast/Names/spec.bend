import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../../../Wasm/impl.bend as Wa
import ../../Machine/impl.bend as M
import ../Slots/impl.bend as S
import ../Index/directory.bend as D
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../State/impl.bend as St
import ./impl.bend as P

# A repeat costs no slot, even when the column is full.
law reuse_id:
  for +p: P.Pool
  for +k: List<&2, Word(8n)>
  for +id: U32
  for +hit: {P.Pool.id(p, k) == Some{id} : Maybe<&2, U32>}
  {P.Pool.intern(p, k) == Some{P.Interned{id, p}} : Maybe<P.Interned>}

def resolves(+p: P.Pool, +id: U32, +k: List<&2, Word(8n)>) -> Type:
  {P.Pool.id(p, k) == Some{id} : Maybe<&2, U32>} &
  {P.Pool.resolve(p, id) == Some{P.Cached{D.hash(k), k}} : Maybe<P.Cached>}

def retained(r: Maybe<P.Pool>, id: U32, k: List<&2, Word(8n)>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{p}:
      resolves(p, id, k)

def issued(r: Maybe<P.Interned>, +id: U32, +k: List<&2, Word(8n)>, more: List<&2, Bk.Def>) -> Type:
  match r:
    case None{}:
      Empty
    case Some{P.Interned{i, +p}}:
      {i == id : U32} & (resolves(p, id, k) & retained(P.seed(more, Some{p}), id, k))

# With room, a new spelling receives the next ID. It round-trips immediately
# and after every successful extension, including duplicates and collisions.
law stable_id:
  for +d: Nat
  for +t: M.Img.Trie
  for +base: U32
  for +end: U32
  for +n: U32
  for +m: Wa.Wasm.Bytes
  for +k: List<&2, Word(8n)>
  for +more: List<&2, Bk.Def>
  for +ordered: {U32.is_le(base, end) == True{} : Bool}
  for +room: {U32.is_lt(n, S.capacity(base, end)) == True{} : Bool}
  for +miss: {P.find(d, t, D.hash(k), k) == None{} : Maybe<&2, U32>}
  issued(P.Pool.intern(P.Pool{d, t, S.Slots{base, n, S.capacity(base, end), m}}, k), n, k, more)

# A resolved ID remains usable on a new snapshot, even after the winner changes.
law get_after_edits:
  for +p: P.Pool
  for +id: U32
  for +k: List<&2, Word(8n)>
  for +ds: List<&2, Bk.Def>
  for +es: List<&2, St.Edit>
  for +resolved: {P.Pool.resolve(p, id) == Some{P.Cached{D.hash(k), k}} : Maybe<P.Cached>}
  {P.Pool.get(p, id, I.Index.batch(es, I.Index.from(ds))) ==
    El.Book.get(IS.edited(es, ds), k) : Maybe<Bk.Def>}
