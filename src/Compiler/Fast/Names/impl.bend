import Base
import ../../../Book/impl.bend as Bk
import ../../../Wasm/impl.bend as Wa
import ../../Machine/impl.bend as M
import ../Index/directory.bend as D
import ../Index/impl.bend as I
import ../Slots/impl.bend as S
import ../State/impl.bend as St

# One exact spelling per distinct name. A NameId is the slot of its
# mixed hash, local to a pool and all its append-only descendants.
type Pool is Data:
  Pool{depth: Nat, names: M.Img.Trie, hashes: S.Slots}

type Interned is Data:
  Interned{id: U32, pool: Pool}

type Cached is Data:
  Cached{hash: U32, key: List<&2, Word(8n)>}

def levels(bits: Nat) -> Nat:
  match bits:
    case 0n:
      0n
    case 1n:
      1n
    case 2n+k:
      1n+levels(k)

def empty(dir: D.Directory, end: U32) -> Pool:
  match dir:
    case D.Directory{bits}:
      Pool{levels(bits), M.Img.Trie.none{}, S.Slots{0, 0, S.capacity(0, end), Wa.Wasm.Bytes.zero{}}}

def find(d: Nat, t: M.Img.Trie, h: U32, k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  M.Img.bucket.get(M.Img.trie.at(d, h, t), k)

def Pool.id(p: Pool, +k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match p:
    case Pool{d, t, _}:
      find(d, t, D.hash(k), k)

def publish(r: Maybe<S.Added>, +d: Nat, t: M.Img.Trie, h: U32, k: List<&2, Word(8n)>) -> Maybe<Interned>:
  match r:
    case None{}:
      None{}
    case Some{S.Added{+id, s}}:
      Some{Interned{id, Pool{d, M.Img.trie.put_at(d, h, t, k, id), s}}}

def reuse(prior: Maybe<&2, U32>, d: Nat, t: M.Img.Trie, s: S.Slots, +h: U32, k: List<&2, Word(8n)>) -> Maybe<Interned>:
  match prior:
    case Some{id}:
      Some{Interned{id, Pool{d, t, s}}}
    case None{}:
      publish(S.Slots.append(s, h), d, t, h, k)

def Pool.intern(p: Pool, +k: List<&2, Word(8n)>) -> Maybe<Interned>:
  match p:
    case Pool{+d, +t, s}:
      +h = D.hash(k)
      reuse(find(d, t, h, k), d, t, s, h, k)

def current(r: Maybe<Interned>) -> Maybe<Pool>:
  match r:
    case None{}:
      None{}
    case Some{Interned{_, p}}:
      Some{p}

# Carry refusal out of the loop without touching the remaining definitions.
def seed(ds: List<&2, Bk.Def>, r: Maybe<Pool>) -> Maybe<Pool>:
  match ds r:
    case _ None{}:
      None{}
    case Nil{} Some{p}:
      Some{p}
    case Con{defn, rest} Some{p}:
      seed(rest, current(Pool.intern(p, I.name(defn))))

def Pool.from(+ds: List<&2, Bk.Def>, end: U32) -> Maybe<Pool>:
  seed(ds, Some{empty(D.build(ds), end)})

def select(hit: Bool, k: List<&2, Word(8n)>, more: Unit -> Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match hit:
    case True{}:
      Some{k}
    case False{}:
      more(Unit{})

def reverse(es: List<&2, M.Img.Entry>, +id: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  match es:
    case Nil{}:
      None{}
    case Con{M.Img.Entry{k, i}, rest}:
      select(U32.is_eq(id, i), k, u => reverse(rest, id))

def cached(k: Maybe<&2, List<&2, Word(8n)>>, h: U32) -> Maybe<Cached>:
  match k:
    case None{}:
      None{}
    case Some{key}:
      Some{Cached{h, key}}

def recover(h: Maybe<&2, U32>, d: Nat, t: M.Img.Trie, id: U32) -> Maybe<Cached>:
  match h:
    case None{}:
      None{}
    case Some{+hash}:
      cached(reverse(M.Img.trie.at(d, hash, t), id), hash)

def Pool.resolve(p: Pool, +id: U32) -> Maybe<Cached>:
  match p:
    case Pool{d, t, s}:
      recover(S.Slots.get(s, id), d, t, id)

# The cached hash is independent of the current index depth. A resolved
# spelling can be reused after an edit or a rebuild, even for a prior miss.
def lookup(r: Maybe<Cached>, index: I.Index) -> Maybe<Bk.Def>:
  match r index:
    case None{} _:
      None{}
    case Some{Cached{h, k}} I.Index{D.Directory{bits}, tree}:
      St.State.find(I.at(D.path(bits, h), tree), k)

def Pool.get(p: Pool, id: U32, index: I.Index) -> Maybe<Bk.Def>:
  lookup(Pool.resolve(p, id), index)
