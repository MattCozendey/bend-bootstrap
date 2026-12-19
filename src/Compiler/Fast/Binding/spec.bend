import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../State/impl.bend as S
import ../Names/impl.bend as P
import ./impl.bend as B

# The dictionary can come from a different Book. Missing targets may appear,
# visible ones may disappear, and a shadowed occurrence may become visible.
law read_snapshot:
  for +source: List<&2, Bk.Def>
  for +end: U32
  for +pool: P.Pool
  for +key: List<&2, Word(8n)>
  for +id: U32
  for +ds: List<&2, Bk.Def>
  for +edits: List<&2, S.Edit>
  for +built: {P.Pool.from(source, end) == Some{pool} : Maybe<P.Pool>}
  for +hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>}
  {B.Binding.read(B.Binding.prepare(pool, id, I.Index.batch(edits, I.Index.from(ds)))) ==
    El.Book.get(IS.edited(edits, ds), key) : Maybe<Bk.Def>}

law refresh_snapshot:
  for +old: I.Index
  for +new: I.Index
  for +pool: P.Pool
  for +id: U32
  {B.Binding.refresh(B.Binding.prepare(pool, id, old), new) ==
    B.Binding.prepare(pool, id, new) : Maybe<&2, B.Binding>}
