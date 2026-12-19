import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../Index/spec.bend as IS
import ../State/impl.bend as S
import ../Names/impl.bend as P
import ./impl.bend as H

law read_after_edits:
  for +source: List<&2, Bk.Def>
  for +end: U32
  for +pool: P.Pool
  for +key: List<&2, Word(8n)>
  for +id: U32
  for +ds: List<&2, Bk.Def>
  for +edits: List<&2, S.Edit>
  for +built: {P.Pool.from(source, end) == Some{pool} : Maybe<P.Pool>}
  for +hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>}
  {H.Snapshot.read(H.Snapshot.batch(edits, H.Snapshot.from(pool, ds)), H.Handle.from(id)) ==
    El.Book.get(IS.edited(edits, ds), key) : Maybe<Bk.Def>}

