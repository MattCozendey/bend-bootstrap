import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as El
import ../Index/spec.bend as IS
import ../Index/impl.bend as I
import ../Dense/impl.bend as H
import ../State/impl.bend as S
import ../Names/impl.bend as P
import ./impl.bend as O

# Even a partial reduction preserves the complete Book, including the
# order of hidden definitions which can reappear after a later deletion.
law publication:
  for +fuel: Nat
  for +ds: List<&2, Bk.Def>
  for +es: List<&2, S.Edit>
  {IS.edited(O.reduce(fuel, es), ds) == IS.edited(es, ds) : List<&2, Bk.Def>}

law lookup:
  for +fuel: Nat
  for +ds: List<&2, Bk.Def>
  for +es: List<&2, S.Edit>
  for +key: List<&2, Word(8n)>
  {I.Index.get(O.batch(fuel, es, I.Index.from(ds)), key) ==
    El.Book.get(IS.edited(es, ds), key) : Maybe<Bk.Def>}

law prepared:
  for +fuel: Nat
  for +source: List<&2, Bk.Def>
  for +end: U32
  for +pool: P.Pool
  for +key: List<&2, Word(8n)>
  for +id: U32
  for +ds: List<&2, Bk.Def>
  for +es: List<&2, S.Edit>
  for +built: {P.Pool.from(source, end) == Some{pool} : Maybe<P.Pool>}
  for +hit: {P.Pool.id(pool, key) == Some{id} : Maybe<&2, U32>}
  {H.Snapshot.read(O.dense(fuel, es, H.Snapshot.from(pool, ds)), H.Handle.from(id)) ==
    El.Book.get(IS.edited(es, ds), key) : Maybe<Bk.Def>}

# One pass with a unit per edit reaches a fixed point. Running the
# reducer again cannot change the output, even under a different budget.
law fixed:
  for +es: List<&2, S.Edit>
  for +extra: Nat
  for +again: Nat
  {O.reduce(again, O.reduce(Nat.add(List.length(&2, S.Edit, es), extra), es)) ==
    O.reduce(Nat.add(List.length(&2, S.Edit, es), extra), es) : List<&2, S.Edit>}
