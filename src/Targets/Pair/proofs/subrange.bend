# Successful reads cover every contained range, including the empty suffix.
# ========================================================================

import Base
import ../Model/proofs/host.bend as S
import ../../shared/target.bend as T
import ../../../Shared/proofs/kit.bend as K

def bound(ok: Bool, xs: T.Bytes(), bs: T.Bytes(),
  good: {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, ok, _ => Some{xs}, _ => None{})(Unit{}) == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(T.Bytes(), {False{} == True{} : Bool}, bs, good)

def slice(+a: Nat, +n: Nat, +off: Nat, +size: Nat, +limit: Nat, xs: T.Bytes(), +ys: T.Bytes(), bs: T.Bytes(),
  good: {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(a, n), limit), _ => Some{xs}, _ => None{})(Unit{}) == Some{bs} : Maybe<&2, T.Bytes()>},
  fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) ->
  S.Ex(T.Bytes(), out => {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(Nat.add(a, off), size), limit),
    _ => Some{ys}, _ => None{})(Unit{}) == Some{out} : Maybe<&2, T.Bytes()>}):
  +end = Nat.add(Nat.add(a, off), size)
  +inside = {(%Equal.sym(Nat, end, Nat.add(a, Nat.add(off, size)), K.add.assoc(a, off, size)) :
    {Nat.is_le(_, Nat.add(a, n)) == True{} : Bool}; K.le.mono(a, Nat.add(off, size), n, fits))
      : {Nat.is_le(end, Nat.add(a, n)) == True{} : Bool}}
  +small = K.le.trans(end, Nat.add(a, n), limit, inside, bound(Nat.is_le(Nat.add(a, n), limit), xs, bs, good))
  (ys, (%Equal.sym(Bool, Nat.is_le(end, limit), True{}, small) :
    {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, _, _ => Some{ys}, _ => None{})(Unit{}) == Some{ys} : Maybe<&2, T.Bytes()>}; {==}))
