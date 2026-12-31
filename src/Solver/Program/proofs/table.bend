import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/bittree.bend as BtP
import ../reader.bend as J
import ../../../Shared/proofs/nums.bend as Nu

# The table of ../reader.bend
# ===========================
#
# Direct specialization of Shared/proofs/bittree.bend for Table.

def get_same(i: U32, +x: Bk.Item, +t: J.Table()) -> {J.Table.get(i, J.Table.put(i, x, t)) == x : Bk.Item}:
  match i:
    case U32{w}:
      BtP.get_or.set(~Bk.Item, ~Bk.Item.nat{0n}, Nu.n32(), w, x, t)

def get_other(i: U32, j: U32, +x: Bk.Item, +t: J.Table(), h: {U32.is_eq(j, i) == False{} : Bool}) ->
  {J.Table.get(j, J.Table.put(i, x, t)) == J.Table.get(j, t) : Bk.Item}:
  match i j:
    case U32{wi} U32{wj}:
      BtP.get_or.other(~Bk.Item, ~Bk.Item.nat{0n}, Nu.n32(), wj, wi, x, t, h)
