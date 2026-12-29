import Base
import ../tree.bend as Tr
import ../set.bend as Se
import ./tree.bend as Tp

# Laws of Shared/set.bend
# =======================
#
# Directly instantiated from Shared/proofs/tree.bend at A = Bool, z = False.

def has.empty(+k: U32) -> {Se.Keys.has(Se.Keys.empty(), k) == False{} : Bool}:
  {==}

def has.add.same(+s: Se.Keys(), +k: U32) -> {Se.Keys.has(Se.Keys.add(s, k), k) == True{} : Bool}:
  Tp.tree.same(~Bool, ~False{}, s, k, True{})

def has.add.other(+s: Se.Keys(), +j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Se.Keys.has(Se.Keys.add(s, j), k) == Se.Keys.has(s, k) : Bool}:
  Tp.tree.other(~Bool, ~False{}, s, j, k, True{}, h)

def has.del.same(+s: Se.Keys(), +k: U32) -> {Se.Keys.has(Se.Keys.del(s, k), k) == False{} : Bool}:
  Tp.tree.same(~Bool, ~False{}, s, k, False{})

def has.del.other(+s: Se.Keys(), +j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Se.Keys.has(Se.Keys.del(s, j), k) == Se.Keys.has(s, k) : Bool}:
  Tp.tree.other(~Bool, ~False{}, s, j, k, False{}, h)

def add.again(+s: Se.Keys(), +k: U32) -> {Se.Keys.add(Se.Keys.add(s, k), k) == Se.Keys.add(s, k) : Se.Keys()}:
  Tp.tree.again(~Bool, ~False{}, s, k, True{}, True{})

def add.swap(+s: Se.Keys(), +j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) ->
  {Se.Keys.add(Se.Keys.add(s, j), k) == Se.Keys.add(Se.Keys.add(s, k), j) : Se.Keys()}:
  Tp.tree.swap(~Bool, ~False{}, s, j, k, True{}, True{}, h)
