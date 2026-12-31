# The table of a row of cells
# ===========================
#
# The table is the row, set cell by cell. A change of one cell gives the table of the changed row, and the measure of the table
# is the sum over the row.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Compiler/Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../relocate.bend as Rl
import ./edit.bend as J
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S
import ./pieces.bend as P
import ./slot_sets.bend as Ss
import ./slot_sums.bend as Su

def Tab(cs: R.Cells(), t: Rl.Table()) -> Rl.Table():
  match cs:
    case Nil{}:
      t
    case Con{+c, rest}:
      Tab(rest, Rl.Table.set.u32(t, U32.from_nat(R.Index(c)), c))

def tab.app(as: R.Cells(), +bs: R.Cells(), +t: Rl.Table()) -> {Tab(K.app(Rl.Cell, as, bs), t) == Tab(bs, Tab(as, t)) : Rl.Table()}:
  match as:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      tab.app(rest, bs, Rl.Table.set.u32(t, U32.from_nat(R.Index(c)), c))

# the index of the first cell of a row is no larger than its end
def first.le(+c: Rl.Cell, +rest: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(Con{c, rest}, i, n)) -> {Nat.is_le(Nat.add(R.Pieces(c), i), n) == True{} : Bool}:
  Sa.row.le(rest, Nat.add(R.Pieces(c), i), n, R.row.rest(c, rest, i, n, r))

def pieces.pos(+c: Rl.Cell, +rest: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(Con{c, rest}, i, n)) -> {Nat.is_lt(i, Nat.add(R.Pieces(c), i)) == True{} : Bool}:
  Sa.lt.add.if(R.Pieces(c), i, K.lt.le.lt(0n, R.Least(c), R.Pieces(c), Sa.least.pos(c), R.row.least(c, rest, i, n, r)))

# a cell j before the row is not one of the row
def tab.past(bs: R.Cells(), +j: Nat, +x: Rl.Cell, +i: Nat, +n: Nat, +small: P.Small(n), +t: Rl.Table(), +r: R.Row(bs, i, n), +lt: {Nat.is_lt(j, i) == True{} : Bool}) ->
  {Rl.Table.set.u32(Tab(bs, t), U32.from_nat(j), x) == Tab(bs, Rl.Table.set.u32(t, U32.from_nat(j), x)) : Rl.Table()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +i1 = Nat.add(R.Pieces(c), i)
      +k = U32.from_nat(R.Index(c))
      +t1 = Rl.Table.set.u32(t, k, c)
      +le = Sa.row.le(Con{c, rest}, i, n, r)
      Equal.trans(Rl.Table(), Rl.Table.set.u32(Tab(rest, t1), U32.from_nat(j), x), Tab(rest, Rl.Table.set.u32(t1, U32.from_nat(j), x)), Tab(rest, Rl.Table.set.u32(Rl.Table.set.u32(t, U32.from_nat(j), x), k, c)),
        tab.past(rest, j, x, i1, n, small, t1, R.row.rest(c, rest, i, n, r), K.lt.le.lt(j, i, i1, lt, K.le.right(R.Pieces(c), i))),
        Equal.cong(Rl.Table(), Rl.Table(), u => Tab(rest, u), Rl.Table.set.u32(t1, U32.from_nat(j), x), Rl.Table.set.u32(Rl.Table.set.u32(t, U32.from_nat(j), x), k, c),
          Ss.cell.swap(U32.from_nat(j), k, x, c, t, (%Equal.sym(Nat, R.Index(c), i, R.row.index(c, rest, i, n, r)) : {U32.is_eq(U32.from_nat(j), U32.from_nat(_)) == False{} : Bool}; S.index.ne(j, i, n, small, lt, le)))))

# the row with the cell c between as and bs
def Mid(as: R.Cells(), c: Rl.Cell, bs: R.Cells()) -> R.Cells():
  K.app(Rl.Cell, as, Con{c, bs})

# the rows on both sides of a cell
def row.split(as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +i: Nat, +n: Nat, +r: R.Row(Mid(as, c, bs), i, n)) -> K.P2(R.Row(as, i, R.Index(c)), R.Row(Con{c, bs}, R.Index(c), n)):
  match as:
    case Nil{}:
      +e = R.row.index(c, bs, i, n, r)
      (Equal.sym(Nat, R.Index(c), i, e), (%Equal.sym(Nat, R.Index(c), i, e) : R.Row(Con{c, bs}, _, n); r))
    case Con{+a, +rest}:
      +more = R.row.rest(a, Mid(rest, c, bs), i, n, r)
      +ih = row.split(rest, c, bs, Nat.add(R.Pieces(a), i), n, more)
      ((R.row.index(a, Mid(rest, c, bs), i, n, r), (R.row.least(a, Mid(rest, c, bs), i, n, r), K.p2.fst(R.Row(rest, Nat.add(R.Pieces(a), i), R.Index(c)), R.Row(Con{c, bs}, R.Index(c), n), ih))),
        K.p2.snd(R.Row(rest, Nat.add(R.Pieces(a), i), R.Index(c)), R.Row(Con{c, bs}, R.Index(c), n), ih))

# FACT: a new cell in the place of c gives the table of the new row
def tab.put(+as: R.Cells(), +c: Rl.Cell, +x: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Mid(as, c, bs), 0n, n), +e: {R.Index(x) == R.Index(c) : Nat}) ->
  {Rl.Table.set.u32(Tab(Mid(as, c, bs), Bt.MonTree.none{}), U32.from_nat(R.Index(c)), x) == Tab(Mid(as, x, bs), Bt.MonTree.none{}) : Rl.Table()}:
  +t = Tab(as, Bt.MonTree.none{})
  +j = R.Index(c)
  +k = U32.from_nat(j)
  +right = K.p2.snd(R.Row(as, 0n, j), R.Row(Con{c, bs}, j, n), row.split(as, c, bs, 0n, n, r))
  %Equal.sym(Rl.Table(), Tab(Mid(as, c, bs), Bt.MonTree.none{}), Tab(Con{c, bs}, t), tab.app(as, Con{c, bs}, Bt.MonTree.none{})) : {Rl.Table.set.u32(_, k, x) == Tab(Mid(as, x, bs), Bt.MonTree.none{}) : Rl.Table()}
  %Equal.sym(Rl.Table(), Tab(Mid(as, x, bs), Bt.MonTree.none{}), Tab(Con{x, bs}, t), tab.app(as, Con{x, bs}, Bt.MonTree.none{})) : {Rl.Table.set.u32(Tab(Con{c, bs}, t), k, x) == _ : Rl.Table()}
  %Equal.sym(Nat, R.Index(x), j, e) : {Rl.Table.set.u32(Tab(bs, Rl.Table.set.u32(t, k, c)), k, x) == Tab(bs, Rl.Table.set.u32(t, U32.from_nat(_), x)) : Rl.Table()}
  Equal.trans(Rl.Table(), Rl.Table.set.u32(Tab(bs, Rl.Table.set.u32(t, k, c)), k, x), Tab(bs, Rl.Table.set.u32(Rl.Table.set.u32(t, k, c), k, x)), Tab(bs, Rl.Table.set.u32(t, k, x)),
    tab.past(bs, j, x, Nat.add(R.Pieces(c), j), n, small, Rl.Table.set.u32(t, k, c), R.row.rest(c, bs, j, n, right), pieces.pos(c, bs, j, n, right)),
    Equal.cong(Rl.Table(), Rl.Table(), u => Tab(bs, u), Rl.Table.set.u32(Rl.Table.set.u32(t, k, c), k, x), Rl.Table.set.u32(t, k, x), Ss.cell.twice(k, x, c, t)))

# One cell
# --------

def get.set(k: U32, +c: Rl.Cell, +t: Rl.Table()) -> {Rl.Table.get.u32(Rl.Table.set.u32(t, k, c), k) == Some{c} : Maybe<&2, Rl.Cell>}:
  match k:
    case U32{+w}:
      Btp.mon.get.set(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, 32n, w, c, t)

def get.other(i: U32, j: U32, +c: Rl.Cell, +t: Rl.Table(), ne: {U32.is_eq(i, j) == False{} : Bool}) -> {Rl.Table.get.u32(Rl.Table.set.u32(t, j, c), i) == Rl.Table.get.u32(t, i) : Maybe<&2, Rl.Cell>}:
  match i j:
    case U32{+a} U32{+b}:
      Btp.mon.get.other(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, 32n, a, b, c, t, ne)

def tab.other(bs: R.Cells(), +j: Nat, +i: Nat, +n: Nat, +small: P.Small(n), +t: Rl.Table(), +r: R.Row(bs, i, n), +lt: {Nat.is_lt(j, i) == True{} : Bool}) ->
  {Rl.Table.get.u32(Tab(bs, t), U32.from_nat(j)) == Rl.Table.get.u32(t, U32.from_nat(j)) : Maybe<&2, Rl.Cell>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +i1 = Nat.add(R.Pieces(c), i)
      +k = U32.from_nat(R.Index(c))
      +t1 = Rl.Table.set.u32(t, k, c)
      Equal.trans(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(Tab(rest, t1), U32.from_nat(j)), Rl.Table.get.u32(t1, U32.from_nat(j)), Rl.Table.get.u32(t, U32.from_nat(j)),
        tab.other(rest, j, i1, n, small, t1, R.row.rest(c, rest, i, n, r), K.lt.le.lt(j, i, i1, lt, K.le.right(R.Pieces(c), i))),
        get.other(U32.from_nat(j), k, c, t, (%Equal.sym(Nat, R.Index(c), i, R.row.index(c, rest, i, n, r)) : {U32.is_eq(U32.from_nat(j), U32.from_nat(_)) == False{} : Bool};
          S.index.ne(j, i, n, small, lt, Sa.row.le(Con{c, rest}, i, n, r)))))

# FACT: the table finds each cell of the row by its index
def tab.get(+as: R.Cells(), +c: Rl.Cell, +bs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(Mid(as, c, bs), 0n, n)) ->
  {Rl.Table.get.u32(Tab(Mid(as, c, bs), Bt.MonTree.none{}), U32.from_nat(R.Index(c))) == Some{c} : Maybe<&2, Rl.Cell>}:
  +t = Tab(as, Bt.MonTree.none{})
  +j = R.Index(c)
  +k = U32.from_nat(j)
  +right = K.p2.snd(R.Row(as, 0n, j), R.Row(Con{c, bs}, j, n), row.split(as, c, bs, 0n, n, r))
  %Equal.sym(Rl.Table(), Tab(Mid(as, c, bs), Bt.MonTree.none{}), Tab(Con{c, bs}, t), tab.app(as, Con{c, bs}, Bt.MonTree.none{})) : {Rl.Table.get.u32(_, k) == Some{c} : Maybe<&2, Rl.Cell>}
  Equal.trans(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(Tab(bs, Rl.Table.set.u32(t, k, c)), k), Rl.Table.get.u32(Rl.Table.set.u32(t, k, c), k), Some{c},
    tab.other(bs, j, Nat.add(R.Pieces(c), j), n, small, Rl.Table.set.u32(t, k, c), R.row.rest(c, bs, j, n, right), pieces.pos(c, bs, j, n, right)), get.set(k, c, t))

# What the table finds
# --------------------

# the cell c is in the row cs
type In<-c: Rl.Cell, -cs: R.Cells()> is Data:
  In{as: R.Cells(), bs: R.Cells(), at: {cs == Mid(as, c, bs) : R.Cells()}}

def in.next(-c: Rl.Cell, -cs: R.Cells(), +a: Rl.Cell, h: In<c, cs>) -> In<c, Con{a, cs}>:
  match h:
    case In{+as, +bs, e}:
      In{Con{a, as}, bs, Equal.cong(R.Cells(), R.Cells(), l => Con{a, l}, cs, Mid(as, c, bs), e)}

# what a table that was set has under k
def InOr(b: Bool, -c: Rl.Cell, -cs: R.Cells(), -m: Maybe<&2, Rl.Cell>) -> Data:
  match b:
    case True{}:
      In<c, cs>
    case False{}:
      {m == Some{c} : Maybe<&2, Rl.Cell>}

type From<-c: Rl.Cell, -cs: R.Cells(), -m: Maybe<&2, Rl.Cell>> is Data:
  From{b: Bool, h: InOr(b, c, cs, m)}

def set.from(b: Bool, +k: U32, +j: U32, +a: Rl.Cell, +c: Rl.Cell, +rest: R.Cells(), +t: Rl.Table(), +eb: {U32.is_eq(k, j) == b : Bool}, +e: {Rl.Table.get.u32(Rl.Table.set.u32(t, j, a), k) == Some{c} : Maybe<&2, Rl.Cell>}) ->
  From<c, Con{a, rest}, Rl.Table.get.u32(t, k)>:
  match b:
    case True{}:
      +same : {Some{a} == Some{c} : Maybe<&2, Rl.Cell>} = (%e : {Some{a} == _ : Maybe<&2, Rl.Cell>}; (%Equal.sym(U32, k, j, U.u32.eq(k, j, eb)) : {Some{a} == Rl.Table.get.u32(Rl.Table.set.u32(t, j, a), _) : Maybe<&2, Rl.Cell>};
        Equal.sym(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(Rl.Table.set.u32(t, j, a), j), Some{a}, get.set(j, a, t))))
      From{True{}, In{Nil{}, rest, (%K.some.inj(Rl.Cell, a, c, same) : {Con{a, rest} == Con{_, rest} : R.Cells()}; {==})}}
    case False{}:
      From{False{}, Equal.trans(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(t, k), Rl.Table.get.u32(Rl.Table.set.u32(t, j, a), k), Some{c},
        Equal.sym(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(Rl.Table.set.u32(t, j, a), k), Rl.Table.get.u32(t, k), get.other(k, j, a, t, eb)), e)}

def from.next(+k: U32, +a: Rl.Cell, +c: Rl.Cell, +rest: R.Cells(), +t: Rl.Table(), h: From<c, rest, Rl.Table.get.u32(Rl.Table.set.u32(t, U32.from_nat(R.Index(a)), a), k)>) -> From<c, Con{a, rest}, Rl.Table.get.u32(t, k)>:
  match h:
    case From{True{}, i}:
      From{True{}, in.next(c, rest, a, i)}
    case From{False{}, e}:
      +j = U32.from_nat(R.Index(a))
      set.from(U32.is_eq(k, j), k, j, a, c, rest, t, {==}, e)

def tab.from(cs: R.Cells(), +t: Rl.Table(), +k: U32, +c: Rl.Cell, +e: {Rl.Table.get.u32(Tab(cs, t), k) == Some{c} : Maybe<&2, Rl.Cell>}) -> From<c, cs, Rl.Table.get.u32(t, k)>:
  match cs:
    case Nil{}:
      From{False{}, e}
    case Con{+a, +rest}:
      from.next(k, a, c, rest, t, tab.from(rest, Rl.Table.set.u32(t, U32.from_nat(R.Index(a)), a), k, c, e))

def none.get(k: U32) -> {Rl.Table.get.u32(Bt.MonTree.none{}, k) == None{} : Maybe<&2, Rl.Cell>}:
  match k:
    case U32{+w}:
      Btp.mon.get.none(Rl.Size, Rl.Cell, 32n, w)

def from.in(+c: Rl.Cell, +cs: R.Cells(), +k: U32, h: From<c, cs, Rl.Table.get.u32(Bt.MonTree.none{}, k)>) -> In<c, cs>:
  match h:
    case From{True{}, i}:
      i
    case From{False{}, e}:
      K.none.some(Rl.Cell, In<c, cs>, c, (%none.get(k) : {_ == Some{c} : Maybe<&2, Rl.Cell>}; e))

# FACT: what the table has is a cell of the row
def tab.in(+cs: R.Cells(), +k: U32, +c: Rl.Cell, +e: {Rl.Table.get.u32(Tab(cs, Bt.MonTree.none{}), k) == Some{c} : Maybe<&2, Rl.Cell>}) -> In<c, cs>:
  from.in(c, cs, k, tab.from(cs, Bt.MonTree.none{}, k, c, e))
