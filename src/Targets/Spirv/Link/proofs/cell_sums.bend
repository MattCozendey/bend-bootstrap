# The sums and the holes of the table of a row
# =============================================
#
# The table knows the words and the largest frame of its row, and finds a free cell that is large enough when there is room.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/ctrl.bend as Ct
import ../../../../Shared/proofs/bittree.bend as Btp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ../relocate.bend as Rl
import ./cell_table.bend as Ce
import ./cells_row.bend as R
import ./cells_same.bend as Sa
import ./first_slots.bend as S
import ./pieces.bend as P
import ./slot_sums.bend as Su

def Zero() -> Rl.Size:
  Rl.Size{0n, 0n, 0n, 8n}

def Sum(t: Rl.Table()) -> Rl.Size:
  Rl.Table.size(t)

def Get(d: Nat, w: Word(d), t: Rl.Table()) -> Maybe<&2, Rl.Cell>:
  Bt.MonTree.get(Rl.Size, Rl.Cell, d, w, t)

def Put(d: Nat, w: Word(d), s: Rl.Cell, t: Rl.Table()) -> Rl.Table():
  Bt.MonTree.set(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, d, w, s, t)

# a tree of the depth d, whose nodes have the sums of their sides
def Ok(t: Rl.Table(), +d: Nat) -> Data:
  match t:
    case Bt.MonTree.none{}:
      Unit
    case Bt.MonTree.leaf{_}:
      {d == 0n : Nat}
    case Bt.MonTree.node{m, +lo, +hi}:
      match d:
        case 0n:
          {False{} == True{} : Bool}
        case 1n++p:
          K.P2({m == Rl.Size.join(Sum(lo), Sum(hi)) : Rl.Size}, K.P2(Ok(lo, p), Ok(hi, p)))

# Joins
# -----

def size.eq(-a: Nat, -a1: Nat, -b: Nat, -b1: Nat, -c: Nat, -c1: Nat, -d: Nat, -d1: Nat, ea: {a == a1 : Nat}, eb: {b == b1 : Nat}, ec: {c == c1 : Nat}, ed: {d == d1 : Nat}) -> {Rl.Size{a, b, c, d} == Rl.Size{a1, b1, c1, d1} : Rl.Size}:
  %ea : {Rl.Size{a, b, c, d} == Rl.Size{_, b1, c1, d1} : Rl.Size}
  %eb : {Rl.Size{a, b, c, d} == Rl.Size{a, _, c1, d1} : Rl.Size}
  %ec : {Rl.Size{a, b, c, d} == Rl.Size{a, b, _, d1} : Rl.Size}
  %ed : {Rl.Size{a, b, c, d} == Rl.Size{a, b, c, _} : Rl.Size}
  {==}

def join.comm(a: Rl.Size, b: Rl.Size) -> {Rl.Size.join(a, b) == Rl.Size.join(b, a) : Rl.Size}:
  match a b:
    case Rl.Size{+g, +t, +l, +k} Rl.Size{+g1, +t1, +l1, +k1}:
      size.eq(Nat.max(g, g1), Nat.max(g1, g), Nat.add(t, t1), Nat.add(t1, t), Nat.add(l, l1), Nat.add(l1, l), Nat.max(k, k1), Nat.max(k1, k), Su.max.comm(g, g1), K.add.comm(t, t1), K.add.comm(l, l1), Su.max.comm(k, k1))

def add.assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c))

def join.assoc(a: Rl.Size, b: Rl.Size, c: Rl.Size) -> {Rl.Size.join(a, Rl.Size.join(b, c)) == Rl.Size.join(Rl.Size.join(a, b), c) : Rl.Size}:
  match a b c:
    case Rl.Size{+g, +t, +l, +k} Rl.Size{+g1, +t1, +l1, +k1} Rl.Size{+g2, +t2, +l2, +k2}:
      size.eq(Nat.max(g, Nat.max(g1, g2)), Nat.max(Nat.max(g, g1), g2), Nat.add(t, Nat.add(t1, t2)), Nat.add(Nat.add(t, t1), t2), Nat.add(l, Nat.add(l1, l2)), Nat.add(Nat.add(l, l1), l2),
        Nat.max(k, Nat.max(k1, k2)), Nat.max(Nat.max(k, k1), k2), Mx.max.assoc(g, g1, g2), add.assoc(t, t1, t2), add.assoc(l, l1, l2), Mx.max.assoc(k, k1, k2))

def join.zero(s: Rl.Size, e: {Nat.is_le(8n, Rl.Size.top(s)) == True{} : Bool}) -> {Rl.Size.join(Zero(), s) == s : Rl.Size}:
  match s:
    case Rl.Size{+g, +t, +l, +k}:
      size.eq(g, g, t, t, l, l, Nat.max(8n, k), k, {==}, {==}, {==}, Mx.max.less(8n, k, e))

def slot.top(s: Rl.Cell) -> {Nat.is_le(8n, Rl.Size.top(Rl.Cell.size(s))) == True{} : Bool}:
  match s:
    case Rl.Cell{_, _, _, None{}}:
      {==}
    case Rl.Cell{_, _, _, Some{Cd.Body{_, +k, _, _}}}:
      Mx.max.r(k, 8n)

# a new measure c moves past the other side
def join.last(+a: Rl.Size, +b: Rl.Size, +c: Rl.Size) -> {Rl.Size.join(Rl.Size.join(a, c), b) == Rl.Size.join(Rl.Size.join(a, b), c) : Rl.Size}:
  %join.assoc(a, c, b) : {_ == Rl.Size.join(Rl.Size.join(a, b), c) : Rl.Size}
  %join.comm(b, c) : {Rl.Size.join(a, _) == Rl.Size.join(Rl.Size.join(a, b), c) : Rl.Size}
  join.assoc(a, b, c)

# One slot more
# -------------

def ok.sum(-m: Rl.Size, -lo: Rl.Table(), -hi: Rl.Table(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> {m == Rl.Size.join(Sum(lo), Sum(hi)) : Rl.Size}:
  (x, _) = h
  x

def ok.lo(-m: Rl.Size, -lo: Rl.Table(), -hi: Rl.Table(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> Ok(lo, p):
  (_, (x, _)) = h
  x

def ok.hi(-m: Rl.Size, -lo: Rl.Table(), -hi: Rl.Table(), -p: Nat, h: Ok(Bt.MonTree.node{m, lo, hi}, 1n+p)) -> Ok(hi, p):
  (_, (_, x)) = h
  x

def succ.zero(-G: Type, -p: Nat, e: {1n+p == 0n : Nat}) -> G:
  K.ff(G, Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 1n+p, 0n, e))

def some.none(-G: Type, -s: Rl.Cell, e: {Some{s} == None{} : Maybe<&2, Rl.Cell>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, Rl.Cell>, Bool, x => Maybe.is_none(&2, Rl.Cell, x), Some{s}, None{}, e))

def ok.put(d: Nat, w: Word(d), +s: Rl.Cell, t: Rl.Table(), +h: Ok(t, d)) -> Ok(Put(d, w, s, t), d):
  match d w t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      ({==}, (ok.put(p, r, s, Bt.MonTree.none{}, Unit{}), Unit{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      ({==}, (Unit{}, ok.put(p, r, s, Bt.MonTree.none{}, Unit{})))
    case 1n++p WCon{False{}, +r} Bt.MonTree.leaf{_}:
      ({==}, (ok.put(p, r, s, Bt.MonTree.none{}, Unit{}), Unit{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.leaf{_}:
      ({==}, (Unit{}, ok.put(p, r, s, Bt.MonTree.none{}, Unit{})))
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      ({==}, (ok.put(p, r, s, lo, ok.lo(m, lo, hi, p, h)), ok.hi(m, lo, hi, p, h)))
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      ({==}, (ok.lo(m, lo, hi, p, h), ok.put(p, r, s, hi, ok.hi(m, lo, hi, p, h))))

# a slot that was not there joins the sum
def sum.new(d: Nat, w: Word(d), +s: Rl.Cell, t: Rl.Table(), +h: Ok(t, d), +e: {Get(d, w, t) == None{} : Maybe<&2, Rl.Cell>}) ->
  {Sum(Put(d, w, s, t)) == Rl.Size.join(Sum(t), Rl.Cell.size(s)) : Rl.Size}:
  match d w t:
    case 0n WNil{} Bt.MonTree.none{}:
      Equal.sym(Rl.Size, Rl.Size.join(Zero(), Rl.Cell.size(s)), Rl.Cell.size(s), join.zero(Rl.Cell.size(s), slot.top(s)))
    case 0n WNil{} Bt.MonTree.leaf{+v}:
      some.none({Rl.Cell.size(s) == Rl.Size.join(Rl.Cell.size(v), Rl.Cell.size(s)) : Rl.Size}, v, e)
    case 0n WNil{} Bt.MonTree.node{+m, _, _}:
      K.ff({Rl.Cell.size(s) == Rl.Size.join(m, Rl.Cell.size(s)) : Rl.Size}, h)
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      +one = Rl.Size.join(Zero(), Rl.Cell.size(s))
      %Equal.sym(Rl.Size, Sum(Put(p, r, s, Bt.MonTree.none{})), one, sum.new(p, r, s, Bt.MonTree.none{}, Unit{}, Btp.mon.get.none(Rl.Size, Rl.Cell, p, r))) :
        {Rl.Size.join(_, Zero()) == one : Rl.Size}
      join.last(Zero(), Zero(), Rl.Cell.size(s))
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      +one = Rl.Size.join(Zero(), Rl.Cell.size(s))
      %Equal.sym(Rl.Size, Sum(Put(p, r, s, Bt.MonTree.none{})), one, sum.new(p, r, s, Bt.MonTree.none{}, Unit{}, Btp.mon.get.none(Rl.Size, Rl.Cell, p, r))) :
        {Rl.Size.join(Zero(), _) == one : Rl.Size}
      join.assoc(Zero(), Zero(), Rl.Cell.size(s))
    case 1n++p WCon{+b, +r} Bt.MonTree.leaf{+v}:
      succ.zero({Sum(Put(1n+p, WCon{b, r}, s, Bt.MonTree.leaf{v})) == Rl.Size.join(Rl.Cell.size(v), Rl.Cell.size(s)) : Rl.Size}, p, h)
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +x = Rl.Cell.size(s)
      %Equal.sym(Rl.Size, m, Rl.Size.join(Sum(lo), Sum(hi)), ok.sum(m, lo, hi, p, h)) : {Rl.Size.join(Sum(Put(p, r, s, lo)), Sum(hi)) == Rl.Size.join(_, x) : Rl.Size}
      %Equal.sym(Rl.Size, Sum(Put(p, r, s, lo)), Rl.Size.join(Sum(lo), x), sum.new(p, r, s, lo, ok.lo(m, lo, hi, p, h), e)) :
        {Rl.Size.join(_, Sum(hi)) == Rl.Size.join(Rl.Size.join(Sum(lo), Sum(hi)), x) : Rl.Size}
      join.last(Sum(lo), Sum(hi), x)
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{+m, +lo, +hi}:
      +x = Rl.Cell.size(s)
      %Equal.sym(Rl.Size, m, Rl.Size.join(Sum(lo), Sum(hi)), ok.sum(m, lo, hi, p, h)) : {Rl.Size.join(Sum(lo), Sum(Put(p, r, s, hi))) == Rl.Size.join(_, x) : Rl.Size}
      %Equal.sym(Rl.Size, Sum(Put(p, r, s, hi)), Rl.Size.join(Sum(hi), x), sum.new(p, r, s, hi, ok.hi(m, lo, hi, p, h), e)) :
        {Rl.Size.join(Sum(lo), _) == Rl.Size.join(Rl.Size.join(Sum(lo), Sum(hi)), x) : Rl.Size}
      join.assoc(Sum(lo), Sum(hi), x)

# All pieces
# ----------

def Raw(t: Rl.Table(), k: U32) -> Maybe<&2, Rl.Cell>:
  match k:
    case U32{w}:
      Get(Nu.n32(), w, t)

def All(+t: Rl.Table()) -> Data:
  Ok(t, Nu.n32())

def all.set(k: U32, +b: Rl.Cell, +t: Rl.Table(), +h: All(t)) -> All(Rl.Table.set.u32(t, k, b)):
  match k:
    case U32{+w}:
      ok.put(Nu.n32(), w, b, t, h)

def all.sum(k: U32, +b: Rl.Cell, +t: Rl.Table(), +h: All(t), +e: {Raw(t, k) == None{} : Maybe<&2, Rl.Cell>}) ->
  {Sum(Rl.Table.set.u32(t, k, b)) == Rl.Size.join(Sum(t), Rl.Cell.size(b)) : Rl.Size}:
  match k:
    case U32{+w}:
      sum.new(Nu.n32(), w, b, t, h, e)

def raw.other(i: U32, j: U32, +t: Rl.Table(), +b: Rl.Cell, ne: {U32.is_eq(i, j) == False{} : Bool}) -> {Raw(Rl.Table.set.u32(t, j, b), i) == Raw(t, i) : Maybe<&2, Rl.Cell>}:
  match i j:
    case U32{+a} U32{+c}:
      Btp.mon.get.other(~Rl.Size, ~Rl.Cell, ~Rl.Size{0n, 0n, 0n, 8n}, ~Rl.Cell.size, ~Rl.Size.join, Nu.n32(), a, c, b, t, ne)

def raw.none(k: U32) -> {Raw(Bt.MonTree.none{}, k) == None{} : Maybe<&2, Rl.Cell>}:
  match k:
    case U32{+w}:
      Btp.mon.get.none(Rl.Size, Rl.Cell, Nu.n32(), w)

def Size.total(s: Rl.Size) -> Nat:
  match s:
    case Rl.Size{_, t, _, _}:
      t

def Wide(c: Rl.Cell) -> Nat:
  match c:
    case Rl.Cell{_, w, _, _}:
      w

def get.raw(k: U32, +t: Rl.Table(), e: {Rl.Table.get.u32(t, k) == None{} : Maybe<&2, Rl.Cell>}) -> {Raw(t, k) == None{} : Maybe<&2, Rl.Cell>}:
  match k:
    case U32{_}:
      e

# The sum over the row
# --------------------

# no cell from i on is there
def Free(cs: R.Cells(), +t: Rl.Table()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{c, rest}:
      K.P2({Rl.Table.get.u32(t, U32.from_nat(R.Index(c))) == None{} : Maybe<&2, Rl.Cell>}, Free(rest, t))

def free.none(cs: R.Cells()) -> Free(cs, Bt.MonTree.none{}):
  match cs:
    case Nil{}:
      Unit{}
    case Con{+c, +rest}:
      (Ce.none.get(U32.from_nat(R.Index(c))), free.none(rest))

def free.set(cs: R.Cells(), +j: Nat, +x: Rl.Cell, +i: Nat, +n: Nat, +small: P.Small(n), +t: Rl.Table(), +r: R.Row(cs, i, n), +lt: {Nat.is_lt(j, i) == True{} : Bool}, f: Free(cs, t)) -> Free(cs, Rl.Table.set.u32(t, U32.from_nat(j), x)):
  match cs f:
    case Nil{} _:
      Unit{}
    case Con{+c, +rest} Tuple{+e, more}:
      +i1 = Nat.add(R.Pieces(c), i)
      (Equal.trans(Maybe<&2, Rl.Cell>, Rl.Table.get.u32(Rl.Table.set.u32(t, U32.from_nat(j), x), U32.from_nat(R.Index(c))), Rl.Table.get.u32(t, U32.from_nat(R.Index(c))), None{},
        Ce.get.other(U32.from_nat(R.Index(c)), U32.from_nat(j), x, t, Q.eq.sym(U32.from_nat(j), U32.from_nat(R.Index(c)), False{},
          (%Equal.sym(Nat, R.Index(c), i, R.row.index(c, rest, i, n, r)) : {U32.is_eq(U32.from_nat(j), U32.from_nat(_)) == False{} : Bool}; S.index.ne(j, i, n, small, lt, Sa.row.le(Con{c, rest}, i, n, r))))), e),
        free.set(rest, j, x, i1, n, small, t, R.row.rest(c, rest, i, n, r), K.lt.le.lt(j, i, i1, lt, K.le.right(R.Pieces(c), i)), more))

def Fold(cs: R.Cells(), m: Rl.Size) -> Rl.Size:
  match cs:
    case Nil{}:
      m
    case Con{c, rest}:
      Fold(rest, Rl.Size.join(m, Rl.Cell.size(c)))

def tab.sum(cs: R.Cells(), +i: Nat, +n: Nat, +small: P.Small(n), +t: Rl.Table(), +r: R.Row(cs, i, n), +h: All(t), f: Free(cs, t)) -> {Sum(Ce.Tab(cs, t)) == Fold(cs, Sum(t)) : Rl.Size}:
  match cs f:
    case Nil{} _:
      {==}
    case Con{+c, +rest} Tuple{+e, more}:
      +k = U32.from_nat(R.Index(c))
      +t1 = Rl.Table.set.u32(t, k, c)
      +i1 = Nat.add(R.Pieces(c), i)
      +lt = Ce.pieces.pos(c, rest, i, n, r)
      %all.sum(k, c, t, h, get.raw(k, t, e)) : {Sum(Ce.Tab(rest, t1)) == Fold(rest, _) : Rl.Size}
      tab.sum(rest, i1, n, small, t1, R.row.rest(c, rest, i, n, r), all.set(k, c, t, h),
        free.set(rest, R.Index(c), c, i1, n, small, t, R.row.rest(c, rest, i, n, r), (%Equal.sym(Nat, R.Index(c), i, R.row.index(c, rest, i, n, r)) : {Nat.is_lt(_, i1) == True{} : Bool}; lt), more))

# the words of the row, and its largest frame
def Total(cs: R.Cells()) -> Nat:
  match cs:
    case Nil{}:
      0n
    case Con{Rl.Cell{_, w, _, _}, rest}:
      Nat.add(w, Total(rest))

def cell.total(c: Rl.Cell) -> {Size.total(Rl.Cell.size(c)) == Wide(c) : Nat}:
  match c:
    case Rl.Cell{_, _, _, None{}}:
      {==}
    case Rl.Cell{_, _, _, Some{Cd.Body{_, _, _, _}}}:
      {==}

def join.total(a: Rl.Size, b: Rl.Size) -> {Size.total(Rl.Size.join(a, b)) == Nat.add(Size.total(a), Size.total(b)) : Nat}:
  match a b:
    case Rl.Size{_, _, _, _} Rl.Size{_, _, _, _}:
      {==}

def total.con(c: Rl.Cell, +rest: R.Cells()) -> {Total(Con{c, rest}) == Nat.add(Wide(c), Total(rest)) : Nat}:
  match c:
    case Rl.Cell{_, _, _, _}:
      {==}

def fold.total(cs: R.Cells(), +m: Rl.Size) -> {Size.total(Fold(cs, m)) == Nat.add(Size.total(m), Total(cs)) : Nat}:
  match cs:
    case Nil{}:
      Equal.sym(Nat, Nat.add(Size.total(m), 0n), Size.total(m), K.add.zero(Size.total(m)))
    case Con{+c, +rest}:
      +s = Rl.Cell.size(c)
      %Equal.sym(Nat, Total(Con{c, rest}), Nat.add(Wide(c), Total(rest)), total.con(c, rest)) : {Size.total(Fold(rest, Rl.Size.join(m, s))) == Nat.add(Size.total(m), _) : Nat}
      %K.add.assoc(Size.total(m), Wide(c), Total(rest)) : {Size.total(Fold(rest, Rl.Size.join(m, s))) == _ : Nat}
      %cell.total(c) : {Size.total(Fold(rest, Rl.Size.join(m, s))) == Nat.add(Nat.add(Size.total(m), _), Total(rest)) : Nat}
      %join.total(m, s) : {Size.total(Fold(rest, Rl.Size.join(m, s))) == Nat.add(_, Total(rest)) : Nat}
      fold.total(rest, Rl.Size.join(m, s))

def join.top(a: Rl.Size, b: Rl.Size) -> {Rl.Size.top(Rl.Size.join(a, b)) == Nat.max(Rl.Size.top(a), Rl.Size.top(b)) : Nat}:
  match a b:
    case Rl.Size{_, _, _, _} Rl.Size{_, _, _, _}:
      {==}

# FACT: the table knows how many words its row has
def table.total(+cs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(cs, 0n, n)) -> {Size.total(Sum(Ce.Tab(cs, Bt.MonTree.none{}))) == Total(cs) : Nat}:
  %Equal.sym(Rl.Size, Sum(Ce.Tab(cs, Bt.MonTree.none{})), Fold(cs, Zero()), tab.sum(cs, 0n, n, small, Bt.MonTree.none{}, r, Unit{}, free.none(cs))) : {Size.total(_) == Total(cs) : Nat}
  fold.total(cs, Zero())

def cell.funs.top(c: Rl.Cell, +rest: R.Cells(), +m: Nat, +e: {Nat.is_le(8n, m) == True{} : Bool}) -> {Lk.Bodies.top(Sa.Funs(Con{c, rest}), m) == Lk.Bodies.top(Sa.Funs(rest), Nat.max(m, Rl.Size.top(Rl.Cell.size(c)))) : Nat}:
  match c:
    case Rl.Cell{_, _, _, None{}}:
      Equal.cong(Nat, Nat, x => Lk.Bodies.top(Sa.Funs(rest), x), m, Nat.max(m, 8n), Equal.sym(Nat, Nat.max(m, 8n), m, Su.max.eight(m, e)))
    case Rl.Cell{_, _, _, Some{Cd.Body{_, +k, _, _}}}:
      Equal.cong(Nat, Nat, x => Lk.Bodies.top(Sa.Funs(rest), x), Nat.max(k, m), Nat.max(m, Nat.max(k, 8n)),
        (%Equal.sym(Nat, Nat.max(m, Nat.max(k, 8n)), Nat.max(Nat.max(m, k), 8n), Mx.max.assoc(m, k, 8n)) : {Nat.max(k, m) == _ : Nat};
         %Su.max.comm(k, m) : {Nat.max(k, m) == Nat.max(_, 8n) : Nat};
         Equal.sym(Nat, Nat.max(Nat.max(k, m), 8n), Nat.max(k, m), Su.max.eight(Nat.max(k, m), K.le.trans(8n, m, Nat.max(k, m), e, Mx.max.r(k, m))))))

def fold.top(cs: R.Cells(), +m: Rl.Size, +e: {Nat.is_le(8n, Rl.Size.top(m)) == True{} : Bool}) -> {Rl.Size.top(Fold(cs, m)) == Lk.Bodies.top(Sa.Funs(cs), Rl.Size.top(m)) : Nat}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +s = Rl.Cell.size(c)
      %Equal.sym(Nat, Lk.Bodies.top(Sa.Funs(Con{c, rest}), Rl.Size.top(m)), Lk.Bodies.top(Sa.Funs(rest), Nat.max(Rl.Size.top(m), Rl.Size.top(s))), cell.funs.top(c, rest, Rl.Size.top(m), e)) :
        {Rl.Size.top(Fold(rest, Rl.Size.join(m, s))) == _ : Nat}
      %join.top(m, s) : {Rl.Size.top(Fold(rest, Rl.Size.join(m, s))) == Lk.Bodies.top(Sa.Funs(rest), _) : Nat}
      fold.top(rest, Rl.Size.join(m, s), (%Equal.sym(Nat, Rl.Size.top(Rl.Size.join(m, s)), Nat.max(Rl.Size.top(m), Rl.Size.top(s)), join.top(m, s)) : {Nat.is_le(8n, _) == True{} : Bool};
        K.le.trans(8n, Rl.Size.top(m), Nat.max(Rl.Size.top(m), Rl.Size.top(s)), e, Mx.max.l(Rl.Size.top(m), Rl.Size.top(s)))))

# FACT: and its largest frame
def table.top(+cs: R.Cells(), +n: Nat, +small: P.Small(n), +r: R.Row(cs, 0n, n)) -> {Rl.Size.top(Sum(Ce.Tab(cs, Bt.MonTree.none{}))) == Lk.Bodies.top(Sa.Funs(cs), 8n) : Nat}:
  %Equal.sym(Rl.Size, Sum(Ce.Tab(cs, Bt.MonTree.none{})), Fold(cs, Zero()), tab.sum(cs, 0n, n, small, Bt.MonTree.none{}, r, Unit{}, free.none(cs))) : {Rl.Size.top(_) == Lk.Bodies.top(Sa.Funs(cs), 8n) : Nat}
  fold.top(cs, Zero(), {==})

# Holes
# -----

def Hole(c: Rl.Cell, +n: Nat, +p: Nat) -> Data:
  match c:
    case Rl.Cell{_, w, q, None{}}:
      K.P2({Nat.is_le(Nat.max(1n, n), w) == True{} : Bool}, {Nat.is_le(p, q) == True{} : Bool})
    case Rl.Cell{_, _, _, Some{_}}:
      {False{} == True{} : Bool}

# the search in t gives nothing, or a hole of t
def Hit(d: Nat, t: Rl.Table(), m: Maybe<&2, Rl.Cell>, +n: Nat, +p: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+c}:
      Sigma<&2, &2, Word(d), w => K.P2({Get(d, w, t) == Some{c} : Maybe<&2, Rl.Cell>}, Hole(c, n, p))>

def hit.lo(+d: Nat, +m: Rl.Size, +lo: Rl.Table(), +hi: Rl.Table(), r: Maybe<&2, Rl.Cell>, +n: Nat, +p: Nat, h: Hit(d, lo, r, n, p)) -> Hit(1n+d, Bt.MonTree.node{m, lo, hi}, r, n, p):
  match r h:
    case None{} _:
      Unit{}
    case Some{_} Tuple{w, e}:
      (WCon{False{}, w}, e)

def hit.hi(+d: Nat, +m: Rl.Size, +lo: Rl.Table(), +hi: Rl.Table(), r: Maybe<&2, Rl.Cell>, +n: Nat, +p: Nat, h: Hit(d, hi, r, n, p)) -> Hit(1n+d, Bt.MonTree.node{m, lo, hi}, r, n, p):
  match r h:
    case None{} _:
      Unit{}
    case Some{_} Tuple{w, e}:
      (WCon{True{}, w}, e)

def le.max(x: Nat, a: Nat, b: Nat, h: {Nat.is_le(x, Nat.max(a, b)) == True{} : Bool}, no: {Nat.is_le(x, a) == False{} : Bool}) -> {Nat.is_le(x, b) == True{} : Bool}:
  match x a b:
    case 0n _ +c:
      K.le.of_zero(c)
    case 1n+y 0n 0n:
      h
    case 1n+y 0n 1n+q:
      h
    case 1n++y 1n++p 0n:
      K.ft({Nat.is_le(1n+y, 0n) == True{} : Bool}, K.sym_trans(Bool, Nat.is_le(y, p), True{}, False{}, h, no))
    case 1n+y 1n+p 1n+q:
      le.max(y, p, q, h, no)

def room.join(a: Rl.Size, b: Rl.Size, +n: Nat, h: {Rl.Size.room(Rl.Size.join(a, b), n) == True{} : Bool}, no: {Rl.Size.room(a, n) == False{} : Bool}) -> {Rl.Size.room(b, n) == True{} : Bool}:
  match a b:
    case Rl.Size{+g, _, _, _} Rl.Size{+g1, _, _, _}:
      le.max(Nat.max(1n, n), g, g1, h, no)

def hit.if(b: Bool, +d: Nat, +m: Rl.Size, +lo: Rl.Table(), +hi: Rl.Table(), +n: Nat, +p: Nat, +eb: {Rl.Size.room(Sum(lo), n) == b : Bool},
  x: ({b == True{} : Bool} -> Hit(d, lo, Rl.Table.find(lo, n, p), n, p)), y: ({b == False{} : Bool} -> Hit(d, hi, Rl.Table.find(hi, n, p), n, p))) ->
  Hit(1n+d, Bt.MonTree.node{m, lo, hi}, Ct.If(~Maybe<&2, Rl.Cell>, b, u => Rl.Table.find(lo, n, p), u => Rl.Table.find(hi, n, p)), n, p):
  match b:
    case True{}:
      hit.lo(d, m, lo, hi, Rl.Table.find(lo, n, p), n, p, x({==}))
    case False{}:
      hit.hi(d, m, lo, hi, Rl.Table.find(hi, n, p), n, p, y({==}))

def leaf.hit(b: Bool, +j: Nat, +w: Nat, +q: Nat, +n: Nat, +p: Nat, +room: {Nat.is_le(Nat.max(1n, n), w) == True{} : Bool}, +e: {Nat.is_le(p, q) == b : Bool}) ->
  Hit(0n, Bt.MonTree.leaf{Rl.Cell{j, w, q, None{}}}, Bool.pick(Maybe<&2, Rl.Cell>, b, Some{Rl.Cell{j, w, q, None{}}}, None{}), n, p):
  match b:
    case True{}:
      (WNil{}, ({==}, (room, e)))
    case False{}:
      Unit{}

# FACT: with room, the search gives nothing or a hole that is large enough
def find.hit(d: Nat, t: Rl.Table(), +n: Nat, +p: Nat, +h: Ok(t, d), +room: {Rl.Size.room(Sum(t), n) == True{} : Bool}) -> Hit(d, t, Rl.Table.find(t, n, p), n, p):
  match d t:
    case 0n Bt.MonTree.none{}:
      Unit{}
    case 1n++_ Bt.MonTree.none{}:
      Unit{}
    case 0n Bt.MonTree.leaf{Rl.Cell{+j, +w, +q, None{}}}:
      leaf.hit(Nat.is_le(p, q), j, w, q, n, p, room, {==})
    case 0n Bt.MonTree.leaf{Rl.Cell{+j, +w, +q, Some{+b}}}:
      Unit{}
    case 1n++e Bt.MonTree.leaf{+v}:
      succ.zero(Hit(1n+e, Bt.MonTree.leaf{v}, Rl.Table.find(Bt.MonTree.leaf{v}, n, p), n, p), e, h)
    case 0n Bt.MonTree.node{+m, +lo, +hi}:
      K.ff(Hit(0n, Bt.MonTree.node{m, lo, hi}, Rl.Table.find(Bt.MonTree.node{m, lo, hi}, n, p), n, p), h)
    case 1n++e Bt.MonTree.node{+m, +lo, +hi}:
      hit.if(Rl.Size.room(Sum(lo), n), e, m, lo, hi, n, p, {==}, a => find.hit(e, lo, n, p, ok.lo(m, lo, hi, e, h), a),
        a => find.hit(e, hi, n, p, ok.hi(m, lo, hi, e, h), room.join(Sum(lo), Sum(hi), n, (%ok.sum(m, lo, hi, e, h) : {Rl.Size.room(_, n) == True{} : Bool}; room), a)))

def tab.ok(cs: R.Cells(), +t: Rl.Table(), h: All(t)) -> All(Ce.Tab(cs, t)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      tab.ok(rest, Rl.Table.set.u32(t, U32.from_nat(R.Index(c)), c), all.set(U32.from_nat(R.Index(c)), c, t, h))

# what a search in the table of a row gives
def Found(m: Maybe<&2, Rl.Cell>, +cs: R.Cells(), +n: Nat, +p: Nat) -> Data:
  match m:
    case None{}:
      Unit
    case Some{+c}:
      K.P2(Ce.In<c, cs>, Hole(c, n, p))

def found.hit(m: Maybe<&2, Rl.Cell>, +cs: R.Cells(), +n: Nat, +p: Nat, h: Hit(32n, Ce.Tab(cs, Bt.MonTree.none{}), m, n, p)) -> Found(m, cs, n, p):
  match m h:
    case None{} _:
      Unit{}
    case Some{+c} Tuple{+w, Tuple{+e, a}}:
      (Ce.tab.in(cs, U32{w}, c, e), a)

# FACT: a hole for a new function is a free cell of the row, with room for its words and pieces
def tab.find(+cs: R.Cells(), +n: Nat, +p: Nat, +room: {Rl.Size.room(Sum(Ce.Tab(cs, Bt.MonTree.none{})), n) == True{} : Bool}) -> Found(Rl.Table.find(Ce.Tab(cs, Bt.MonTree.none{}), n, p), cs, n, p):
  +t = Ce.Tab(cs, Bt.MonTree.none{})
  found.hit(Rl.Table.find(t, n, p), cs, n, p, find.hit(32n, t, n, p, tab.ok(cs, Bt.MonTree.none{}, Unit{}), room))
